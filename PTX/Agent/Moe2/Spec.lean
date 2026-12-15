import DSL.Grid
import Agent.Moe2.KernelA
import DSL.Safety

-- kernel A terminates for any grid size, any number of warps, any floating point behavior
-- any well-formed start (for %tid.x and %ctaid)
def TerminatesA : Prop := kernelTerminates moeGemm2

-- kernel B terminates for any grid size, any number of warps, any floating point behavior
-- any well-formed start (for %tid.x and %ctaid)
def TerminatesB (kernelB : List Instr) : Prop := kernelTerminates kernelB

-- kernel A and kernel B are equivalent for any number of warps
-- for any input, A terminates if and only if B terminates
-- kernel A and kernel B have the same set of final global memories
def Equivalent (kernelB : List Instr) : Prop := kernelEquiv moeGemm2 kernelB

-- warps per block, shared memory in bytes, parameter widths and register counts for both kernels
def kernelHeader : KernelHeader where
  warps := 4
  sharedSize := 16384
  paramWidths := [64, 64, 64, 64, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 32, 64, 64]
  pred := 29
  r16 := 38
  r32 := 334
  r64 := 66

-- true if kernel B is well formed with the header of kernel A
def WellFormedB (kernelB : List Instr) : Prop := kernelHeader.wellFormed kernelB = true

-- launch rule for the second MoE call (e experts)
def moe2Rule (e : Nat) : LaunchRule where
  toKernelHeader := kernelHeader
  -- input A, expert matrices B and output C, 2 bytes per element
  -- each route has its own row of A, row of C and weight
  buffers := fun _ _ _ p => [
    { addr := p.b64 0,
      size := 2 * (((p.b32 10).toNat - 1) * (p.b32 11).toNat + (p.b32 8).toNat),
      write := false },
    { addr := p.b64 1,
      size := 2 * ((e - 1) * (p.b32 12).toNat +
        ((p.b32 7).toNat - 1) * (p.b32 13).toNat + (p.b32 8).toNat),
      write := false },
    { addr := p.b64 2,
      size := 2 * (((p.b32 10).toNat - 1) * (p.b32 14).toNat + (p.b32 7).toNat),
      write := true },
    { addr := p.b64 3, size := 2 * (p.b32 10).toNat, write := false }, -- one f16 weight per route
    -- sorted token ids, one expert id per group of 64 and the count after padding
    { addr := p.b64 4, size := 4 * (p.b32 9).toNat, write := false },
    { addr := p.b64 5, size := 4 * (((p.b32 9).toNat + 63) / 64), write := false },
    { addr := p.b64 6, size := 4, write := false }]
  -- number of blocks is the number of 64 x 64 tiles for em rows and nn columns
  grid := fun gx gy gz p =>
    gx = (((p.b32 9).toNat + 63) / 64) * (((p.b32 7).toNat + 63) / 64) ∧ gy = 1 ∧ gz = 1 ∧
    gx < 2 ^ 31
  params := fun p =>
    -- nn columns of C, k columns of A, em entries in the token id array and nvt valid ids
    let nn := (p.b32 7).toNat
    let k := (p.b32 8).toNat
    let em := (p.b32 9).toNat
    let nvt := (p.b32 10).toNat
    -- row stride of A, expert and row strides of B, row stride of C (in elements)
    let sam := (p.b32 11).toNat
    let sbe := (p.b32 12).toNat
    let sbn := (p.b32 13).toNat
    let scm := (p.b32 14).toNat
    (em + 63) / 64 ≤ (nn + 63) / 64 ∧
    0 < nn ∧ nn % 8 = 0 ∧ nn + 63 < 2 ^ 31 ∧ 0 < k ∧ k % 8 = 0 ∧ k + 31 < 2 ^ 31 ∧
    0 < em ∧ em + 63 < 2 ^ 31 ∧ 0 < nvt ∧ 0 < e ∧
    sam % 8 = 0 ∧ sbe % 8 = 0 ∧ sbn % 8 = 0 ∧ nn ≤ scm ∧ scm % 8 = 0 ∧
    (nvt - 1) * sam + k < 2 ^ 31 ∧ (e - 1) * sbe < 2 ^ 31 ∧
    (nn - 1) * sbn + k < 2 ^ 31 ∧ (nvt - 1) * scm < 2 ^ 31 ∧
    (p.b64 0).toNat % 16 = 0 ∧ (p.b64 1).toNat % 16 = 0 ∧ (p.b64 2).toNat % 16 = 0 ∧
    (p.b64 3).toNat % 2 = 0 ∧
    (p.b64 4).toNat % 4 = 0 ∧ (p.b64 5).toNat % 4 = 0 ∧ (p.b64 6).toNat % 4 = 0
  -- conditions on the token and expert ids read from global memory
  memory := fun p global =>
    let em := (p.b32 9).toNat
    let nvt := (p.b32 10).toNat
    let np := (global.read32 (p.b64 6)).toNat -- count after padding
    let used := 64 * ((np + 63) / 64)
    let tok := fun (i : Nat) => (global.read32 (p.b64 4 + BitVec.ofNat 64 (4 * i))).toNat
    let ex := fun (j : Nat) => (global.read32 (p.b64 5 + BitVec.ofNat 64 (4 * j))).toNat
    -- the last group can read all 64 ids including padding
    -- each id below nvt gives a row of C, so it can occur at most once in the groups we use
    used ≤ em ∧
    (∀ i, i < used → tok i < 2 ^ 31) ∧
    (∀ i j, i < used → j < used → tok i < nvt → tok i = tok j → i = j) ∧
    (∀ j, 64 * j < np → ex j < e)

-- for some number of experts there is a valid launch with more than one block
def LaunchExists : Prop := ∃ e, launchExists (moe2Rule e)

-- kernel A is race free for any valid launch
def RaceFreeA : Prop := ∀ e, raceFreeFor (moe2Rule e) moeGemm2

-- kernel B is race free for any valid launch
def RaceFreeB (kernelB : List Instr) : Prop := ∀ e, raceFreeFor (moe2Rule e) kernelB

-- all steps of kernel A are safe for any valid launch
def SafeA : Prop := ∀ e, safeFor (moe2Rule e) moeGemm2

-- all steps of kernel B are safe for any valid launch
def SafeB (kernelB : List Instr) : Prop := ∀ e, safeFor (moe2Rule e) kernelB
