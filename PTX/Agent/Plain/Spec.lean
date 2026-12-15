import DSL.Grid
import DSL.Safety
import Agent.Plain.KernelA

-- kernel A terminates for any grid size, any number of warps, any floating point behavior
-- any well-formed start (for %tid.x and %ctaid)
def TerminatesA : Prop := kernelTerminates plainGemm

-- kernel B terminates for any grid size, any number of warps, any floating point behavior
-- any well-formed start (for %tid.x and %ctaid)
def TerminatesB (kernelB : List Instr) : Prop := kernelTerminates kernelB

-- kernel A and kernel B are equivalent for any number of warps
-- for any input, A terminates if and only if B terminates
-- kernel A and kernel B have the same set of final global memories
def Equivalent (kernelB : List Instr) : Prop := kernelEquiv plainGemm kernelB

-- warps per block, shared memory in bytes, parameter widths and register counts for both kernels
def kernelHeader : KernelHeader where
  warps := 2
  sharedSize := 24576
  paramWidths := [64, 64, 64, 32, 32, 32, 32, 32, 32, 64, 64]
  pred := 31
  r16 := 65
  r32 := 336
  r64 := 62

-- true if kernel B is well formed with the header of kernel A
def WellFormedB (kernelB : List Instr) : Prop := kernelHeader.wellFormed kernelB = true

-- launch rule for multiplying A (m x k) and B (k x nn) to get C (m x nn)
def plainRule : LaunchRule where
  toKernelHeader := kernelHeader
  -- A, B and C in order, 2 bytes per element
  -- size includes the space between rows up to the last element of the last row
  buffers := fun _ _ _ p => [
    { addr := p.b64 0,
      size := 2 * (((p.b32 3).toNat - 1) * (p.b32 6).toNat + (p.b32 5).toNat),
      write := false },
    { addr := p.b64 1,
      size := 2 * (((p.b32 5).toNat - 1) * (p.b32 7).toNat + (p.b32 4).toNat),
      write := false },
    { addr := p.b64 2,
      size := 2 * (((p.b32 3).toNat - 1) * (p.b32 8).toNat + (p.b32 4).toNat),
      write := true }]
  -- one block per 32 x 64 tile of C, including partial tiles
  grid := fun gx gy gz p =>
    gx = (((p.b32 3).toNat + 31) / 32) * (((p.b32 4).toNat + 63) / 64) ∧ gy = 1 ∧ gz = 1
  params := fun p =>
    let m := (p.b32 3).toNat
    let nn := (p.b32 4).toNat
    let k := (p.b32 5).toNat
    -- row strides of A, B and C in number of elements
    let sa := (p.b32 6).toNat
    let sb := (p.b32 7).toNat
    let sc := (p.b32 8).toNat
    0 < m ∧ m % 16 = 0 ∧ 0 < nn ∧ nn % 16 = 0 ∧ 0 < k ∧ k % 16 = 0 ∧
    -- rows of C cannot overlap (sc is at least the number of columns)
    0 < sa ∧ sa % 16 = 0 ∧ 0 < sb ∧ sb % 16 = 0 ∧ nn ≤ sc ∧ sc % 16 = 0 ∧
    (m - 1) * sa + k < 2 ^ 31 ∧ (k - 1) * sb + nn < 2 ^ 31 ∧ (m - 1) * sc + nn < 2 ^ 31 ∧
    (p.b64 0).toNat % 16 = 0 ∧ (p.b64 1).toNat % 16 = 0 ∧ (p.b64 2).toNat % 16 = 0
  memory := fun _ _ => True

-- there is a valid launch with more than one block
def LaunchExists : Prop := launchExists plainRule

-- kernel A is race free for any valid launch
def RaceFreeA : Prop := raceFreeFor plainRule plainGemm

-- kernel B is race free for any valid launch
def RaceFreeB (kernelB : List Instr) : Prop := raceFreeFor plainRule kernelB

-- all steps of kernel A are safe for any valid launch
def SafeA : Prop := safeFor plainRule plainGemm

-- all steps of kernel B are safe for any valid launch
def SafeB (kernelB : List Instr) : Prop := safeFor plainRule kernelB
