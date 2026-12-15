import DSL.Grid
import Agent.FlashAttention.KernelA
import DSL.Safety

-- kernel A terminates for any grid size, any number of warps, any floating point behavior
-- any well-formed start (for %tid.x and %ctaid)
def TerminatesA : Prop := kernelTerminates flashAttention

-- kernel B terminates for any grid size, any number of warps, any floating point behavior
-- any well-formed start (for %tid.x and %ctaid)
def TerminatesB (kernelB : List Instr) : Prop := kernelTerminates kernelB

-- kernel A and kernel B are equivalent for any number of warps
-- for any input, A terminates if and only if B terminates
-- kernel A and kernel B have the same set of final global memories
def Equivalent (kernelB : List Instr) : Prop := kernelEquiv flashAttention kernelB

-- warps per block, shared memory in bytes, parameter widths and register counts for both kernels
def kernelHeader : KernelHeader where
  warps := 4
  sharedSize := 81920
  paramWidths := [64, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 32, 32, 64, 64]
  pred := 13
  r16 := 129
  r32 := 1445
  r64 := 91

-- true if kernel B is well formed with the header of kernel A
def WellFormedB (kernelB : List Instr) : Prop := kernelHeader.wellFormed kernelB = true

-- launch rule for attention with 128 elements per row of Q, K, V and the output
def flashRule : LaunchRule where
  toKernelHeader := kernelHeader
  -- Q, K, V and output in order, 2 bytes per element
  -- each has the same batch and head strides and its own row stride
  buffers := fun gx gy _ p => [
    { addr := p.b64 0,
      size := 2 * ((gx - 1) * (p.b32 4).toNat + (gy - 1) * (p.b32 5).toNat +
        ((p.b32 10).toNat - 1) * (p.b32 6).toNat + 128),
      write := false },
    { addr := p.b64 1,
      size := 2 * ((gx - 1) * (p.b32 4).toNat + (gy - 1) * (p.b32 5).toNat +
        ((p.b32 10).toNat - 1) * (p.b32 7).toNat + 128),
      write := false },
    { addr := p.b64 2,
      size := 2 * ((gx - 1) * (p.b32 4).toNat + (gy - 1) * (p.b32 5).toNat +
        ((p.b32 10).toNat - 1) * (p.b32 8).toNat + 128),
      write := false },
    { addr := p.b64 3,
      size := 2 * ((gx - 1) * (p.b32 4).toNat + (gy - 1) * (p.b32 5).toNat +
        ((p.b32 10).toNat - 1) * (p.b32 9).toNat + 128),
      write := true }]
  -- gx batches, gy heads per batch and 108 blocks per head
  grid := fun gx gy gz p =>
    let sb := (p.b32 4).toNat
    let sh := (p.b32 5).toNat
    let so := (p.b32 9).toNat
    let len := (p.b32 10).toNat
    -- all heads of one batch of the output have to fit in one batch stride
    gz = 108 ∧ (gy - 1) * sh + (len - 1) * so + 128 ≤ sb ∧
    (gx - 1) * sb + (gy - 1) * sh < 2 ^ 31
  params := fun p =>
    let sb := (p.b32 4).toNat
    let sh := (p.b32 5).toNat
    let sq := (p.b32 6).toNat
    let sk := (p.b32 7).toNat
    let sv := (p.b32 8).toNat
    let so := (p.b32 9).toNat
    let len := (p.b32 10).toNat
    0 < len ∧ len % 64 = 0 ∧
    sb % 16 = 0 ∧ sh % 16 = 0 ∧ sq % 16 = 0 ∧ sk % 16 = 0 ∧ sv % 16 = 0 ∧ so % 16 = 0 ∧
    -- rows of the output cannot overlap and all rows of one head have to fit in one head stride
    128 ≤ so ∧ (len - 1) * so + 128 ≤ sh ∧
    (len - 1) * sq < 2 ^ 31 ∧ (len - 1) * sk < 2 ^ 31 ∧
    (len - 1) * sv < 2 ^ 31 ∧ (len - 1) * so < 2 ^ 31 ∧
    (p.b64 0).toNat % 16 = 0 ∧ (p.b64 1).toNat % 16 = 0 ∧
    (p.b64 2).toNat % 16 = 0 ∧ (p.b64 3).toNat % 16 = 0
  memory := fun _ _ => True

-- there is a valid launch with more than one block
def LaunchExists : Prop := launchExists flashRule

-- all steps of kernel A are safe for any valid launch
def SafeA : Prop := safeFor flashRule flashAttention

-- all steps of kernel B are safe for any valid launch
def SafeB (kernelB : List Instr) : Prop := safeFor flashRule kernelB

-- kernel A is race free for any valid launch
def RaceFreeA : Prop := raceFreeFor flashRule flashAttention

-- kernel B is race free for any valid launch
def RaceFreeB (kernelB : List Instr) : Prop := raceFreeFor flashRule kernelB
