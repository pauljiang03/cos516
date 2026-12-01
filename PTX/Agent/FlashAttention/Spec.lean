import DSL.Grid
import Agent.FlashAttention.KernelA

-- kernel A terminates for any grid size, any number of warps, any floating point behavior
-- any well-formed start (for %tid.x and %ctaid)
def TerminatesA : Prop :=
  ∀ (ar : Arith) (gx gy gz n : Nat) (start : Grid gx gy gz n),
    start.validStart → gridTerminates ar flashAttention start

-- kernel B terminates for any grid size, any number of warps, any floating point behavior
-- any well-formed start (for %tid.x and %ctaid)
def TerminatesB (kernelB : List Instr) : Prop :=
  ∀ (ar : Arith) (gx gy gz n : Nat) (start : Grid gx gy gz n),
    start.validStart → gridTerminates ar kernelB start

-- kernel A and kernel B are equivalent for any number of warps
-- for any input, A terminates if and only if B terminates
-- kernel A and kernel B have the same set of final global memories
def Equivalent (kernelB : List Instr) : Prop :=
  ∀ (gx gy gz n : Nat), gridEquiv gx gy gz n flashAttention kernelB
