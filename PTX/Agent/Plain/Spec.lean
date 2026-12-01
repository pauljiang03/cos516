import DSL.Block
import Agent.Plain.KernelA

-- kernel A terminates for any input, any number of warps, and any floating point behavior
def TerminatesA : Prop :=
  ∀ (ar : Arith) (n : Nat) (start : Block n), blockTerminates ar plainGemm start

-- kernel B terminates for any input, any number of warps, and any floating point behavior
def TerminatesB (kernelB : List Instr) : Prop :=
  ∀ (ar : Arith) (n : Nat) (start : Block n), blockTerminates ar kernelB start

-- kernel A and kernel B are equivalent for any number of warps
-- for any input, A terminates if and only if B terminates
-- kernel A and kernel B have the same set of final global memories
def Equivalent (kernelB : List Instr) : Prop :=
  ∀ (n : Nat), blockEquiv n plainGemm kernelB
