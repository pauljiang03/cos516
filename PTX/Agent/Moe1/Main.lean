import Agent.Moe1.Spec
import Agent.Moe1.KernelB
import Agent.Moe1.Helper

theorem moeGemm1_terminates : TerminatesA := by
  --- AGENT
  exact moeGemm1_terminates'
  --- AGENT

theorem moeGemm1_equiv : Equivalent moeGemm1B := by
  --- AGENT
  exact moeGemm1_equiv'
  --- AGENT

theorem moeGemm1B_terminates : TerminatesB moeGemm1B := by
  --- AGENT
  exact moeGemm1B_terminates'
  --- AGENT
