import Agent.Moe2.Spec
import Agent.Moe2.KernelB
import Agent.Moe2.Helper

theorem moeGemm2_terminates : TerminatesA := by
  --- AGENT
  exact moeGemm2_terminates'
  --- AGENT

theorem moeGemm2_equiv : Equivalent moeGemm2B := by
  --- AGENT
  exact moeGemm2_equiv'
  --- AGENT

theorem moeGemm2B_terminates : TerminatesB moeGemm2B := by
  --- AGENT
  exact moeGemm2B_terminates'
  --- AGENT
