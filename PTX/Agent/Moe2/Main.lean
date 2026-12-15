import Agent.Moe2.Spec
import Agent.Moe2.KernelB
import Agent.Moe2.Helper

-- check the instructions of kernel B against the header of kernel A
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem moeGemm2B_wellFormed : WellFormedB moeGemm2B := by
  --- AGENT
  unfold WellFormedB
  decide +kernel
  --- AGENT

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
  exact fun ar gx gy gz n start hv => (moeGemm2_equiv' gx gy gz n ar start).1.mp (moeGemm2_terminates ar gx gy gz n start hv)
  --- AGENT

-- a valid launch with more than one block
theorem moeGemm2_launchExists : LaunchExists := by
  --- AGENT
  exact moeGemm2_launchExists'
  --- AGENT

-- race freedom and safety of both kernels for any number of experts and any valid launch
theorem moeGemm2_raceFree : RaceFreeA := by
  --- AGENT
  exact fun e => (WA.wire e).raceFree
  --- AGENT

theorem moeGemm2B_raceFree : RaceFreeB moeGemm2B := by
  --- AGENT
  exact fun e => (WB.wire e).raceFree
  --- AGENT

theorem moeGemm2_safe : SafeA := by
  --- AGENT
  exact fun e => (WA.wire e).safe
  --- AGENT

theorem moeGemm2B_safe : SafeB moeGemm2B := by
  --- AGENT
  exact fun e => (WB.wire e).safe
  --- AGENT
