import Agent.Moe1.Spec
import Agent.Moe1.KernelB
import Agent.Moe1.Helper

-- check the instructions of kernel B against the header of kernel A
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem moeGemm1B_wellFormed : WellFormedB moeGemm1B := by
  --- AGENT
  unfold WellFormedB
  decide +kernel
  --- AGENT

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
  intro ar gx gy gz n start hv
  exact (moeGemm1_equiv gx gy gz n ar start).1.mp (moeGemm1_terminates ar gx gy gz n start hv)
  --- AGENT

-- a valid launch with more than one block
theorem moeGemm1_launchExists : LaunchExists := by
  --- AGENT
  exact moeGemm1_launchExists'
  --- AGENT

-- race freedom and safety of both kernels for any number of experts and any valid launch
theorem moeGemm1_raceFree : RaceFreeA := by
  --- AGENT
  exact fun e => (WA.wire e).raceFree
  --- AGENT

theorem moeGemm1B_raceFree : RaceFreeB moeGemm1B := by
  --- AGENT
  exact fun e => (WB.wire e).raceFree
  --- AGENT

theorem moeGemm1_safe : SafeA := by
  --- AGENT
  exact fun e => (WA.wire e).safe
  --- AGENT

theorem moeGemm1B_safe : SafeB moeGemm1B := by
  --- AGENT
  exact fun e => (WB.wire e).safe
  --- AGENT
