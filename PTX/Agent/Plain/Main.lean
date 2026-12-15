import Agent.Plain.Spec
import Agent.Plain.KernelB
import Agent.Plain.Helper

-- check the instructions of kernel B against the header of kernel A
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem plainGemmB_wellFormed : WellFormedB plainGemmB := by
  --- AGENT
  unfold WellFormedB
  decide +kernel
  --- AGENT

theorem plainGemm_terminates : TerminatesA := by
  --- AGENT
  exact plainGemm_terminates'
  --- AGENT

theorem plainGemm_equiv : Equivalent plainGemmB := by
  --- AGENT
  exact plainGemm_equiv'
  --- AGENT

theorem plainGemmB_terminates : TerminatesB plainGemmB := by
  --- AGENT
  exact plainGemmB_terminates'
  --- AGENT

-- a valid launch with more than one block
theorem plainGemm_launchExists : LaunchExists := by
  --- AGENT
  exact plainGemm_launchExists'
  --- AGENT

-- race freedom and safety of both kernels for any valid launch
theorem plainGemm_raceFree : RaceFreeA := by
  --- AGENT
  exact plainGemm_raceFree'
  --- AGENT

theorem plainGemmB_raceFree : RaceFreeB plainGemmB := by
  --- AGENT
  exact plainGemmB_raceFree'
  --- AGENT

theorem plainGemm_safe : SafeA := by
  --- AGENT
  exact plainGemm_safe'
  --- AGENT

theorem plainGemmB_safe : SafeB plainGemmB := by
  --- AGENT
  exact plainGemmB_safe'
  --- AGENT
