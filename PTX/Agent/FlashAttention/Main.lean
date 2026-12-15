import Agent.FlashAttention.Spec
import Agent.FlashAttention.KernelB
import Agent.FlashAttention.Helper

-- check the instructions of kernel B against the header of kernel A
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem flashAttentionB_wellFormed : WellFormedB flashAttentionB := by
  --- AGENT
  unfold WellFormedB
  decide +kernel
  --- AGENT

theorem flashAttention_terminates : TerminatesA := by
  --- AGENT
  exact flashAttention_terminates'
  --- AGENT

theorem flashAttention_equiv : Equivalent flashAttentionB := by
  --- AGENT
  exact flashAttention_equiv'
  --- AGENT

theorem flashAttentionB_terminates : TerminatesB flashAttentionB := by
  --- AGENT
  exact fun ar gx gy gz n start hv =>
    (flashAttention_equiv' gx gy gz n ar start).1.1 (flashAttention_terminates' ar gx gy gz n start hv)
  --- AGENT

-- a valid launch with more than one block
theorem flashAttention_launchExists : LaunchExists := by
  --- AGENT
  exact flashAttention_launchExists'
  --- AGENT

-- race freedom and safety of both kernels for any valid launch
theorem flashAttention_raceFree : RaceFreeA := by
  --- AGENT
  exact FA.linkA.race
  --- AGENT

theorem flashAttentionB_raceFree : RaceFreeB flashAttentionB := by
  --- AGENT
  exact FA.linkB.race
  --- AGENT

theorem flashAttention_safe : SafeA := by
  --- AGENT
  exact FA.linkA.safe
  --- AGENT

theorem flashAttentionB_safe : SafeB flashAttentionB := by
  --- AGENT
  exact FA.linkB.safe
  --- AGENT
