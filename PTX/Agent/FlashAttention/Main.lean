import Agent.FlashAttention.Spec
import Agent.FlashAttention.KernelB
import Agent.FlashAttention.Helper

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
