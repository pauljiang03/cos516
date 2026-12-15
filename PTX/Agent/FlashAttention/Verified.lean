import Agent.FlashAttention.Main
import Agent.VerifiedKernel

-- kernel A and kernel B are safe and race free for any valid launch under flashRule
-- both terminate for any well-formed start and are equivalent for any start
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem flashAttention_verified :
    VerifiedRewrite (fun _ : Unit => flashRule) flashAttention flashAttentionB where
  launch := ⟨(), flashAttention_launchExists⟩
  source _ :=
    ⟨by decide +kernel, flashAttention_terminates, flashAttention_raceFree, flashAttention_safe⟩
  target _ :=
    ⟨flashAttentionB_wellFormed, flashAttentionB_terminates, flashAttentionB_raceFree, flashAttentionB_safe⟩
  equivalent := flashAttention_equiv
