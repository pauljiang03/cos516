import Agent.Plain.Main
import Agent.VerifiedKernel

-- kernel A and kernel B are safe and race free for any valid launch under plainRule
-- both terminate for any well-formed start and are equivalent for any start
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem plainGemm_verified :
    VerifiedRewrite (fun _ : Unit => plainRule) plainGemm plainGemmB where
  launch := ⟨(), plainGemm_launchExists⟩
  source _ :=
    ⟨by decide +kernel, plainGemm_terminates, plainGemm_raceFree, plainGemm_safe⟩
  target _ :=
    ⟨plainGemmB_wellFormed, plainGemmB_terminates, plainGemmB_raceFree, plainGemmB_safe⟩
  equivalent := plainGemm_equiv
