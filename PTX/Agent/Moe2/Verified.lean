import Agent.Moe2.Main
import Agent.VerifiedKernel

-- kernel A and kernel B are safe and race free for any valid launch under moe2Rule e
-- both terminate for any well-formed start and are equivalent for any start
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem moeGemm2_verified :
    VerifiedRewrite moe2Rule moeGemm2 moeGemm2B where
  launch := moeGemm2_launchExists
  source e :=
    ⟨(show kernelHeader.wellFormed moeGemm2 = true from by decide +kernel),
      moeGemm2_terminates, moeGemm2_raceFree e, moeGemm2_safe e⟩
  target e :=
    ⟨moeGemm2B_wellFormed, moeGemm2B_terminates, moeGemm2B_raceFree e, moeGemm2B_safe e⟩
  equivalent := moeGemm2_equiv
