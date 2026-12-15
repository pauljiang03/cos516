import Agent.Moe1.Main
import Agent.VerifiedKernel

-- kernel A and kernel B are safe and race free for any valid launch under moe1Rule e
-- both terminate for any well-formed start and are equivalent for any start
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem moeGemm1_verified :
    VerifiedRewrite moe1Rule moeGemm1 moeGemm1B where
  launch := moeGemm1_launchExists
  source e :=
    ⟨(show kernelHeader.wellFormed moeGemm1 = true from by decide +kernel),
      moeGemm1_terminates, moeGemm1_raceFree e, moeGemm1_safe e⟩
  target e :=
    ⟨moeGemm1B_wellFormed, moeGemm1B_terminates, moeGemm1B_raceFree e, moeGemm1B_safe e⟩
  equivalent := moeGemm1_equiv
