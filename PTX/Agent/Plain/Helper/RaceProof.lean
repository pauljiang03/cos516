--- AGENT
import Agent.Plain.Helper.RaceWireA
import Agent.Plain.Helper.RaceWireB
import Agent.Plain.KernelB

/-! plainGemm (kernel A) and plainGemmB (kernel B): no data race, each memory access is safe, for each
launch that `plainRule` permits; and one launch that `plainRule` permits. -/

set_option autoImplicit false

theorem plainGemm_raceFree' : RaceFreeA := WA.wire.raceFree

theorem plainGemm_safe' : SafeA := WA.wire.safe

theorem plainGemmB_raceFree' : RaceFreeB plainGemmB := WB.wire.raceFree

theorem plainGemmB_safe' : SafeB plainGemmB := WB.wire.safe

--- AGENT
