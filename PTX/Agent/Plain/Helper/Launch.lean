--- AGENT
import Agent.Plain.Spec
import Agent.Plain.Helper.RaceLib

namespace PL

/-- M = 16, N = 128, K = 16, strides 16, 128, 128; A at 0, B at 4096, C at 8192 -/
def P0 : Params where
  b32 := fun k => if k = 3 then 16 else if k = 4 then 128 else if k = 5 then 16 else
    if k = 6 then 16 else 128
  b64 := fun k => if k = 0 then 0 else if k = 1 then 4096 else 8192

/-- a grid of 2 blocks with 2 warps for each block -/
def G0 : Grid 2 1 1 2 where
  warp := fun k w lane =>
    { r16 := fun _ => 0, r32 := fun _ => 0, r64 := fun _ => 0,
      special := fun s => match s with
        | SpecialReg.tidX => BitVec.ofNat 32 (32 * w.val + lane.val)
        | SpecialReg.ctaidX => BitVec.ofNat 32 k.1.val
        | SpecialReg.ctaidY => BitVec.ofNat 32 k.2.1.val
        | SpecialReg.ctaidZ => BitVec.ofNat 32 k.2.2.val,
      pred := fun _ => false }
  async := fun _ _ _ => { pending := [], groups := [], completed := 0 }
  shared := fun _ _ => 0
  global := fun _ => 0
  params := P0

theorem G0_valid : G0.validLaunch plainRule := by
  refine ⟨fun k w lane => ⟨rfl, rfl, rfl, rfl⟩, by decide, by decide, by decide, by decide, fun _ _ _ => rfl, rfl, ⟨by decide, rfl, rfl⟩, ?_, trivial,
    by decide, ?_, ?_⟩
  · show 0 < (P0.b32 3).toNat ∧ (P0.b32 3).toNat % 16 = 0 ∧ 0 < (P0.b32 4).toNat ∧
      (P0.b32 4).toNat % 16 = 0 ∧ 0 < (P0.b32 5).toNat ∧ (P0.b32 5).toNat % 16 = 0 ∧
      0 < (P0.b32 6).toNat ∧ (P0.b32 6).toNat % 16 = 0 ∧ 0 < (P0.b32 7).toNat ∧
      (P0.b32 7).toNat % 16 = 0 ∧ (P0.b32 4).toNat ≤ (P0.b32 8).toNat ∧ (P0.b32 8).toNat % 16 = 0 ∧
      ((P0.b32 3).toNat - 1) * (P0.b32 6).toNat + (P0.b32 5).toNat < 2 ^ 31 ∧
      ((P0.b32 5).toNat - 1) * (P0.b32 7).toNat + (P0.b32 4).toNat < 2 ^ 31 ∧
      ((P0.b32 3).toNat - 1) * (P0.b32 8).toNat + (P0.b32 4).toNat < 2 ^ 31 ∧
      (P0.b64 0).toNat % 16 = 0 ∧ (P0.b64 1).toNat % 16 = 0 ∧ (P0.b64 2).toNat % 16 = 0
    decide
  · intro b hb
    have hb' : b ∈ [(⟨0, 512, false⟩ : Buffer), ⟨4096, 4096, false⟩, ⟨8192, 4096, true⟩] := hb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb'
    rcases hb' with h | h | h <;> subst h <;> decide
  · show List.Pairwise _ [(⟨0, 512, false⟩ : Buffer), ⟨4096, 4096, false⟩, ⟨8192, 4096, true⟩]
    refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, List.Pairwise.nil⟩⟩⟩
    · intro b hb
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
      rcases hb with h | h <;> subst h
      · intro hw; simp at hw
      · intro _ hov
        have := RaceLib.overlap_global hov (by decide) (by decide)
        simp at this
    · intro b hb
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
      subst hb
      intro _ hov
      have := RaceLib.overlap_global hov (by decide) (by decide)
      simp at this
    · intro b hb; simp at hb

end PL

theorem plainGemm_launchExists' : LaunchExists :=
  ⟨2, 1, 1, 2, PL.G0, PL.G0_valid, by decide⟩

--- AGENT
