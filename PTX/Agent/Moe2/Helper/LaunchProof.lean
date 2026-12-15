import Agent.Moe2.Spec

--- AGENT
def moe2TokVal (i : Nat) : Nat := if i % 64 < 32 then 2 * (i % 64) + i / 64 else 64

def moe2Mem : GlobalMem := fun a =>
  if 327680 ≤ a.toNat ∧ a.toNat < 328192 then
    (if (a.toNat - 327680) % 4 = 0 then BitVec.ofNat 8 (moe2TokVal ((a.toNat - 327680) / 4)) else 0)
  else if a.toNat = 393220 then 1
  else if a.toNat = 458752 then 128
  else 0

def moe2Params : Params where
  b32 := fun i =>
    match i with
    | 7 => 128 | 8 => 64 | 9 => 128 | 10 => 64 | 11 => 64 | 12 => 8192 | 13 => 64 | 14 => 128
    | _ => 0
  b64 := fun i =>
    match i with
    | 0 => 65536 | 1 => 131072 | 2 => 196608 | 3 => 262144 | 4 => 327680 | 5 => 393216
    | 6 => 458752 | _ => 0

def moe2Start : Grid 4 1 1 4 where
  warp := fun k w lane =>
    { r16 := fun _ => 0, r32 := fun _ => 0, r64 := fun _ => 0,
      special := fun s =>
        match s with
        | SpecialReg.tidX => BitVec.ofNat 32 (32 * w.val + lane.val)
        | SpecialReg.ctaidX => BitVec.ofNat 32 k.1.val
        | SpecialReg.ctaidY => BitVec.ofNat 32 k.2.1.val
        | SpecialReg.ctaidZ => BitVec.ofNat 32 k.2.2.val,
      pred := fun _ => false }
  async := fun _ _ _ => { pending := [], groups := [], completed := 0 }
  shared := fun _ _ => 0
  global := moe2Mem
  params := moe2Params

theorem moe2_read32_low (m : GlobalMem) (a : BitVec 64) (h1 : m (a + 1) = 0) (h2 : m (a + 2) = 0)
    (h3 : m (a + 3) = 0) : (m.read32 a).toNat = (m a).toNat := by
  change ((m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m (a + 0)) : BitVec 32).toNat = _
  rw [h1, h2, h3]
  simp [BitVec.toNat_append, BitVec.add_zero]

theorem moe2_no_overlap (a b : BitVec 64) (s t : Nat)
    (h : a.toNat + s ≤ b.toNat ∨ b.toNat + t ≤ a.toNat)
    (ha : a.toNat + s ≤ 2 ^ 64) (hb : b.toNat + t ≤ 2 ^ 64) :
    ¬ (Range.global a s).overlap (Range.global b t) := by
  intro hov
  rcases hov with ⟨x, hx, _⟩ | ⟨x, ⟨i, hi, hxi⟩, ⟨j, hj, hxj⟩⟩
  · exact hx
  · have hE := congrArg BitVec.toNat (hxi.trans hxj.symm)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hE
    omega

theorem moe2_tok (i : Nat) (hi : i < 128) :
    (moe2Mem.read32 (327680#64 + BitVec.ofNat 64 (4 * i))).toNat = moe2TokVal i := by
  have hk : ∀ r, r < 4 →
      (327680#64 + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 r).toNat = 327680 + 4 * i + r := by
    intro r hr
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have h0 : (327680#64 + BitVec.ofNat 64 (4 * i)).toNat = 327680 + 4 * i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hz : ∀ r, 0 < r → r < 4 →
      moe2Mem (327680#64 + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 r) = 0 := by
    intro r hr0 hr
    unfold moe2Mem
    rw [hk r hr]
    have h1 : 327680 ≤ 327680 + 4 * i + r ∧ 327680 + 4 * i + r < 328192 := by omega
    have h2 : ¬ (327680 + 4 * i + r - 327680) % 4 = 0 := by omega
    simp only [h1, h2, and_self, ite_true, ite_false]
  rw [moe2_read32_low _ _ (hz 1 (by decide) (by decide)) (hz 2 (by decide) (by decide))
    (hz 3 (by decide) (by decide))]
  unfold moe2Mem
  rw [h0]
  have h1 : 327680 ≤ 327680 + 4 * i ∧ 327680 + 4 * i < 328192 := by omega
  have h2 : (327680 + 4 * i - 327680) % 4 = 0 := by omega
  have h3 : (327680 + 4 * i - 327680) / 4 = i := by omega
  simp only [h1, h2, h3, and_self, ite_true]
  have h4 : moe2TokVal i < 256 := by unfold moe2TokVal; split <;> omega
  simp only [BitVec.toNat_ofNat]
  omega

theorem moeGemm2_launchExists' : LaunchExists := by
  refine ⟨2, 4, 1, 1, 4, moe2Start, ?_, by decide⟩
  have hp7 : (moe2Start.params.b32 7).toNat = 128 := rfl
  have hp8 : (moe2Start.params.b32 8).toNat = 64 := rfl
  have hp9 : (moe2Start.params.b32 9).toNat = 128 := rfl
  have hp10 : (moe2Start.params.b32 10).toNat = 64 := rfl
  have hp11 : (moe2Start.params.b32 11).toNat = 64 := rfl
  have hp12 : (moe2Start.params.b32 12).toNat = 8192 := rfl
  have hp13 : (moe2Start.params.b32 13).toNat = 64 := rfl
  have hp14 : (moe2Start.params.b32 14).toNat = 128 := rfl
  have hq0 : moe2Start.params.b64 0 = 65536#64 := rfl
  have hq1 : moe2Start.params.b64 1 = 131072#64 := rfl
  have hq2 : moe2Start.params.b64 2 = 196608#64 := rfl
  have hq3 : moe2Start.params.b64 3 = 262144#64 := rfl
  have hq4 : moe2Start.params.b64 4 = 327680#64 := rfl
  have hq5 : moe2Start.params.b64 5 = 393216#64 := rfl
  have hq6 : moe2Start.params.b64 6 = 458752#64 := rfl
  have hg : moe2Start.global = moe2Mem := rfl
  have hnp : (moe2Mem.read32 458752#64).toNat = 128 := by
    rw [moe2_read32_low _ _ (by decide) (by decide) (by decide)]
    decide
  have hex : ∀ j, 64 * j < 128 →
      (moe2Mem.read32 (393216#64 + BitVec.ofNat 64 (4 * j))).toNat < 2 := by
    intro j hj
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · rw [moe2_read32_low _ _ (by decide) (by decide) (by decide)]
      decide
    · rw [moe2_read32_low _ _ (by decide) (by decide) (by decide)]
      decide
  unfold Grid.validLaunch
  simp only [moe2Rule, LaunchRule.launch, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hq0, hq1, hq2,
    hq3, hq4, hq5, hq6, hg, hnp]
  refine ⟨?_, by decide, by decide, by decide, by decide, ?_, rfl, by decide, by decide, ⟨by decide, ?_, ?_, hex⟩, ?_⟩
  · intro k w lane
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro j w lane
    rfl
  · intro i hi
    rw [moe2_tok i (by omega)]
    unfold moe2TokVal
    split <;> omega
  · intro i j hi hj hlt heq
    rw [moe2_tok i (by omega)] at hlt heq
    rw [moe2_tok j (by omega)] at heq
    unfold moe2TokVal at hlt heq
    by_cases h1 : i % 64 < 32 <;> by_cases h2 : j % 64 < 32 <;>
      simp only [h1, h2, ite_true, ite_false] at hlt heq <;> omega
  · unfold Launch.valid
    refine ⟨by decide, ?_, ?_⟩
    · intro b hb
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
        forall_eq]
      and_intros
      all_goals first
        | exact fun _ => moe2_no_overlap _ _ _ _ (by decide) (by decide) (by decide)
        | exact fun _ h => h.elim
        | exact List.Pairwise.nil
--- AGENT
