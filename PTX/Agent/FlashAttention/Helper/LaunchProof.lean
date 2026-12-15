import Agent.FlashAttention.Spec

--- AGENT
def launchParams : Params where
  b32 := fun i =>
    match i with
    | 4 => 32768
    | 5 => 16384
    | 6 => 128
    | 7 => 128
    | 8 => 128
    | 9 => 128
    | 10 => 128
    | 11 => 128
    | 12 => 0x3F000000
    | _ => 0
  b64 := fun i =>
    match i with
    | 0 => 0x100000
    | 1 => 0x200000
    | 2 => 0x300000
    | 3 => 0x400000
    | _ => 0

def launchLane (k : BlockId 2 2 108) (w : Fin 4) (lane : Fin 32) : LaneState where
  r16 := fun _ => 0
  r32 := fun _ => 0
  r64 := fun _ => 0
  special := fun r =>
    match r with
    | SpecialReg.tidX => BitVec.ofNat 32 (32 * w.val + lane.val)
    | SpecialReg.ctaidX => BitVec.ofNat 32 k.1.val
    | SpecialReg.ctaidY => BitVec.ofNat 32 k.2.1.val
    | SpecialReg.ctaidZ => BitVec.ofNat 32 k.2.2.val
  pred := fun _ => false

def launchStart : Grid 2 2 108 4 where
  warp := launchLane
  async := fun _ _ _ => { pending := [], groups := [], completed := 0 }
  shared := fun _ _ => 0
  global := fun _ => 0
  params := launchParams

theorem global_no_overlap (a b : BitVec 64) (m n : Nat) (hab : a.toNat + m ≤ b.toNat)
    (hb : b.toNat + n ≤ 2 ^ 64) : ¬ (Range.global a m).overlap (Range.global b n) := by
  rintro (⟨x, h, _⟩ | ⟨x, ⟨i, hi, rfl⟩, ⟨j, hj, hx⟩⟩)
  · exact h
  · have h := congrArg BitVec.toNat hx
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h
    omega

theorem launchStart_valid : (flashRule.launch 2 2 108 launchStart.params).valid := by
  refine ⟨by decide, ?_, ?_⟩
  · intro b hb
    simp only [LaunchRule.launch, flashRule, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> decide
  · simp only [LaunchRule.launch, flashRule, List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro h; simp at h
    · intro h; simp at h
    · intro _; exact global_no_overlap _ _ _ _ (by decide) (by decide)
    · intro h; simp at h
    · intro _; exact global_no_overlap _ _ _ _ (by decide) (by decide)
    · intro _; exact global_no_overlap _ _ _ _ (by decide) (by decide)
    · intro a' h; exact h.elim

theorem flashAttention_launchExists' : LaunchExists := by
  refine ⟨2, 2, 108, 4, launchStart, ?_, by decide⟩
  refine ⟨?_, by decide, by decide, by decide, by decide, ?_, rfl, ?_, ?_, trivial, launchStart_valid⟩
  · intro k w lane
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro j w lane
    rfl
  · exact ⟨rfl, by decide, by decide⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩
--- AGENT
