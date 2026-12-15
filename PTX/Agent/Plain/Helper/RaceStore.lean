--- AGENT
import Agent.Plain.Helper.RaceSrc

/-! Facts about the values of the registers of plainGemm. Part 5: stores to C, the policy for
global memory, divisors, branch predicates. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace M
open RaceLib

theorem C_core (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64)
    (rr : BitVec 32) (x : Nat) (hr : rr.toNat = x) (hx : x < Mn P) (hc : ccol P p t + 8 ≤ Nn P) :
    (wide true (rr * V.r43 P) * wide true (2 : BitVec 32) + V.q15 P +
      wide true (V.r7 (tv t) (BitVec.ofNat 32 p) P) * wide true (2 : BitVec 32)).toNat =
      Ca P + 2 * (x * Sc P + ccol P p t) := by
  have b := h.bnd; have hbc := h.bc; have hlc := l.c; have hnsc := h.nsc
  have b1 := b.n; have b2 := b.m
  have tvv := thrV P h p hp t
  have xs : x * Sc P ≤ (Mn P - 1) * Sc P := Nat.mul_le_mul_right _ (by omega)
  have e1 : (rr * V.r43 P).toNat = x * Sc P := BV.mul_nat _ _ _ _ hr rfl (by omega)
  have e2 := BV.wide_nat _ _ e1 (by omega)
  have e3 := BV.mul64_nat _ _ _ _ e2 w2 (by omega)
  have e4 := BV.add64_nat _ (V.q15 P) _ (Ca P) e3 rfl (by omega)
  have e5 := BV.wide_nat _ _ tvv.r7 (by omega)
  have e6 := BV.mul64_nat _ _ _ _ e5 w2 (by omega)
  rw [BV.add64_nat _ _ _ _ e4 e6 (by omega)]; omega

/-- a store of 16 bytes at `q` to C by thread `t` of block `p`, row index `i` -/
def StC (P : Params) (p : Nat) (t : Fin 64) (i : Nat) (q : BitVec 64) : Prop :=
  i < 4 ∧ q.toNat = Ca P + 2 * (crow P p t i * Sc P + ccol P p t) ∧ crow P p t i < Mn P ∧
  ccol P p t + 8 ≤ Nn P

theorem guard_C (P : Params) (h : PR P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    (V.Lp26 (tv t) (BitVec.ofNat 32 p) P = true → crow P p t 1 < Mn P ∧ ccol P p t + 8 ≤ Nn P) ∧
    (V.Lp27 (tv t) (BitVec.ofNat 32 p) P = true → crow P p t 3 < Mn P ∧ ccol P p t + 8 ≤ Nn P) := by
  have b := h.bnd
  have tvv := thrV P h p hp t
  have hm := h.m16; have hn := h.n16; have b1 := b.n; have b2 := b.m
  have tl := t.isLt
  have cb := tvv.cb; have rb := tvv.rb
  have e30 : V.Lp30 (tv t) (BitVec.ofNat 32 p) P = decide (ccol P p t < Nn P) :=
    BV.slt_nat _ (V.r41 P) (ccol P p t) (Nn P) tvv.r7 rfl (by omega) (by omega)
  have e28 : V.Lp28 (tv t) (BitVec.ofNat 32 p) P = decide (crow P p t 0 < Mn P) :=
    BV.slt_nat _ (V.r40 P) (crow P p t 0) (Mn P) tvv.w0 rfl (by unfold crow at rb ⊢; omega)
      (by omega)
  have e29 : V.Lp29 (tv t) (BitVec.ofNat 32 p) P = decide (crow P p t 2 < Mn P) :=
    BV.slt_nat _ (V.r40 P) (crow P p t 2) (Mn P) tvv.w2 rfl (by unfold crow at rb ⊢; omega)
      (by omega)
  constructor
  · intro hg
    have hg' : (V.Lp28 (tv t) (BitVec.ofNat 32 p) P && V.Lp30 (tv t) (BitVec.ofNat 32 p) P) = true := hg
    rw [e28, e30] at hg'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg'
    unfold crow at hg' ⊢; omega
  · intro hg
    have hg' : (V.Lp29 (tv t) (BitVec.ofNat 32 p) P && V.Lp30 (tv t) (BitVec.ofNat 32 p) P) = true := hg
    rw [e29, e30] at hg'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg'
    unfold crow at hg' ⊢; omega

theorem st_C0 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64)
    (hg : V.Lp26 (tv t) (BitVec.ofNat 32 p) P = true) :
    StC P p t 0 (V.Lq50 (tv t) (BitVec.ofNat 32 p) P) := by
  obtain ⟨h1, h2⟩ := (guard_C P h p hp t).1 hg
  have h0 : crow P p t 0 < Mn P := by unfold crow at h1 ⊢; omega
  exact ⟨by decide, C_core P h l p hp t _ _ (thrV P h p hp t).w0 h0 h2, h0, h2⟩

theorem st_C1 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64)
    (hg : V.Lp26 (tv t) (BitVec.ofNat 32 p) P = true) :
    StC P p t 1 (V.Lq51 (tv t) (BitVec.ofNat 32 p) P) := by
  obtain ⟨h1, h2⟩ := (guard_C P h p hp t).1 hg
  exact ⟨by decide, C_core P h l p hp t _ _ (thrV P h p hp t).w1 h1 h2, h1, h2⟩

theorem st_C2 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64)
    (hg : V.Lp27 (tv t) (BitVec.ofNat 32 p) P = true) :
    StC P p t 2 (V.Lq52 (tv t) (BitVec.ofNat 32 p) P) := by
  obtain ⟨h1, h2⟩ := (guard_C P h p hp t).2 hg
  have h0 : crow P p t 2 < Mn P := by unfold crow at h1 ⊢; omega
  exact ⟨by decide, C_core P h l p hp t _ _ (thrV P h p hp t).w2 h0 h2, h0, h2⟩

theorem st_C3 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64)
    (hg : V.Lp27 (tv t) (BitVec.ofNat 32 p) P = true) :
    StC P p t 3 (V.Lq53 (tv t) (BitVec.ofNat 32 p) P) := by
  obtain ⟨h1, h2⟩ := (guard_C P h p hp t).2 hg
  exact ⟨by decide, C_core P h l p hp t _ _ (thrV P h p hp t).w3 h1 h2, h1, h2⟩

/-- a store to C is aligned and inside buffer C -/
theorem stC_safe (P : Params) (h : PR P) (p : Nat) (t : Fin 64) (i : Nat) (q : BitVec 64)
    (s : StC P p t i q) : q.toNat % 16 = 0 ∧ Ca P ≤ q.toNat ∧
      q.toNat + 16 ≤ Ca P + 2 * ((Mn P - 1) * Sc P + Nn P) := by
  obtain ⟨_, hq, hr, hc⟩ := s
  have c8 : ccol P p t % 8 = 0 := by unfold ccol; omega
  have m8 : (crow P p t i * Sc P) % 8 = 0 := BV.mul_mod_right 8 _ _ (by have := h.sc16; omega)
  have xs : crow P p t i * Sc P ≤ (Mn P - 1) * Sc P := Nat.mul_le_mul_right _ (by omega)
  have := h.c16
  omega

/-- stores of two different threads of the grid are 16 bytes apart -/
theorem stC_apart (P : Params) (h : PR P) (p p' : Nat) (hp : p < gm P * gn P)
    (hp' : p' < gm P * gn P) (t t' : Fin 64) (hne : p ≠ p' ∨ t ≠ t') (i i' : Nat) (q q' : BitVec 64)
    (s : StC P p t i q) (s' : StC P p' t' i' q') :
    q.toNat + 16 ≤ q'.toNat ∨ q'.toNat + 16 ≤ q.toNat := by
  obtain ⟨hi, hq, hr, hc⟩ := s
  obtain ⟨hi', hq', hr', hc'⟩ := s'
  have tl := t.isLt; have tl' := t'.isLt
  have hnsc := h.nsc
  have key : crow P p t i ≠ crow P p' t' i' ∨ ccol P p t ≠ ccol P p' t' := by
    by_cases e : p = p'
    · subst e
      have ht : t.val ≠ t'.val := fun hh => (hne.resolve_left (fun x => x rfl)) (Fin.ext hh)
      unfold crow ccol; omega
    · by_cases c1 : crow P p t i = crow P p' t' i'
      · by_cases c2 : ccol P p t = ccol P p' t'
        · exfalso; apply e
          exact swz_inj P h p p' hp hp' (by unfold crow at c1; omega) (by unfold ccol at c2; omega)
        · exact Or.inr c2
      · exact Or.inl c1
  have c8 : ccol P p t % 8 = 0 := by unfold ccol; omega
  have c8' : ccol P p' t' % 8 = 0 := by unfold ccol; omega
  generalize crow P p t i = r at hq hr key
  generalize crow P p' t' i' = r' at hq' hr' key
  generalize ccol P p t = c at hq hc key c8
  generalize ccol P p' t' = c' at hq' hc' key c8'
  rcases Nat.lt_trichotomy r r' with lt | eq | gt
  · have x := Nat.mul_le_mul_right (Sc P) (show r + 1 ≤ r' from lt)
    rw [Nat.add_mul, Nat.one_mul] at x
    omega
  · subst eq; omega
  · have x := Nat.mul_le_mul_right (Sc P) (show r' + 1 ≤ r from gt)
    rw [Nat.add_mul, Nat.one_mul] at x
    omega

/-! ### the policy for global memory -/

/-- global accesses of thread `t` of block `p`: reads inside A or B (or empty), stores to C -/
def GOKp (P : Params) (p : Nat) (t : Fin 64) (a : Access) : Prop :=
  (a.write = false ∧ ∃ src sz, a.range = Range.global src sz ∧ (sz = 0 ∨
      (Aa P ≤ src.toNat ∧ src.toNat + sz ≤ Aa P + 2 * ((Mn P - 1) * Sa P + Kn P)) ∨
      (Ba P ≤ src.toNat ∧ src.toNat + sz ≤ Ba P + 2 * ((Kn P - 1) * Sb P + Nn P)))) ∨
  (a.write = true ∧ a.kind ≠ AccessKind.copyLoad ∧ ∃ q i, a.range = Range.global q 16 ∧ StC P p t i q)

theorem overlap_symm {r s : Range} (h : r.overlap s) : s.overlap r := by
  rcases h with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
  · exact Or.inl ⟨a, h2, h1⟩
  · exact Or.inr ⟨a, h2, h1⟩

theorem no_overlap_zero (r : Range) (q : BitVec 64) : ¬ (Range.global q 0).overlap r := by
  rintro (⟨a, h, _⟩ | ⟨a, ⟨i, hi, _⟩, _⟩)
  · exact h
  · exact absurd hi (Nat.not_lt_zero _)

theorem rd_wr (P : Params) (h : PR P) (l : LV P) (p : Nat) (t : Fin 64) (a a' : Access)
    (src : BitVec 64) (sz : Nat) (hr : a.range = Range.global src sz)
    (hsz : sz = 0 ∨
      (Aa P ≤ src.toNat ∧ src.toNat + sz ≤ Aa P + 2 * ((Mn P - 1) * Sa P + Kn P)) ∨
      (Ba P ≤ src.toNat ∧ src.toNat + sz ≤ Ba P + 2 * ((Kn P - 1) * Sb P + Nn P)))
    (q : BitVec 64) (i : Nat) (hr' : a'.range = Range.global q 16) (s : StC P p t i q)
    (hov : a.range.overlap a'.range) : False := by
  rw [hr, hr'] at hov
  have sf := stC_safe P h p t i q s
  have la := l.a; have lb := l.b; have lc := l.c; have lac := l.ac; have lbc := l.bc
  rcases hsz with z | inA | inB
  · subst z; exact no_overlap_zero _ _ hov
  · have := overlap_global hov (by omega) (by omega); omega
  · have := overlap_global hov (by omega) (by omega); omega

theorem gok_nc (P : Params) (h : PR P) (l : LV P) (p p' : Nat) (hp : p < gm P * gn P)
    (hp' : p' < gm P * gn P) (t t' : Fin 64) (hne : p ≠ p' ∨ t ≠ t') (a a' : Access)
    (g : GOKp P p t a) (g' : GOKp P p' t' a') (hov : a.range.overlap a'.range)
    (hw : a.write = true ∨ a'.write = true) : False := by
  rcases g with ⟨w, src, sz, hr, hsz⟩ | ⟨w, _, q, i, hr, s⟩
  · rcases g' with ⟨w', _⟩ | ⟨w', _, q', i', hr', s'⟩
    · rcases hw with x | x
      · rw [w] at x; cases x
      · rw [w'] at x; cases x
    · exact rd_wr P h l p' t' a a' src sz hr hsz q' i' hr' s' hov
  · rcases g' with ⟨w', src', sz', hr', hsz'⟩ | ⟨w', _, q', i', hr', s'⟩
    · exact rd_wr P h l p t a' a src' sz' hr' hsz' q i hr s (overlap_symm hov)
    · rw [hr, hr'] at hov
      have sf := stC_safe P h p t i q s
      have sf' := stC_safe P h p' t' i' q' s'
      have lc := l.c
      have := overlap_global hov (by omega) (by omega)
      have := stC_apart P h p p' hp hp' t t' hne i i' q q' s s'
      omega

theorem gok_self (P : Params) (h : PR P) (l : LV P) (p : Nat) (t : Fin 64) (a a' : Access)
    (g : GOKp P p t a) (g' : GOKp P p t a') (hov : a.range.overlap a'.range)
    (hw : a.write = true ∨ a'.write = true) : a.kind ≠ AccessKind.copyLoad := by
  rcases g with ⟨w, src, sz, hr, hsz⟩ | ⟨_, c, _⟩
  · rcases g' with ⟨w', _⟩ | ⟨w', _, q', i', hr', s'⟩
    · rcases hw with x | x
      · rw [w] at x; cases x
      · rw [w'] at x; cases x
    · exact (rd_wr P h l p t a a' src sz hr hsz q' i' hr' s' hov).elim
  · exact c

/-! ### divisors and branch predicates -/

theorem div_ne (P : Params) (h : PR P) (p : Nat) (hp : p < gm P * gn P) :
    V.r91 P ≠ 0 ∧ V.r97 (BitVec.ofNat 32 p) P ≠ 0 ∧ V.r40 P ≠ 0 ∧ V.r41 P ≠ 0 := by
  have pv := pidV P h p hp
  have s := swz P h p hp
  have z : (0 : BitVec 32).toNat = 0 := rfl
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have x := congrArg BitVec.toNat e
    rw [pv.r91, z] at x
    have := s.gn1; unfold G at x; omega
  · have x := congrArg BitVec.toNat e
    rw [pv.r97, z] at x
    have := s.s1; omega
  · have x : Mn P = 0 := congrArg BitVec.toNat e
    have := h.m0; omega
  · have x : Nn P = 0 := congrArg BitVec.toNat e
    have := h.n0; omega

theorem p1_false (P : Params) (h : PR P) : V.p1 P = false := by
  have b := h.bnd.k
  have b1 := h.bnd.k1
  have x := BV.slt_nat (V.r122 P) 32#32 (Kn P + 31) 32 (r122v P h) rfl (by omega) (by omega)
  show BitVec.slt (V.r122 P) 32#32 = false
  rw [x]; exact decide_eq_false (by omega)

theorem p25_iff (P : Params) (h : PR P) (j : Nat) (hj : j < nit P) :
    V.Lp25 P (c335 j) = true ↔ j + 1 ≠ nit P := by
  have nb := nit_b P h
  show ((V.r10 P) != (V.Lr335 (c335 j))) = true ↔ _
  rw [n335, bne_iff_ne]
  constructor
  · intro hne e; apply hne; apply BitVec.eq_of_toNat_eq
    rw [v_r10 P h, c335v (j + 1) (by omega)]; omega
  · intro hne e; apply hne
    have x := congrArg BitVec.toNat e
    rw [v_r10 P h, c335v (j + 1) (by omega)] at x; omega

end M
--- AGENT
