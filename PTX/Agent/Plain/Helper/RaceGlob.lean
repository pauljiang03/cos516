--- AGENT
import Agent.Plain.Helper.RaceMath
import Agent.Plain.Helper.RaceBV
import Agent.Plain.Spec

/-! Facts about the values of the registers of plainGemm. Part 3: launch parameters, block id,
addresses in global memory. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace M
open RaceLib

abbrev Mn (P : Params) : Nat := (P.b32 3).toNat
abbrev Nn (P : Params) : Nat := (P.b32 4).toNat
abbrev Kn (P : Params) : Nat := (P.b32 5).toNat
abbrev Sa (P : Params) : Nat := (P.b32 6).toNat
abbrev Sb (P : Params) : Nat := (P.b32 7).toNat
abbrev Sc (P : Params) : Nat := (P.b32 8).toNat
abbrev Aa (P : Params) : Nat := (P.b64 0).toNat
abbrev Ba (P : Params) : Nat := (P.b64 1).toNat
abbrev Ca (P : Params) : Nat := (P.b64 2).toNat

/-- the conditions of `plainRule.params` -/
structure PR (P : Params) : Prop where
  m0 : 0 < Mn P
  m16 : Mn P % 16 = 0
  n0 : 0 < Nn P
  n16 : Nn P % 16 = 0
  k0 : 0 < Kn P
  k16 : Kn P % 16 = 0
  sa0 : 0 < Sa P
  sa16 : Sa P % 16 = 0
  sb0 : 0 < Sb P
  sb16 : Sb P % 16 = 0
  nsc : Nn P ≤ Sc P
  sc16 : Sc P % 16 = 0
  ba : (Mn P - 1) * Sa P + Kn P < 2 ^ 31
  bb : (Kn P - 1) * Sb P + Nn P < 2 ^ 31
  bc : (Mn P - 1) * Sc P + Nn P < 2 ^ 31
  a16 : Aa P % 16 = 0
  b16 : Ba P % 16 = 0
  c16 : Ca P % 16 = 0

theorem pr_of (P : Params) (h : plainRule.params P) : PR P := by
  have h' : 0 < Mn P ∧ Mn P % 16 = 0 ∧ 0 < Nn P ∧ Nn P % 16 = 0 ∧ 0 < Kn P ∧ Kn P % 16 = 0 ∧
      0 < Sa P ∧ Sa P % 16 = 0 ∧ 0 < Sb P ∧ Sb P % 16 = 0 ∧ Nn P ≤ Sc P ∧ Sc P % 16 = 0 ∧
      (Mn P - 1) * Sa P + Kn P < 2 ^ 31 ∧ (Kn P - 1) * Sb P + Nn P < 2 ^ 31 ∧
      (Mn P - 1) * Sc P + Nn P < 2 ^ 31 ∧ Aa P % 16 = 0 ∧ Ba P % 16 = 0 ∧ Ca P % 16 = 0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h'
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩

structure Bnd (P : Params) : Prop where
  m : Mn P < 2 ^ 27
  k : Kn P + 240 < 2 ^ 31
  n : Nn P < 2 ^ 27
  m1 : 16 ≤ Mn P
  n1 : 16 ≤ Nn P
  k1 : 16 ≤ Kn P
  sa1 : 16 ≤ Sa P
  sb1 : 16 ≤ Sb P
  sc1 : 16 ≤ Sc P
  mn : Mn P * Nn P < 2 ^ 31

theorem PR.bnd {P : Params} (h : PR P) : Bnd P := by
  have := h.m0; have := h.m16; have := h.n0; have := h.n16; have := h.k0; have := h.k16
  have := h.sa0; have := h.sa16; have := h.sb0; have := h.sb16; have := h.nsc; have := h.sc16
  have := h.ba; have := h.bb; have := h.bc
  have x1 : (Mn P - 1) * 16 ≤ (Mn P - 1) * Sa P := Nat.mul_le_mul_left _ (by omega)
  have x2 : 15 * Sa P ≤ (Mn P - 1) * Sa P := Nat.mul_le_mul_right _ (by omega)
  have x3 : 15 * Nn P ≤ (Mn P - 1) * Sc P := Nat.mul_le_mul (by omega) h.nsc
  have x4 : (Mn P - 1) * Nn P ≤ (Mn P - 1) * Sc P := Nat.mul_le_mul_left _ h.nsc
  have x5 : (Mn P - 1) * Nn P = Mn P * Nn P - Nn P := Nat.sub_one_mul _ _
  have x6 : Nn P ≤ Mn P * Nn P := Nat.le_mul_of_pos_left _ h.m0
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

def gm (P : Params) : Nat := (Mn P + 31) / 32
def gn (P : Params) : Nat := (Nn P + 63) / 64
def nit (P : Params) : Nat := (Kn P + 31) / 32

theorem cdiv_nat (x c : BitVec 32) (u s : Nat) (h : x.toNat + c.toNat < 2 ^ 31) :
    (BitVec.sshiftRight ((x + c) + ((BitVec.sshiftRight (x + c) 31) >>> u)) s).toNat =
      (x.toNat + c.toNat) / 2 ^ s := by
  have e1 : (x + c).toNat = x.toNat + c.toNat := BV.add_nat _ _ _ _ rfl rfl (by omega)
  have e2 : (BitVec.sshiftRight (x + c) 31).toNat = 0 := by
    rw [BV.sshr_nat _ 31 _ e1 h]; omega
  have e3 : ((BitVec.sshiftRight (x + c) 31) >>> u).toNat = 0 := by
    rw [BV.ushr_nat _ u _ e2]; exact Nat.zero_div _
  have e4 := BV.add_nat _ _ _ _ e1 e3 (by omega)
  rw [BV.sshr_nat _ s _ e4 (by omega)]; rfl

theorem v_r85 (P : Params) (h : PR P) : (V.r85 P).toNat = gm P := by
  have b := h.bnd.m
  exact cdiv_nat (V.r40 P) 31 27 5 (by show Mn P + 31 < 2 ^ 31; omega)

theorem v_r90 (P : Params) (h : PR P) : (V.r90 P).toNat = gn P := by
  have b := h.bnd.n
  exact cdiv_nat (V.r41 P) 63 26 6 (by show Nn P + 63 < 2 ^ 31; omega)

theorem v_r10 (P : Params) (h : PR P) : (V.r10 P).toNat = nit P := by
  have b := h.bnd.k
  exact cdiv_nat (V.r42 P) 31 27 5 (by show Kn P + 31 < 2 ^ 31; omega)

/-! ### block id -> (pid_m, pid_n) -/

def G (P : Params) : Nat := 8 * gn P
def gid (P : Params) (p : Nat) : Nat := p / G P
def gsz (P : Params) (p : Nat) : Nat := min (gm P - 8 * gid P p) 8
def pq (P : Params) (p : Nat) : Nat := p % G P
def pn (P : Params) (p : Nat) : Nat := pq P p / gsz P p
def pm (P : Params) (p : Nat) : Nat := pq P p % gsz P p + 8 * gid P p

structure Swz (P : Params) (p : Nat) : Prop where
  g : 8 * gid P p < gm P
  s1 : 1 ≤ gsz P p
  s8 : gsz P p ≤ 8
  pm : pm P p < gm P
  pn : pn P p < gn P
  p31 : p < 2 ^ 31
  gmM : gm P ≤ Mn P
  gnN : gn P ≤ Nn P
  gn1 : 1 ≤ gn P
  gm32 : 32 * gm P ≤ Mn P + 31
  gn64 : 64 * gn P ≤ Nn P + 63

theorem swz (P : Params) (h : PR P) (p : Nat) (hp : p < gm P * gn P) : Swz P p := by
  have b := h.bnd
  have b1 := b.m1; have b2 := b.n1; have b3 := b.mn
  have hgm : gm P ≤ Mn P := by unfold gm; omega
  have hgn : gn P ≤ Nn P := by unfold gn; omega
  have hgn1 : 1 ≤ gn P := by unfold gn; omega
  have hmn : gm P * gn P ≤ Mn P * Nn P := Nat.mul_le_mul hgm hgn
  have d1 : gid P p * G P ≤ p := Nat.div_mul_le_self _ _
  have hg : 8 * gid P p < gm P := by
    apply Nat.lt_of_mul_lt_mul_right (a := gn P)
    have : 8 * gid P p * gn P = gid P p * G P := by unfold G; ac_rfl
    omega
  have hs1 : 1 ≤ gsz P p := by unfold gsz; omega
  have hs8 : gsz P p ≤ 8 := by unfold gsz; omega
  have hq : pq P p < G P := Nat.mod_lt _ (by unfold G; omega)
  have hq2 : pq P p % gsz P p < gsz P p := Nat.mod_lt _ (by omega)
  have hpm : pm P p < gm P := by unfold pm; unfold gsz at hq2 ⊢; omega
  have hpn : pn P p < gn P := by
    unfold pn
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    by_cases c : gm P - 8 * gid P p < 8
    · have e : gsz P p = gm P - 8 * gid P p := by unfold gsz; omega
      rw [e]
      have dm := Nat.div_add_mod p (G P)
      have e2 : G P * (p / G P) = 8 * gid P p * gn P := by unfold G gid; ac_rfl
      have e3 : gn P * (gm P - 8 * gid P p) = gm P * gn P - 8 * gid P p * gn P := by
        rw [Nat.mul_comm, Nat.sub_mul]
      have e4 : 8 * gid P p * gn P ≤ gm P * gn P := Nat.mul_le_mul_right _ (by omega)
      unfold pq; omega
    · have e : gsz P p = 8 := by unfold gsz; omega
      rw [e]; unfold G at hq; omega
  exact ⟨hg, hs1, hs8, hpm, hpn, by omega, hgm, hgn, hgn1, by unfold gm; omega, by unfold gn; omega⟩

theorem swz_inj (P : Params) (h : PR P) (p p' : Nat) (hp : p < gm P * gn P)
    (hp' : p' < gm P * gn P) (e1 : pm P p = pm P p') (e2 : pn P p = pn P p') : p = p' := by
  have a1 := swz P h p hp
  have a2 := swz P h p' hp'
  have m1 : pq P p % gsz P p < gsz P p := Nat.mod_lt _ a1.s1
  have m2 : pq P p' % gsz P p' < gsz P p' := Nat.mod_lt _ a2.s1
  have s1 := a1.s8; have s2 := a2.s8
  have eg : gid P p = gid P p' := by unfold pm at e1; omega
  have es : gsz P p = gsz P p' := by unfold gsz; rw [eg]
  have d1 := Nat.div_add_mod (pq P p) (gsz P p)
  have d2 := Nat.div_add_mod (pq P p') (gsz P p')
  have e3 : gsz P p * (pq P p / gsz P p) = gsz P p' * (pq P p' / gsz P p') := by
    unfold pn at e2; rw [e2, es]
  have eq : pq P p = pq P p' := by unfold pm at e1; omega
  have c1 := Nat.div_add_mod p (G P)
  have c2 := Nat.div_add_mod p' (G P)
  have e4 : G P * (p / G P) = G P * (p' / G P) := by unfold gid at eg; rw [eg]
  unfold pq at eq; omega

/-- Nat values of the registers that depend only on the block id -/
structure PidV (P : Params) (p : Nat) : Prop where
  r91 : (V.r91 P).toNat = G P
  r97 : (V.r97 (BitVec.ofNat 32 p) P).toNat = gsz P p
  r100 : (V.r100 (BitVec.ofNat 32 p) P).toNat = pn P p
  r103 : (V.r103 (BitVec.ofNat 32 p) P).toNat = pm P p
  r1 : (V.r1 (BitVec.ofNat 32 p) P).toNat = pm P p * 2 ^ 5
  r110 : (V.r110 (BitVec.ofNat 32 p) P).toNat = pn P p * 2 ^ 6

theorem pidV (P : Params) (h : PR P) (p : Nat) (hp : p < gm P * gn P) : PidV P p := by
  have b := h.bnd
  have s := swz P h p hp
  have b1 := b.m; have b2 := b.n; have b3 := s.p31; have b4 := s.gmM; have b5 := s.gnN
  have b11 := s.gm32; have b12 := s.gn64
  have b6 := s.g; have b7 := s.s1; have b8 := s.s8; have b9 := s.pm; have b10 := s.pn
  have e85 := v_r85 P h
  have e91 : (V.r91 P).toNat = G P := by
    have := BV.shl_nat (V.r90 P) 3 _ (v_r90 P h) (by omega)
    show (V.r90 P <<< 3).toNat = _
    rw [this]; unfold G; omega
  have hG : 8 ≤ G P := by unfold G; have := s.gn1; omega
  have hGb : G P < 2 ^ 31 := by unfold G; omega
  have e80 : (V.r80 (BitVec.ofNat 32 p)).toNat = p := by
    show (BitVec.ofNat 32 p).toNat = p
    rw [BitVec.toNat_ofNat]; omega
  have e94 : (V.r94 (BitVec.ofNat 32 p) P).toNat = gid P p :=
    BV.sdiv_nat _ _ _ _ e80 e91 (by omega) hGb
  have e95 : (V.r95 (BitVec.ofNat 32 p) P).toNat = gid P p * 2 ^ 3 :=
    BV.shl_nat _ 3 _ e94 (by omega)
  have e96 : (V.r96 (BitVec.ofNat 32 p) P).toNat = gm P - gid P p * 2 ^ 3 :=
    BV.sub_nat _ _ _ _ e85 e95 (by omega)
  have e97 : (V.r97 (BitVec.ofNat 32 p) P).toNat = gsz P p := by
    unfold V.r97
    rw [BV.slt_nat _ 8 _ 8 e96 rfl (by omega) (by omega)]
    by_cases c : gm P - gid P p * 2 ^ 3 < 8
    · simp only [c, decide_true, ↓reduceIte]; rw [e96]; unfold gsz; omega
    · simp only [c, decide_false, Bool.false_eq_true, ↓reduceIte]
      show 8 = _
      unfold gsz; omega
  have d1 : gid P p * G P ≤ p := Nat.div_mul_le_self _ _
  have e98 : (V.r98 (BitVec.ofNat 32 p) P).toNat = gid P p * G P :=
    BV.mul_nat _ _ _ _ e94 e91 (by omega)
  have e99 : (V.r99 (BitVec.ofNat 32 p) P).toNat = pq P p := by
    have := BV.sub_nat _ _ _ _ e80 e98 d1
    show (V.r80 (BitVec.ofNat 32 p) - V.r98 (BitVec.ofNat 32 p) P).toNat = _
    rw [this]
    have dm := Nat.div_add_mod p (G P)
    rw [Nat.mul_comm] at dm
    unfold pq gid; omega
  have hq : pq P p ≤ p := Nat.mod_le _ _
  have e100 : (V.r100 (BitVec.ofNat 32 p) P).toNat = pn P p :=
    BV.sdiv_nat _ _ _ _ e99 e97 (by omega) (by omega)
  have d2 : pn P p * gsz P p ≤ pq P p := Nat.div_mul_le_self _ _
  have e101 : (V.r101 (BitVec.ofNat 32 p) P).toNat = pn P p * gsz P p :=
    BV.mul_nat _ _ _ _ e100 e97 (by omega)
  have e102 : (V.r102 (BitVec.ofNat 32 p) P).toNat = pq P p % gsz P p := by
    have := BV.sub_nat _ _ _ _ e99 e101 d2
    show (V.r99 (BitVec.ofNat 32 p) P - V.r101 (BitVec.ofNat 32 p) P).toNat = _
    rw [this]
    have dm := Nat.div_add_mod (pq P p) (gsz P p)
    rw [Nat.mul_comm] at dm
    unfold pn; omega
  have hq2 : pq P p % gsz P p < gsz P p := Nat.mod_lt _ b7
  have e103 : (V.r103 (BitVec.ofNat 32 p) P).toNat = pm P p := by
    have := BV.add_nat _ _ _ _ e102 e95 (by omega)
    show (V.r102 (BitVec.ofNat 32 p) P + V.r95 (BitVec.ofNat 32 p) P).toNat = _
    rw [this]; unfold pm; omega
  exact ⟨e91, e97, e100, e103, BV.shl_nat _ 5 _ e103 (by omega), BV.shl_nat _ 6 _ e100 (by omega)⟩

/-! ### values that depend on the thread -/

theorem tidV : ∀ t : Fin 64,
    (V.r104 (tv t)).toNat = t.val / 4 % 16 ∧ (V.r3 (tv t)).toNat = t.val / 8 ∧
    (V.r9 (tv t)).toNat = 8 * (t.val % 4) ∧ (V.r112 (tv t)).toNat = 8 * (t.val % 8) ∧
    (V.r4 (tv t)).toNat = t.val / 8 + 8 ∧ (V.r5 (tv t)).toNat = t.val / 8 + 16 ∧
    (V.r6 (tv t)).toNat = t.val / 8 + 24 ∧
    (V.r104 (tv t) ||| 16#32).toNat = t.val / 4 % 16 + 16 := by decide +kernel

/-- column of the first of the 8 elements of C that the thread stores -/
def ccol (P : Params) (p : Nat) (t : Fin 64) : Nat := 64 * pn P p + 8 * (t.val % 8)
/-- rows of C that the thread stores (i = 0..3) -/
def crow (P : Params) (p : Nat) (t : Fin 64) (i : Nat) : Nat := 32 * pm P p + t.val / 8 + 8 * i

structure ThrV (P : Params) (p : Nat) (t : Fin 64) : Prop where
  r108 : (V.r108 (tv t) (BitVec.ofNat 32 p) P).toNat = (32 * pm P p + t.val / 4 % 16) % Mn P
  r109 : (V.r109 (tv t) (BitVec.ofNat 32 p) P).toNat = (32 * pm P p + t.val / 4 % 16 + 16) % Mn P
  r7 : (V.r7 (tv t) (BitVec.ofNat 32 p) P).toNat = ccol P p t
  r113 : (V.r113 (tv t) (BitVec.ofNat 32 p) P).toNat = ccol P p t % Nn P
  w0 : (V.Lr252 (tv t) (BitVec.ofNat 32 p) P).toNat = crow P p t 0
  w1 : (V.Lr251 (tv t) (BitVec.ofNat 32 p) P).toNat = crow P p t 1
  w2 : (V.Lr250 (tv t) (BitVec.ofNat 32 p) P).toNat = crow P p t 2
  w3 : (V.Lr249 (tv t) (BitVec.ofNat 32 p) P).toNat = crow P p t 3
  cb : ccol P p t + 8 ≤ Nn P + 63 ∧ ccol P p t % 8 = 0
  rb : crow P p t 3 < Mn P + 31

theorem thrV (P : Params) (h : PR P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) : ThrV P p t := by
  have b := h.bnd
  have s := swz P h p hp
  have pv := pidV P h p hp
  have T := tidV t
  have b1 := b.m; have b2 := b.n; have b9 := s.pm; have b10 := s.pn
  have b11 := s.gm32; have b12 := s.gn64
  have tl := t.isLt
  have m1 : (V.r1 (BitVec.ofNat 32 p) P).toNat % 2 ^ 5 = 0 := by rw [pv.r1]; omega
  have orr : ∀ (x : BitVec 32) (y : Nat), x.toNat = y → y < 32 →
      (V.r1 (BitVec.ofNat 32 p) P ||| x).toNat = 32 * pm P p + y := by
    intro x y hx hy
    rw [BV.or_nat _ x 5 m1 (by rw [hx]; omega), pv.r1, hx]; omega
  have e106 : (V.r106 (tv t) (BitVec.ofNat 32 p) P).toNat = 32 * pm P p + t.val / 4 % 16 :=
    orr _ _ T.1 (by omega)
  have e107 : (V.r107 (tv t) (BitVec.ofNat 32 p) P).toNat = 32 * pm P p + t.val / 4 % 16 + 16 := by
    show ((V.r1 (BitVec.ofNat 32 p) P ||| V.r104 (tv t)) ||| 16#32).toNat = _
    rw [BitVec.or_assoc, orr _ _ T.2.2.2.2.2.2.2 (by omega)]; omega
  have m2 : (V.r110 (BitVec.ofNat 32 p) P).toNat % 2 ^ 6 = 0 := by rw [pv.r110]; omega
  have e7 : (V.r7 (tv t) (BitVec.ofNat 32 p) P).toNat = ccol P p t := by
    show (V.r110 (BitVec.ofNat 32 p) P ||| V.r112 (tv t)).toNat = _
    rw [BV.or_nat _ _ 6 m2 (by rw [T.2.2.2.1]; omega), pv.r110, T.2.2.2.1]; unfold ccol; omega
  have hc : ccol P p t < 2 ^ 31 := by unfold ccol; omega
  exact ⟨BV.srem_nat _ _ _ _ e106 rfl (by omega) (by omega),
    BV.srem_nat _ _ _ _ e107 rfl (by omega) (by omega), e7,
    BV.srem_nat _ _ _ _ e7 rfl hc (by omega),
    by rw [show V.Lr252 (tv t) (BitVec.ofNat 32 p) P = (V.r1 (BitVec.ofNat 32 p) P ||| V.r3 (tv t)) from rfl,
      orr _ _ T.2.1 (by omega)]; unfold crow; omega,
    by rw [show V.Lr251 (tv t) (BitVec.ofNat 32 p) P = (V.r1 (BitVec.ofNat 32 p) P ||| V.r4 (tv t)) from rfl,
      orr _ _ T.2.2.2.2.1 (by omega)]; unfold crow; omega,
    by rw [show V.Lr250 (tv t) (BitVec.ofNat 32 p) P = (V.r1 (BitVec.ofNat 32 p) P ||| V.r5 (tv t)) from rfl,
      orr _ _ T.2.2.2.2.2.1 (by omega)]; unfold crow; omega,
    by rw [show V.Lr249 (tv t) (BitVec.ofNat 32 p) P = (V.r1 (BitVec.ofNat 32 p) P ||| V.r6 (tv t)) from rfl,
      orr _ _ T.2.2.2.2.2.2.1 (by omega)]; unfold crow; omega,
    by unfold ccol; omega, by unfold crow; omega⟩

/-! ### sources of `cp.async` -/

/-- the launch facts about the three buffers, as numbers -/
structure LV (P : Params) : Prop where
  a : Aa P + 2 * ((Mn P - 1) * Sa P + Kn P) ≤ 2 ^ 64
  b : Ba P + 2 * ((Kn P - 1) * Sb P + Nn P) ≤ 2 ^ 64
  c : Ca P + 2 * ((Mn P - 1) * Sc P + Nn P) ≤ 2 ^ 64
  ac : Aa P + 2 * ((Mn P - 1) * Sa P + Kn P) ≤ Ca P ∨ Ca P + 2 * ((Mn P - 1) * Sc P + Nn P) ≤ Aa P
  bc : Ba P + 2 * ((Kn P - 1) * Sb P + Nn P) ≤ Ca P ∨ Ca P + 2 * ((Mn P - 1) * Sc P + Nn P) ≤ Ba P

/-- a source of `cp.async`: aligned for all threads; if the size is not 0 it is in buffer A or B -/
def SrcOK (P : Params) (src : BitVec 64) (sz : BitVec 32) : Prop :=
  sz.toNat ≤ 16 ∧ src.toNat % 16 = 0 ∧ (sz.toNat = 0 ∨
    (Aa P ≤ src.toNat ∧ src.toNat + sz.toNat ≤ Aa P + 2 * ((Mn P - 1) * Sa P + Kn P)) ∨
    (Ba P ≤ src.toNat ∧ src.toNat + sz.toNat ≤ Ba P + 2 * ((Kn P - 1) * Sb P + Nn P)))

def szA (P : Params) (t : Fin 64) (s : Nat) : BitVec 32 :=
  if 8 * (t.val % 4) + 32 * s < Kn P then 16 else 0

def szB (P : Params) (t : Fin 64) (i s : Nat) : BitVec 32 :=
  if t.val / 8 + 16 * i + 32 * s < Kn P then 16 else 0

theorem w2 : (wide true (2 : BitVec 32)).toNat = 2 := by decide

theorem A_core (P : Params) (h : PR P) (l : LV P) (t : Fin 64) (s : Nat) (rr : BitVec 32) (x : Nat)
    (hr : rr.toNat = x) (hx : x < Mn P) :
    SrcOK P (wide true (rr * V.r92 P + V.r9 (tv t)) * wide true (2 : BitVec 32) + V.q13 P +
      BitVec.ofNat 64 (64 * s)) (szA P t s) := by
  have b := h.bnd
  have e9 := (tidV t).2.2.1
  have hsa := h.sa16; have ha := h.a16; have hk := h.k16; have hba := h.ba; have hla := l.a
  have m8 : (rr.toNat * Sa P) % 8 = 0 := BV.mul_mod_right 8 _ _ (by omega)
  have r8 : (rr * V.r92 P + V.r9 (tv t)).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, e9]
    show (rr.toNat * Sa P % 2 ^ 32 + 8 * (t.val % 4)) % 2 ^ 32 % 8 = 0
    omega
  have w8 := BV.wide_mod8 (rr * V.r92 P + V.r9 (tv t))
  have al : (wide true (rr * V.r92 P + V.r9 (tv t)) * wide true (2 : BitVec 32) + V.q13 P +
      BitVec.ofNat 64 (64 * s)).toNat % 16 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, w2, BitVec.toNat_ofNat]
    show (((wide true (rr * V.r92 P + V.r9 (tv t))).toNat * 2 % 2 ^ 64 + Aa P) % 2 ^ 64 +
      64 * s % 2 ^ 64) % 2 ^ 64 % 16 = 0
    omega
  refine ⟨?_, al, ?_⟩
  · unfold szA; split <;> decide
  · unfold szA; split
    · next c =>
      right; left
      have xs : x * Sa P ≤ (Mn P - 1) * Sa P := Nat.mul_le_mul_right _ (by omega)
      have e1 : (rr * V.r92 P).toNat = x * Sa P := BV.mul_nat _ _ _ _ hr rfl (by omega)
      have e2 : (rr * V.r92 P + V.r9 (tv t)).toNat = x * Sa P + 8 * (t.val % 4) :=
        BV.add_nat _ _ _ _ e1 e9 (by omega)
      have e3 := BV.wide_nat _ _ e2 (by omega)
      have e4 := BV.mul64_nat _ _ _ _ e3 w2 (by omega)
      have e5 := BV.add64_nat _ (V.q13 P) _ (Aa P) e4 rfl (by omega)
      have e6 : (BitVec.ofNat 64 (64 * s)).toNat = 64 * s := by rw [BitVec.toNat_ofNat]; omega
      have e7 := BV.add64_nat _ _ _ _ e5 e6 (by omega)
      rw [e7]
      refine ⟨by omega, ?_⟩
      show _ + 16 ≤ _
      omega
    · left; rfl

theorem q40_al (P : Params) : (V.q40 P).toNat % 16 = 0 := by
  have r : (V.r126 P).toNat % 8 = 0 := by
    show (V.r93 P <<< 5).toNat % 8 = 0
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have w := BV.wide_mod8 (V.r126 P)
  show (wide true (V.r126 P) * wide true (2 : BitVec 32)).toNat % 16 = 0
  rw [BitVec.toNat_mul, w2]; omega

theorem B_core (P : Params) (h : PR P) (l : LV P) (t : Fin 64) (i s : Nat) (r : BitVec 32)
    (kr c : Nat) (hkr : t.val / 8 + 16 * i ≤ kr ∧ kr ≤ t.val / 8 + 16 * i + 8) (hc8 : c % 8 = 0)
    (hcN : c < Nn P) (h8 : r.toNat % 8 = 0)
    (hv : kr * Sb P + c < 2 ^ 31 → r.toNat = kr * Sb P + c) :
    SrcOK P (wide true r * wide true (2 : BitVec 32) + V.q14 P + BitVec.ofNat 64 s * V.q40 P)
      (szB P t i s) := by
  have b := h.bnd
  have hb16 := h.b16; have hk := h.k16; have hbb := h.bb; have hlb := l.b; have hn := h.n16
  have w8 := BV.wide_mod8 r
  have m16 : ((BitVec.ofNat 64 s).toNat * (V.q40 P).toNat) % 16 = 0 :=
    BV.mul_mod_right 16 _ _ (q40_al P)
  have al : (wide true r * wide true (2 : BitVec 32) + V.q14 P +
      BitVec.ofNat 64 s * V.q40 P).toNat % 16 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, w2]
    show (((wide true r).toNat * 2 % 2 ^ 64 + Ba P) % 2 ^ 64 +
      (BitVec.ofNat 64 s).toNat * (V.q40 P).toNat % 2 ^ 64) % 2 ^ 64 % 16 = 0
    omega
  refine ⟨?_, al, ?_⟩
  · unfold szB; split <;> decide
  · unfold szB; split
    · next c1 =>
      right; right
      have t8 : t.val / 8 < 8 := by have := t.isLt; omega
      have kb : kr + 32 * s ≤ Kn P - 1 := by omega
      have x1 : (kr + 32 * s) * Sb P ≤ (Kn P - 1) * Sb P := Nat.mul_le_mul_right _ kb
      have x2 : (kr + 32 * s) * Sb P = kr * Sb P + 32 * (s * Sb P) := by
        rw [Nat.add_mul, Nat.mul_assoc]
      have e1 := hv (by omega)
      have e2 := BV.wide_nat r _ e1 (by omega)
      have e3 := BV.mul64_nat _ _ _ _ e2 w2 (by omega)
      have e4 := BV.add64_nat _ (V.q14 P) _ (Ba P) e3 rfl (by omega)
      have e5 : (BitVec.ofNat 64 s * V.q40 P).toNat = 64 * (s * Sb P) := by
        by_cases s0 : s = 0
        · subst s0; simp
        · have sb1 : Sb P ≤ s * Sb P := Nat.le_mul_of_pos_left _ (by omega)
          have r126 : (V.r126 P).toNat = Sb P * 2 ^ 5 := BV.shl_nat (V.r93 P) 5 _ rfl (by omega)
          have w := BV.wide_nat _ _ r126 (by omega)
          have q40 : (V.q40 P).toNat = Sb P * 2 ^ 5 * 2 := BV.mul64_nat _ _ _ _ w w2 (by omega)
          have sb2 : s ≤ s * Sb P := Nat.le_mul_of_pos_right _ h.sb0
          have es : (BitVec.ofNat 64 s).toNat = s := by rw [BitVec.toNat_ofNat]; omega
          have x3 : s * (Sb P * 2 ^ 5 * 2) = 64 * (s * Sb P) := by
            rw [Nat.mul_assoc (Sb P), ← Nat.mul_assoc s, Nat.mul_comm]
          rw [BV.mul64_nat _ _ _ _ es q40 (by rw [x3]; omega), x3]
      have e6 := BV.add64_nat _ _ _ _ e4 e5 (by omega)
      rw [e6]
      refine ⟨by omega, ?_⟩
      show _ + 16 ≤ _
      omega
    · left; rfl

end M
--- AGENT
