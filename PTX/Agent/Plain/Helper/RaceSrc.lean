--- AGENT
import Agent.Plain.Helper.RaceGlob

/-! Facts about the values of the registers of plainGemm. Part 4: one fact for each `cp.async`
site (source address and size operand). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace M
open RaceLib

theorem A_lo (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64)
    (s : Nat) : SrcOK P (V.q16 (tv t) (BitVec.ofNat 32 p) P + BitVec.ofNat 64 (64 * s)) (szA P t s) :=
  A_core P h l t s _ _ (thrV P h p hp t).r108 (Nat.mod_lt _ h.m0)

theorem A_hi (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64)
    (s : Nat) : SrcOK P (V.q17 (tv t) (BitVec.ofNat 32 p) P + BitVec.ofNat 64 (64 * s)) (szA P t s) :=
  A_core P h l t s _ _ (thrV P h p hp t).r109 (Nat.mod_lt _ h.m0)

theorem B_rows (P : Params) (h : PR P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    (ccol P p t % Nn P) % 8 = 0 ∧ ccol P p t % Nn P < Nn P ∧
    ∀ (r : BitVec 32) (d : Nat) (off : BitVec 32),
      r = V.r118 (tv t) (BitVec.ofNat 32 p) P + off → off.toNat % 8 = 0 →
      (d * Sb P < 2 ^ 31 → off.toNat = d * Sb P) →
      r.toNat % 8 = 0 ∧ ((t.val / 8 + d) * Sb P + ccol P p t % Nn P < 2 ^ 31 →
        r.toNat = (t.val / 8 + d) * Sb P + ccol P p t % Nn P) := by
  have tvv := thrV P h p hp t
  have T := tidV t
  have hn := h.n16; have hsb := h.sb16
  have c8 : (ccol P p t % Nn P) % 8 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero (by omega))]; exact tvv.cb.2
  have cN : ccol P p t % Nn P < Nn P := Nat.mod_lt _ h.n0
  have m8 : (Sb P * (V.r3 (tv t)).toNat) % 8 = 0 := BV.mul_mod_left 8 _ _ (by omega)
  have h8 : (V.r118 (tv t) (BitVec.ofNat 32 p) P).toNat % 8 = 0 := by
    show (V.r93 P * V.r3 (tv t) + V.r113 (tv t) (BitVec.ofNat 32 p) P).toNat % 8 = 0
    rw [BitVec.toNat_add, BitVec.toNat_mul, tvv.r113]
    show (Sb P * (V.r3 (tv t)).toNat % 2 ^ 32 + ccol P p t % Nn P) % 2 ^ 32 % 8 = 0
    omega
  have hv : t.val / 8 * Sb P + ccol P p t % Nn P < 2 ^ 31 →
      (V.r118 (tv t) (BitVec.ofNat 32 p) P).toNat = t.val / 8 * Sb P + ccol P p t % Nn P := by
    intro hb
    have e1 : (V.r93 P * V.r3 (tv t)).toNat = Sb P * (t.val / 8) :=
      BV.mul_nat _ _ _ _ rfl T.2.1 (by rw [Nat.mul_comm]; omega)
    have e2 := BV.add_nat _ _ _ _ e1 tvv.r113 (by rw [Nat.mul_comm]; omega)
    show (V.r93 P * V.r3 (tv t) + V.r113 (tv t) (BitVec.ofNat 32 p) P).toNat = _
    rw [e2, Nat.mul_comm]
  refine ⟨c8, cN, ?_⟩
  intro r d off hr ho8 ho
  subst hr
  refine ⟨by rw [BitVec.toNat_add]; omega, ?_⟩
  intro hb
  have x : (t.val / 8 + d) * Sb P = t.val / 8 * Sb P + d * Sb P := Nat.add_mul _ _ _
  rw [BV.add_nat _ _ _ _ (hv (by omega)) (ho (by omega)) (by omega)]; omega

theorem B0 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64)
    (s : Nat) : SrcOK P (V.q18 (tv t) (BitVec.ofNat 32 p) P + BitVec.ofNat 64 s * V.q40 P)
      (szB P t 0 s) := by
  obtain ⟨c8, cN, hr⟩ := B_rows P h p hp t
  obtain ⟨h8, hv⟩ := hr (V.r118 (tv t) (BitVec.ofNat 32 p) P) 0 0 (BitVec.add_zero _).symm rfl
    (fun _ => by simp)
  exact B_core P h l t 0 s _ (t.val / 8 + 0) _ ⟨by omega, by omega⟩ c8 cN h8 hv

theorem B1 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64)
    (s : Nat) : SrcOK P (V.q19 (tv t) (BitVec.ofNat 32 p) P + BitVec.ofNat 64 s * V.q40 P)
      (szB P t 0 s) := by
  obtain ⟨c8, cN, hr⟩ := B_rows P h p hp t
  obtain ⟨h8, hv⟩ := hr (V.r119 (tv t) (BitVec.ofNat 32 p) P) 8 (V.r116 P) rfl
    (by show (V.r93 P <<< 3).toNat % 8 = 0
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun hb => by
      show (V.r93 P <<< 3).toNat = _
      rw [BV.shl_nat (V.r93 P) 3 (Sb P) rfl (by omega)]; omega)
  exact B_core P h l t 0 s _ (t.val / 8 + 8) _ ⟨by omega, by omega⟩ c8 cN h8 hv

theorem B2 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64)
    (s : Nat) : SrcOK P (V.q20 (tv t) (BitVec.ofNat 32 p) P + BitVec.ofNat 64 s * V.q40 P)
      (szB P t 1 s) := by
  obtain ⟨c8, cN, hr⟩ := B_rows P h p hp t
  obtain ⟨h8, hv⟩ := hr (V.r120 (tv t) (BitVec.ofNat 32 p) P) 16 (V.r117 P) rfl
    (by show (V.r93 P <<< 4).toNat % 8 = 0
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun hb => by
      show (V.r93 P <<< 4).toNat = _
      rw [BV.shl_nat (V.r93 P) 4 (Sb P) rfl (by omega)]; omega)
  exact B_core P h l t 1 s _ (t.val / 8 + 16) _ ⟨by omega, by omega⟩ c8 cN h8 hv

theorem B3 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64)
    (s : Nat) : SrcOK P (V.q21 (tv t) (BitVec.ofNat 32 p) P + BitVec.ofNat 64 s * V.q40 P)
      (szB P t 1 s) := by
  obtain ⟨c8, cN, hr⟩ := B_rows P h p hp t
  obtain ⟨h8, hv⟩ := hr (V.r121 (tv t) (BitVec.ofNat 32 p) P) 24 (V.r93 P * 24#32)
    (BitVec.add_comm _ _)
    (by rw [BitVec.toNat_mul]
        have := BV.mul_mod_right 8 (V.r93 P).toNat (24#32).toNat (by decide)
        omega)
    (fun hb => by rw [BV.mul_nat (V.r93 P) 24#32 (Sb P) 24 rfl rfl (by omega)]; omega)
  exact B_core P h l t 1 s _ (t.val / 8 + 24) _ ⟨by omega, by omega⟩ c8 cN h8 hv

/-! ### the size operands of `cp.async` -/

theorem sz2 (c1 c2 : Bool) (d1 d2 d : Prop) [Decidable d1] [Decidable d2] [Decidable d]
    (h1 : c1 = decide d1) (h2 : c2 = decide d2) (hd : d ↔ d1 ∧ d2) :
    (if c1 = true then (if c2 = true then (16 : BitVec 32) else 0) else 0) = if d then 16 else 0 := by
  subst h1 h2
  by_cases a : d1 <;> by_cases b : d2 <;> simp [a, b, hd]

theorem r122v (P : Params) (h : PR P) : (V.r122 P).toNat = Kn P + 31 :=
  BV.add_nat _ _ _ _ rfl rfl (by have := h.bnd.k; omega)

theorem negv (P : Params) (c : BitVec 32) (d : Nat) (hc : c.toNat = 2 ^ 32 - d) :
    (V.r42 P + c).toNat = (Kn P + (2 ^ 32 - d)) % 2 ^ 32 := by rw [BitVec.toNat_add, hc]; rfl

theorem sz_r46 (P : Params) (h : PR P) (t : Fin 64) : V.r46 (tv t) P = szA P t 0 := by
  have b := h.bnd.k
  have tl := t.isLt
  exact sz2 _ _ _ _ _
    (BV.slt_nat (V.r9 (tv t)) (V.r42 P) (8 * (t.val % 4)) (Kn P) (tidV t).2.2.1 rfl (by omega) (by omega))
    (BV.slt_nat 31#32 (V.r122 P) 31 (Kn P + 31) rfl (r122v P h) (by omega) (by omega))
    ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩

theorem sz_r49 (P : Params) (h : PR P) (t : Fin 64) : V.r49 (tv t) P = szB P t 0 0 := by
  have b := h.bnd.k
  have tl := t.isLt
  exact sz2 _ _ _ _ _
    (BV.slt_nat (V.r3 (tv t)) (V.r42 P) (t.val / 8) (Kn P) (tidV t).2.1 rfl (by omega) (by omega))
    (BV.slt_nat 31#32 (V.r122 P) 31 (Kn P + 31) rfl (r122v P h) (by omega) (by omega))
    ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩

theorem sz_r52 (P : Params) (h : PR P) (t : Fin 64) : V.r52 (tv t) P = szB P t 1 0 := by
  have b := h.bnd.k
  have tl := t.isLt
  exact sz2 _ _ _ _ _
    (BV.slt_nat (V.r5 (tv t)) (V.r42 P) (t.val / 8 + 16) (Kn P) (tidV t).2.2.2.2.2.1 rfl (by omega) (by omega))
    (BV.slt_nat 31#32 (V.r122 P) 31 (Kn P + 31) rfl (r122v P h) (by omega) (by omega))
    ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩

theorem sz_r55 (P : Params) (h : PR P) (t : Fin 64) : V.r55 (tv t) P = szA P t 1 := by
  have b := h.bnd.k
  have tl := t.isLt
  exact sz2 _ _ _ _ _
    (BV.slt_nat 63#32 (V.r122 P) 63 (Kn P + 31) rfl (r122v P h) (by omega) (by omega))
    (BV.slt_int (V.r9 (tv t)) (V.r135 P) (8 * (t.val % 4)) (Kn P) 32 (tidV t).2.2.1 (by omega)
      (negv P _ 32 rfl) (by omega) (by omega))
    ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩

theorem sz_r58 (P : Params) (h : PR P) (t : Fin 64) : V.r58 (tv t) P = szB P t 0 1 := by
  have b := h.bnd.k
  have tl := t.isLt
  exact sz2 _ _ _ _ _
    (BV.slt_nat 63#32 (V.r122 P) 63 (Kn P + 31) rfl (r122v P h) (by omega) (by omega))
    (BV.slt_int (V.r3 (tv t)) (V.r135 P) (t.val / 8) (Kn P) 32 (tidV t).2.1 (by omega)
      (negv P _ 32 rfl) (by omega) (by omega))
    ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩

theorem sz_r61 (P : Params) (h : PR P) (t : Fin 64) : V.r61 (tv t) P = szB P t 1 1 := by
  have b := h.bnd.k
  have tl := t.isLt
  exact sz2 _ _ _ _ _
    (BV.slt_nat 63#32 (V.r122 P) 63 (Kn P + 31) rfl (r122v P h) (by omega) (by omega))
    (BV.slt_int (V.r5 (tv t)) (V.r135 P) (t.val / 8 + 16) (Kn P) 32 (tidV t).2.2.2.2.2.1 (by omega)
      (negv P _ 32 rfl) (by omega) (by omega))
    ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩

theorem sz_r64 (P : Params) (h : PR P) (t : Fin 64) : V.r64 (tv t) P = szA P t 2 := by
  have b := h.bnd.k
  have tl := t.isLt
  exact sz2 _ _ _ _ _
    (BV.slt_nat 95#32 (V.r122 P) 95 (Kn P + 31) rfl (r122v P h) (by omega) (by omega))
    (BV.slt_int (V.r9 (tv t)) (V.r139 P) (8 * (t.val % 4)) (Kn P) 64 (tidV t).2.2.1 (by omega)
      (negv P _ 64 rfl) (by omega) (by omega))
    ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩

theorem sz_r67 (P : Params) (h : PR P) (t : Fin 64) : V.r67 (tv t) P = szB P t 0 2 := by
  have b := h.bnd.k
  have tl := t.isLt
  exact sz2 _ _ _ _ _
    (BV.slt_nat 95#32 (V.r122 P) 95 (Kn P + 31) rfl (r122v P h) (by omega) (by omega))
    (BV.slt_int (V.r3 (tv t)) (V.r139 P) (t.val / 8) (Kn P) 64 (tidV t).2.1 (by omega)
      (negv P _ 64 rfl) (by omega) (by omega))
    ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩

theorem sz_r70 (P : Params) (h : PR P) (t : Fin 64) : V.r70 (tv t) P = szB P t 1 2 := by
  have b := h.bnd.k
  have tl := t.isLt
  exact sz2 _ _ _ _ _
    (BV.slt_nat 95#32 (V.r122 P) 95 (Kn P + 31) rfl (r122v P h) (by omega) (by omega))
    (BV.slt_int (V.r5 (tv t)) (V.r139 P) (t.val / 8 + 16) (Kn P) 64 (tidV t).2.2.2.2.2.1 (by omega)
      (negv P _ 64 rfl) (by omega) (by omega))
    ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩

theorem sz_r73 (P : Params) (h : PR P) (t : Fin 64) : V.r73 (tv t) P = szA P t 3 := by
  have b := h.bnd.k
  have tl := t.isLt
  exact sz2 _ _ _ _ _
    (BV.slt_nat 127#32 (V.r122 P) 127 (Kn P + 31) rfl (r122v P h) (by omega) (by omega))
    (BV.slt_int (V.r9 (tv t)) (V.r143 P) (8 * (t.val % 4)) (Kn P) 96 (tidV t).2.2.1 (by omega)
      (negv P _ 96 rfl) (by omega) (by omega))
    ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩

theorem sz_r76 (P : Params) (h : PR P) (t : Fin 64) : V.r76 (tv t) P = szB P t 0 3 := by
  have b := h.bnd.k
  have tl := t.isLt
  exact sz2 _ _ _ _ _
    (BV.slt_nat 127#32 (V.r122 P) 127 (Kn P + 31) rfl (r122v P h) (by omega) (by omega))
    (BV.slt_int (V.r3 (tv t)) (V.r143 P) (t.val / 8) (Kn P) 96 (tidV t).2.1 (by omega)
      (negv P _ 96 rfl) (by omega) (by omega))
    ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩

theorem sz_r79 (P : Params) (h : PR P) (t : Fin 64) : V.r79 (tv t) P = szB P t 1 3 := by
  have b := h.bnd.k
  have tl := t.isLt
  exact sz2 _ _ _ _ _
    (BV.slt_nat 127#32 (V.r122 P) 127 (Kn P + 31) rfl (r122v P h) (by omega) (by omega))
    (BV.slt_int (V.r5 (tv t)) (V.r143 P) (t.val / 8 + 16) (Kn P) 96 (tidV t).2.2.2.2.2.1 (by omega)
      (negv P _ 96 rfl) (by omega) (by omega))
    ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩

theorem c335v (j : Nat) (hj : j < 2 ^ 31) : (c335 j).toNat = j := by
  unfold c335; rw [BitVec.toNat_ofNat]; omega

theorem r38v (P : Params) (h : PR P) : (V.r38 P).toNat = (nit P + (2 ^ 32 - 4)) % 2 ^ 32 := by
  show (V.r10 P + 4294967292#32).toNat = _
  rw [BitVec.toNat_add, v_r10 P h]; rfl

theorem mulneg32 (j : Nat) : j * 4294967264 % 2 ^ 32 = (2 ^ 32 - 32 * j % 2 ^ 32) % 2 ^ 32 := by
  have e : j * 4294967264 + 32 * j = j * 2 ^ 32 := by omega
  have h1 : (j * 4294967264 + 32 * j) % 2 ^ 32 = 0 := by rw [e]; exact Nat.mul_mod_left _ _
  rw [Nat.add_mod] at h1
  have a := Nat.mod_lt (j * 4294967264) (show 0 < 2 ^ 32 by decide)
  have b := Nat.mod_lt (32 * j) (show 0 < 2 ^ 32 by decide)
  generalize j * 4294967264 % 2 ^ 32 = u at h1 a ⊢
  generalize 32 * j % 2 ^ 32 = v at h1 b ⊢
  omega

theorem c298v (P : Params) (j : Nat) (hj : j < 2 ^ 26) :
    (c298 P j).toNat = (Kn P + (2 ^ 32 - (128 + 32 * j))) % 2 ^ 32 := by
  have e1 : (V.r298 P).toNat = (Kn P + 4294967168) % 2 ^ 32 := by
    show (V.r42 P + 4294967168#32).toNat = _
    rw [BitVec.toNat_add]; rfl
  have e2 : j % 2 ^ 32 = j := Nat.mod_eq_of_lt (by omega)
  have e3 : (4294967264#32).toNat = 4294967264 := rfl
  have e4 : 32 * j % 2 ^ 32 = 32 * j := Nat.mod_eq_of_lt (by omega)
  unfold c298
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, e1, e2, e3, mulneg32 j, e4]
  have hk : Kn P < 2 ^ 32 := (P.b32 5).isLt
  omega

theorem nit_b (P : Params) (h : PR P) : nit P + 6 < 2 ^ 26 ∧ 1 ≤ nit P := by
  have := h.bnd.k; have := h.bnd.k1; unfold nit; omega

theorem sz_Lr175 (P : Params) (h : PR P) (t : Fin 64) (j : Nat) (hj : j < nit P) :
    V.Lr175 (tv t) P (c298 P j) (c335 j) = szA P t (j + 4) := by
  have b := h.bnd.k
  have tl := t.isLt
  have nb := nit_b P h
  exact sz2 _ _ _ _ _
    (BV.slt_int (c335 j) (V.r38 P) j (nit P) 4 (c335v j (by omega)) (by omega) (r38v P h)
      (by omega) (by omega))
    (BV.slt_int (V.r9 (tv t)) (c298 P j) (8 * (t.val % 4)) (Kn P) (128 + 32 * j) (tidV t).2.2.1 (by omega)
      (c298v P j (by omega)) (by omega) (by omega))
    ⟨fun _ => ⟨by unfold nit; omega, by omega⟩, fun _ => by omega⟩

theorem sz_Lr178 (P : Params) (h : PR P) (t : Fin 64) (j : Nat) (hj : j < nit P) :
    V.Lr178 (tv t) P (c298 P j) (c335 j) = szB P t 0 (j + 4) := by
  have b := h.bnd.k
  have tl := t.isLt
  have nb := nit_b P h
  exact sz2 _ _ _ _ _
    (BV.slt_int (c335 j) (V.r38 P) j (nit P) 4 (c335v j (by omega)) (by omega) (r38v P h)
      (by omega) (by omega))
    (BV.slt_int (V.r3 (tv t)) (c298 P j) (t.val / 8) (Kn P) (128 + 32 * j) (tidV t).2.1 (by omega)
      (c298v P j (by omega)) (by omega) (by omega))
    ⟨fun _ => ⟨by unfold nit; omega, by omega⟩, fun _ => by omega⟩

theorem sz_Lr181 (P : Params) (h : PR P) (t : Fin 64) (j : Nat) (hj : j < nit P) :
    V.Lr181 (tv t) P (c298 P j) (c335 j) = szB P t 1 (j + 4) := by
  have b := h.bnd.k
  have tl := t.isLt
  have nb := nit_b P h
  exact sz2 _ _ _ _ _
    (BV.slt_int (c335 j) (V.r38 P) j (nit P) 4 (c335v j (by omega)) (by omega) (r38v P h)
      (by omega) (by omega))
    (BV.slt_int (V.r5 (tv t)) (c298 P j) (t.val / 8 + 16) (Kn P) (128 + 32 * j) (tidV t).2.2.2.2.2.1 (by omega)
      (c298v P j (by omega)) (by omega) (by omega))
    ⟨fun _ => ⟨by unfold nit; omega, by omega⟩, fun _ => by omega⟩

/-! ### the source registers are the values of `A_lo` ... `B3` -/

theorem tn_eq {w : Nat} (a b : BitVec w) (h : a.toNat = b.toNat) : a = b := BitVec.eq_of_toNat_eq h

theorem q16_eq (t pid : BitVec 32) (P : Params) :
    V.q16 t pid P = V.q16 t pid P + BitVec.ofNat 64 (64 * 0) := (BitVec.add_zero _).symm
theorem q22_eq (t pid : BitVec 32) (P : Params) :
    V.q22 t pid P = V.q16 t pid P + BitVec.ofNat 64 (64 * 1) := rfl
theorem q28_eq (t pid : BitVec 32) (P : Params) :
    V.q28 t pid P = V.q16 t pid P + BitVec.ofNat 64 (64 * 2) := rfl
theorem q34_eq (t pid : BitVec 32) (P : Params) :
    V.q34 t pid P = V.q16 t pid P + BitVec.ofNat 64 (64 * 3) := rfl
theorem q17_eq (t pid : BitVec 32) (P : Params) :
    V.q17 t pid P = V.q17 t pid P + BitVec.ofNat 64 (64 * 0) := (BitVec.add_zero _).symm
theorem q23_eq (t pid : BitVec 32) (P : Params) :
    V.q23 t pid P = V.q17 t pid P + BitVec.ofNat 64 (64 * 1) := rfl
theorem q29_eq (t pid : BitVec 32) (P : Params) :
    V.q29 t pid P = V.q17 t pid P + BitVec.ofNat 64 (64 * 2) := rfl
theorem q35_eq (t pid : BitVec 32) (P : Params) :
    V.q35 t pid P = V.q17 t pid P + BitVec.ofNat 64 (64 * 3) := rfl
theorem c59_eq (t pid : BitVec 32) (P : Params) (j : Nat) :
    c59 t pid P j = V.q16 t pid P + BitVec.ofNat 64 (64 * (j + 4)) := by
  unfold c59 V.q59 V.q45 V.q44 V.q1 V.q16
  apply tn_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, w2, BitVec.reduceToNat, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
  omega
theorem c60_eq (t pid : BitVec 32) (P : Params) (j : Nat) :
    c60 t pid P j = V.q17 t pid P + BitVec.ofNat 64 (64 * (j + 4)) := by
  unfold c60 V.q60 V.q43 V.q42 V.q2 V.q17
  apply tn_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, w2, BitVec.reduceToNat, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
  omega
theorem q18_eq (t pid : BitVec 32) (P : Params) :
    V.q18 t pid P = V.q18 t pid P + BitVec.ofNat 64 0 * V.q40 P := by simp
theorem q24_eq (t pid : BitVec 32) (P : Params) :
    V.q24 t pid P = V.q18 t pid P + BitVec.ofNat 64 1 * V.q40 P := by
  unfold V.q24
  apply tn_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega
theorem q30_eq (t pid : BitVec 32) (P : Params) :
    V.q30 t pid P = V.q18 t pid P + BitVec.ofNat 64 2 * V.q40 P := by
  unfold V.q30 V.q24
  apply tn_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega
theorem q36_eq (t pid : BitVec 32) (P : Params) :
    V.q36 t pid P = V.q18 t pid P + BitVec.ofNat 64 3 * V.q40 P := by
  unfold V.q36 V.q30 V.q24
  apply tn_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega
theorem q19_eq (t pid : BitVec 32) (P : Params) :
    V.q19 t pid P = V.q19 t pid P + BitVec.ofNat 64 0 * V.q40 P := by simp
theorem q25_eq (t pid : BitVec 32) (P : Params) :
    V.q25 t pid P = V.q19 t pid P + BitVec.ofNat 64 1 * V.q40 P := by
  unfold V.q25
  apply tn_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega
theorem q31_eq (t pid : BitVec 32) (P : Params) :
    V.q31 t pid P = V.q19 t pid P + BitVec.ofNat 64 2 * V.q40 P := by
  unfold V.q31 V.q25
  apply tn_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega
theorem q37_eq (t pid : BitVec 32) (P : Params) :
    V.q37 t pid P = V.q19 t pid P + BitVec.ofNat 64 3 * V.q40 P := by
  unfold V.q37 V.q31 V.q25
  apply tn_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega
theorem q20_eq (t pid : BitVec 32) (P : Params) :
    V.q20 t pid P = V.q20 t pid P + BitVec.ofNat 64 0 * V.q40 P := by simp
theorem q26_eq (t pid : BitVec 32) (P : Params) :
    V.q26 t pid P = V.q20 t pid P + BitVec.ofNat 64 1 * V.q40 P := by
  unfold V.q26
  apply tn_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega
theorem q32_eq (t pid : BitVec 32) (P : Params) :
    V.q32 t pid P = V.q20 t pid P + BitVec.ofNat 64 2 * V.q40 P := by
  unfold V.q32 V.q26
  apply tn_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega
theorem q38_eq (t pid : BitVec 32) (P : Params) :
    V.q38 t pid P = V.q20 t pid P + BitVec.ofNat 64 3 * V.q40 P := by
  unfold V.q38 V.q32 V.q26
  apply tn_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega
theorem q21_eq (t pid : BitVec 32) (P : Params) :
    V.q21 t pid P = V.q21 t pid P + BitVec.ofNat 64 0 * V.q40 P := by simp
theorem q27_eq (t pid : BitVec 32) (P : Params) :
    V.q27 t pid P = V.q21 t pid P + BitVec.ofNat 64 1 * V.q40 P := by
  unfold V.q27
  apply tn_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega
theorem q33_eq (t pid : BitVec 32) (P : Params) :
    V.q33 t pid P = V.q21 t pid P + BitVec.ofNat 64 2 * V.q40 P := by
  unfold V.q33 V.q27
  apply tn_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega
theorem q39_eq (t pid : BitVec 32) (P : Params) :
    V.q39 t pid P = V.q21 t pid P + BitVec.ofNat 64 3 * V.q40 P := by
  unfold V.q39 V.q33 V.q27
  apply tn_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega
theorem q41_eq (P : Params) : V.q41 P = BitVec.ofNat 64 4 * V.q40 P := by
  unfold V.q41 V.q40 V.q7
  apply tn_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, w2, BitVec.reduceToNat, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
  omega

theorem q9_eq (P : Params) : V.q9 P = V.q40 P := by
  unfold V.q9 V.q40 V.q7
  apply tn_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, w2, BitVec.reduceToNat, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]

theorem Lq46_eq (t pid : BitVec 32) (P : Params) (j : Nat) :
    V.Lq46 t pid P (c61 P j) = V.q18 t pid P + BitVec.ofNat 64 (j + 4) * V.q40 P := by
  unfold V.Lq46 c61 V.q61
  rw [q41_eq, q9_eq, BitVec.ofNat_add, BitVec.add_mul]
  generalize BitVec.ofNat 64 j * V.q40 P = X
  unfold V.q12 V.q3 V.q18
  apply tn_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, w2, BitVec.reduceToNat, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
  omega
theorem Lq47_eq (t pid : BitVec 32) (P : Params) (j : Nat) :
    V.Lq47 t pid P (c61 P j) = V.q19 t pid P + BitVec.ofNat 64 (j + 4) * V.q40 P := by
  unfold V.Lq47 c61 V.q61
  rw [q41_eq, q9_eq, BitVec.ofNat_add, BitVec.add_mul]
  generalize BitVec.ofNat 64 j * V.q40 P = X
  unfold V.q11 V.q4 V.q19
  apply tn_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, w2, BitVec.reduceToNat, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
  omega
theorem Lq48_eq (t pid : BitVec 32) (P : Params) (j : Nat) :
    V.Lq48 t pid P (c61 P j) = V.q20 t pid P + BitVec.ofNat 64 (j + 4) * V.q40 P := by
  unfold V.Lq48 c61 V.q61
  rw [q41_eq, q9_eq, BitVec.ofNat_add, BitVec.add_mul]
  generalize BitVec.ofNat 64 j * V.q40 P = X
  unfold V.q10 V.q5 V.q20
  apply tn_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, w2, BitVec.reduceToNat, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
  omega
theorem Lq49_eq (t pid : BitVec 32) (P : Params) (j : Nat) :
    V.Lq49 t pid P (c61 P j) = V.q21 t pid P + BitVec.ofNat 64 (j + 4) * V.q40 P := by
  unfold V.Lq49 c61 V.q61
  rw [q41_eq, q9_eq, BitVec.ofNat_add, BitVec.add_mul]
  generalize BitVec.ofNat 64 j * V.q40 P = X
  unfold V.q8 V.q6 V.q21
  apply tn_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, w2, BitVec.reduceToNat, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
  omega

/-! ### one fact for each `cp.async` site: source and size are good -/

theorem cp_q16 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q16 (tv t) (BitVec.ofNat 32 p) P) (V.r46 (tv t) P) := by
  rw [q16_eq, sz_r46 P h t]; exact A_lo P h l p hp t 0
theorem cp_q22 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q22 (tv t) (BitVec.ofNat 32 p) P) (V.r55 (tv t) P) := by
  rw [q22_eq, sz_r55 P h t]; exact A_lo P h l p hp t 1
theorem cp_q28 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q28 (tv t) (BitVec.ofNat 32 p) P) (V.r64 (tv t) P) := by
  rw [q28_eq, sz_r64 P h t]; exact A_lo P h l p hp t 2
theorem cp_q34 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q34 (tv t) (BitVec.ofNat 32 p) P) (V.r73 (tv t) P) := by
  rw [q34_eq, sz_r73 P h t]; exact A_lo P h l p hp t 3
theorem cp_q17 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q17 (tv t) (BitVec.ofNat 32 p) P) (V.r46 (tv t) P) := by
  rw [q17_eq, sz_r46 P h t]; exact A_hi P h l p hp t 0
theorem cp_q23 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q23 (tv t) (BitVec.ofNat 32 p) P) (V.r55 (tv t) P) := by
  rw [q23_eq, sz_r55 P h t]; exact A_hi P h l p hp t 1
theorem cp_q29 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q29 (tv t) (BitVec.ofNat 32 p) P) (V.r64 (tv t) P) := by
  rw [q29_eq, sz_r64 P h t]; exact A_hi P h l p hp t 2
theorem cp_q35 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q35 (tv t) (BitVec.ofNat 32 p) P) (V.r73 (tv t) P) := by
  rw [q35_eq, sz_r73 P h t]; exact A_hi P h l p hp t 3
theorem cp_q18 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q18 (tv t) (BitVec.ofNat 32 p) P) (V.r49 (tv t) P) := by
  rw [q18_eq, sz_r49 P h t]; exact B0 P h l p hp t 0
theorem cp_q24 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q24 (tv t) (BitVec.ofNat 32 p) P) (V.r58 (tv t) P) := by
  rw [q24_eq, sz_r58 P h t]; exact B0 P h l p hp t 1
theorem cp_q30 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q30 (tv t) (BitVec.ofNat 32 p) P) (V.r67 (tv t) P) := by
  rw [q30_eq, sz_r67 P h t]; exact B0 P h l p hp t 2
theorem cp_q36 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q36 (tv t) (BitVec.ofNat 32 p) P) (V.r76 (tv t) P) := by
  rw [q36_eq, sz_r76 P h t]; exact B0 P h l p hp t 3
theorem cp_q19 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q19 (tv t) (BitVec.ofNat 32 p) P) (V.r49 (tv t) P) := by
  rw [q19_eq, sz_r49 P h t]; exact B1 P h l p hp t 0
theorem cp_q25 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q25 (tv t) (BitVec.ofNat 32 p) P) (V.r58 (tv t) P) := by
  rw [q25_eq, sz_r58 P h t]; exact B1 P h l p hp t 1
theorem cp_q31 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q31 (tv t) (BitVec.ofNat 32 p) P) (V.r67 (tv t) P) := by
  rw [q31_eq, sz_r67 P h t]; exact B1 P h l p hp t 2
theorem cp_q37 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q37 (tv t) (BitVec.ofNat 32 p) P) (V.r76 (tv t) P) := by
  rw [q37_eq, sz_r76 P h t]; exact B1 P h l p hp t 3
theorem cp_q20 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q20 (tv t) (BitVec.ofNat 32 p) P) (V.r52 (tv t) P) := by
  rw [q20_eq, sz_r52 P h t]; exact B2 P h l p hp t 0
theorem cp_q26 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q26 (tv t) (BitVec.ofNat 32 p) P) (V.r61 (tv t) P) := by
  rw [q26_eq, sz_r61 P h t]; exact B2 P h l p hp t 1
theorem cp_q32 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q32 (tv t) (BitVec.ofNat 32 p) P) (V.r70 (tv t) P) := by
  rw [q32_eq, sz_r70 P h t]; exact B2 P h l p hp t 2
theorem cp_q38 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q38 (tv t) (BitVec.ofNat 32 p) P) (V.r79 (tv t) P) := by
  rw [q38_eq, sz_r79 P h t]; exact B2 P h l p hp t 3
theorem cp_q21 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q21 (tv t) (BitVec.ofNat 32 p) P) (V.r52 (tv t) P) := by
  rw [q21_eq, sz_r52 P h t]; exact B3 P h l p hp t 0
theorem cp_q27 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q27 (tv t) (BitVec.ofNat 32 p) P) (V.r61 (tv t) P) := by
  rw [q27_eq, sz_r61 P h t]; exact B3 P h l p hp t 1
theorem cp_q33 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q33 (tv t) (BitVec.ofNat 32 p) P) (V.r70 (tv t) P) := by
  rw [q33_eq, sz_r70 P h t]; exact B3 P h l p hp t 2
theorem cp_q39 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) :
    SrcOK P (V.q39 (tv t) (BitVec.ofNat 32 p) P) (V.r79 (tv t) P) := by
  rw [q39_eq, sz_r79 P h t]; exact B3 P h l p hp t 3
theorem cp_c59 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) (j : Nat) (hj : j < nit P) :
    SrcOK P (c59 (tv t) (BitVec.ofNat 32 p) P j) (V.Lr175 (tv t) P (c298 P j) (c335 j)) := by
  rw [c59_eq, sz_Lr175 P h t j hj]; exact A_lo P h l p hp t (j + 4)
theorem cp_c60 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) (j : Nat) (hj : j < nit P) :
    SrcOK P (c60 (tv t) (BitVec.ofNat 32 p) P j) (V.Lr175 (tv t) P (c298 P j) (c335 j)) := by
  rw [c60_eq, sz_Lr175 P h t j hj]; exact A_hi P h l p hp t (j + 4)
theorem cp_Lq46 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) (j : Nat) (hj : j < nit P) :
    SrcOK P (V.Lq46 (tv t) (BitVec.ofNat 32 p) P (c61 P j)) (V.Lr178 (tv t) P (c298 P j) (c335 j)) := by
  rw [Lq46_eq, sz_Lr178 P h t j hj]; exact B0 P h l p hp t (j + 4)
theorem cp_Lq47 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) (j : Nat) (hj : j < nit P) :
    SrcOK P (V.Lq47 (tv t) (BitVec.ofNat 32 p) P (c61 P j)) (V.Lr178 (tv t) P (c298 P j) (c335 j)) := by
  rw [Lq47_eq, sz_Lr178 P h t j hj]; exact B1 P h l p hp t (j + 4)
theorem cp_Lq48 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) (j : Nat) (hj : j < nit P) :
    SrcOK P (V.Lq48 (tv t) (BitVec.ofNat 32 p) P (c61 P j)) (V.Lr181 (tv t) P (c298 P j) (c335 j)) := by
  rw [Lq48_eq, sz_Lr181 P h t j hj]; exact B2 P h l p hp t (j + 4)
theorem cp_Lq49 (P : Params) (h : PR P) (l : LV P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 64) (j : Nat) (hj : j < nit P) :
    SrcOK P (V.Lq49 (tv t) (BitVec.ofNat 32 p) P (c61 P j)) (V.Lr181 (tv t) P (c298 P j) (c335 j)) := by
  rw [Lq49_eq, sz_Lr181 P h t j hj]; exact B3 P h l p hp t (j + 4)

end M
--- AGENT
