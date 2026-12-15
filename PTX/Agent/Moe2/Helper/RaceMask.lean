import Agent.Moe2.Helper.RaceBranch
namespace M
open RaceLib
set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedVariables false
variable {e : Nat}

theorem k8_small : ∀ t : Fin 128, (V.r8 (tv t)).toNat < 2^31 := by decide +kernel

theorem mask0 (P : Inputs) (h : PR e P) (t : Fin 128) (hz : V.p6 (tv t) P = true) :
    (V.r8 (tv t)).toNat + 0 < Kn P := by
  unfold V.p6 at hz
  have := h.k
  rw [BV.slt_nat _ (V.r36 P) _ (Kn P) rfl rfl (k8_small t) (by omega)] at hz
  exact of_decide_eq_true hz

theorem mask1 (P : Inputs) (h : PR e P) (t : Fin 128) (hz : V.p8 (tv t) P = true) :
    (V.r8 (tv t)).toNat + 32 < Kn P := by
  have := h.k
  have hr : (V.r112 P).toNat = (Kn P + (2^32 - 32)) % 2^32 := BitVec.toNat_add _ _
  unfold V.p8 at hz
  rw [BV.slt_int _ _ _ _ _ rfl (k8_small t) hr (by omega) (by decide)] at hz
  exact of_decide_eq_true hz

theorem mask_loop (P : Inputs) (h : PR e P) (t : Fin 128) (j : Nat) (hj : j < nit P)
    (h9 : V.Lp9 P (c333 j) = true) (hz : V.Lp12 (tv t) (c296 P j) = true) :
    (V.r8 (tv t)).toNat + (64 + 32*j) < Kn P := by
  have nk := h.k
  have nb := nit_b _ h
  have hr : (V.r32 P).toNat = (nit P + (2^32 - 2)) % 2^32 := by
    unfold V.r32; rw [BitVec.toNat_add,v_r9 P h]; rfl
  unfold V.Lp9 at h9
  rw [BV.slt_int _ _ _ _ _ (c333v j (by omega)) (by omega) hr (by omega) (by decide),decide_eq_true_eq] at h9
  unfold nit at h9
  have hd : 64 + 32*j < 2^31 := by omega
  have hrem : (c296 P j).toNat = (Kn P + (2^32 - (64 + 32*j))) % 2^32 := by
    unfold c296 V.r296
    rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat]
    change ((Kn P + 4294967232) % 2^32 + (j % 2^32 * 4294967264) % 2^32) % 2^32 = _
    omega
  unfold V.Lp12 at hz
  rw [BV.slt_int _ _ _ _ _ rfl (k8_small t) hrem (by omega) hd] at hz
  exact of_decide_eq_true hz

theorem mask_q24 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    (V.r61 (tv t) (BitVec.ofNat 32 p) P).toNat = 0 ∨ (V.r61 (tv t) (BitVec.ofNat 32 p) P).toNat = 16 ∧ (V.r8 (tv t)).toNat + 0 < Kn P ∧ (V.r49 (tv t) (BitVec.ofNat 32 p) P).toNat < Mn P := by
  have ht : (V.r49 (tv t) (BitVec.ofNat 32 p) P).toNat < 2^31 := by
    rw [val_r49 P h l p hp t ha]
    apply h.t
    have := used_bound P p ha
    omega
  have hm (htok : V.p2 (tv t) (BitVec.ofNat 32 p) P = true) :
      (V.r49 (tv t) (BitVec.ofNat 32 p) P).toNat < Mn P := by
    unfold V.p2 at htok
    rw [BV.slt_nat _ (V.r38 P) _ (Mn P) rfl rfl ht h.v] at htok
    exact of_decide_eq_true htok
  unfold V.r61 V.r108 V.r107
  split
  case isFalse => exact .inl rfl
  rename_i hflag
  split
  case isFalse => exact .inl rfl
  rename_i hsize
  split
  case isFalse => exact .inl rfl
  rename_i htok
  exact .inr ⟨rfl, mask0 P h t hsize, hm htok⟩

theorem mask_q25 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    (V.r63 (tv t) (BitVec.ofNat 32 p) P).toNat = 0 ∨ (V.r63 (tv t) (BitVec.ofNat 32 p) P).toNat = 16 ∧ (V.r8 (tv t)).toNat + 0 < Kn P ∧ (V.r50 (tv t) (BitVec.ofNat 32 p) P).toNat < Mn P := by
  have ht : (V.r50 (tv t) (BitVec.ofNat 32 p) P).toNat < 2^31 := by
    rw [val_r50 P h l p hp t ha]
    apply h.t
    have := used_bound P p ha
    omega
  have hm (htok : V.p3 (tv t) (BitVec.ofNat 32 p) P = true) :
      (V.r50 (tv t) (BitVec.ofNat 32 p) P).toNat < Mn P := by
    unfold V.p3 at htok
    rw [BV.slt_nat _ (V.r38 P) _ (Mn P) rfl rfl ht h.v] at htok
    exact of_decide_eq_true htok
  unfold V.r63 V.r110 V.r109
  split
  case isFalse => exact .inl rfl
  rename_i hflag
  split
  case isFalse => exact .inl rfl
  rename_i hsize
  split
  case isFalse => exact .inl rfl
  rename_i htok
  exact .inr ⟨rfl, mask0 P h t hsize, hm htok⟩

theorem mask_q26 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    (V.r66 (tv t) P).toNat = 0 ∨ (V.r66 (tv t) P).toNat = 16 ∧ (V.r8 (tv t)).toNat + 0 < Kn P := by
  unfold V.r66 V.r111
  split
  case isFalse => exact .inl rfl
  rename_i hsize
  split
  case isFalse => exact .inl rfl
  rename_i hflag
  exact .inr ⟨rfl, mask0 P h t hsize⟩

theorem mask_q27 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    (V.r66 (tv t) P).toNat = 0 ∨ (V.r66 (tv t) P).toNat = 16 ∧ (V.r8 (tv t)).toNat + 0 < Kn P := by
  unfold V.r66 V.r111
  split
  case isFalse => exact .inl rfl
  rename_i hsize
  split
  case isFalse => exact .inl rfl
  rename_i hflag
  exact .inr ⟨rfl, mask0 P h t hsize⟩

theorem mask_q28 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    (V.r68 (tv t) (BitVec.ofNat 32 p) P).toNat = 0 ∨ (V.r68 (tv t) (BitVec.ofNat 32 p) P).toNat = 16 ∧ (V.r8 (tv t)).toNat + 32 < Kn P ∧ (V.r49 (tv t) (BitVec.ofNat 32 p) P).toNat < Mn P := by
  have ht : (V.r49 (tv t) (BitVec.ofNat 32 p) P).toNat < 2^31 := by
    rw [val_r49 P h l p hp t ha]
    apply h.t
    have := used_bound P p ha
    omega
  have hm (htok : V.p2 (tv t) (BitVec.ofNat 32 p) P = true) :
      (V.r49 (tv t) (BitVec.ofNat 32 p) P).toNat < Mn P := by
    unfold V.p2 at htok
    rw [BV.slt_nat _ (V.r38 P) _ (Mn P) rfl rfl ht h.v] at htok
    exact of_decide_eq_true htok
  unfold V.r68 V.r113 V.r107
  split
  case isFalse => exact .inl rfl
  rename_i hflag
  split
  case isFalse => exact .inl rfl
  rename_i hsize
  split
  case isFalse => exact .inl rfl
  rename_i htok
  exact .inr ⟨rfl, mask1 P h t hsize, hm htok⟩

theorem mask_q29 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    (V.r70 (tv t) (BitVec.ofNat 32 p) P).toNat = 0 ∨ (V.r70 (tv t) (BitVec.ofNat 32 p) P).toNat = 16 ∧ (V.r8 (tv t)).toNat + 32 < Kn P ∧ (V.r50 (tv t) (BitVec.ofNat 32 p) P).toNat < Mn P := by
  have ht : (V.r50 (tv t) (BitVec.ofNat 32 p) P).toNat < 2^31 := by
    rw [val_r50 P h l p hp t ha]
    apply h.t
    have := used_bound P p ha
    omega
  have hm (htok : V.p3 (tv t) (BitVec.ofNat 32 p) P = true) :
      (V.r50 (tv t) (BitVec.ofNat 32 p) P).toNat < Mn P := by
    unfold V.p3 at htok
    rw [BV.slt_nat _ (V.r38 P) _ (Mn P) rfl rfl ht h.v] at htok
    exact of_decide_eq_true htok
  unfold V.r70 V.r114 V.r109
  split
  case isFalse => exact .inl rfl
  rename_i hflag
  split
  case isFalse => exact .inl rfl
  rename_i hsize
  split
  case isFalse => exact .inl rfl
  rename_i htok
  exact .inr ⟨rfl, mask1 P h t hsize, hm htok⟩

theorem mask_q30 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    (V.r73 (tv t) P).toNat = 0 ∨ (V.r73 (tv t) P).toNat = 16 ∧ (V.r8 (tv t)).toNat + 32 < Kn P := by
  unfold V.r73 V.r115
  split
  case isFalse => exact .inl rfl
  rename_i hflag
  split
  case isFalse => exact .inl rfl
  rename_i hsize
  exact .inr ⟨rfl, mask1 P h t hsize⟩

theorem mask_q31 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    (V.r73 (tv t) P).toNat = 0 ∨ (V.r73 (tv t) P).toNat = 16 ∧ (V.r8 (tv t)).toNat + 32 < Kn P := by
  unfold V.r73 V.r115
  split
  case isFalse => exact .inl rfl
  rename_i hflag
  split
  case isFalse => exact .inl rfl
  rename_i hsize
  exact .inr ⟨rfl, mask1 P h t hsize⟩

theorem mask_c62 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) (j : Nat) (hj : j < nit P) :
    (V.Lr146 (tv t) (BitVec.ofNat 32 p) P (c296 P j) (c333 j)).toNat = 0 ∨ (V.Lr146 (tv t) (BitVec.ofNat 32 p) P (c296 P j) (c333 j)).toNat = 16 ∧ (V.r8 (tv t)).toNat + (64 + 32*j) < Kn P ∧ (V.r49 (tv t) (BitVec.ofNat 32 p) P).toNat < Mn P := by
  have ht : (V.r49 (tv t) (BitVec.ofNat 32 p) P).toNat < 2^31 := by
    rw [val_r49 P h l p hp t ha]
    apply h.t
    have := used_bound P p ha
    omega
  have hm (htok : V.p2 (tv t) (BitVec.ofNat 32 p) P = true) :
      (V.r49 (tv t) (BitVec.ofNat 32 p) P).toNat < Mn P := by
    unfold V.p2 at htok
    rw [BV.slt_nat _ (V.r38 P) _ (Mn P) rfl rfl ht h.v] at htok
    exact of_decide_eq_true htok
  unfold V.Lr146 V.Lr175 V.Lr174
  split
  case isFalse => exact .inl rfl
  rename_i hflag
  split
  case isFalse => exact .inl rfl
  rename_i htok
  split
  case isFalse => exact .inl rfl
  rename_i hsize
  exact .inr ⟨rfl, mask_loop P h t j hj hflag hsize, hm htok⟩

theorem mask_c63 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) (j : Nat) (hj : j < nit P) :
    (V.Lr148 (tv t) (BitVec.ofNat 32 p) P (c296 P j) (c333 j)).toNat = 0 ∨ (V.Lr148 (tv t) (BitVec.ofNat 32 p) P (c296 P j) (c333 j)).toNat = 16 ∧ (V.r8 (tv t)).toNat + (64 + 32*j) < Kn P ∧ (V.r50 (tv t) (BitVec.ofNat 32 p) P).toNat < Mn P := by
  have ht : (V.r50 (tv t) (BitVec.ofNat 32 p) P).toNat < 2^31 := by
    rw [val_r50 P h l p hp t ha]
    apply h.t
    have := used_bound P p ha
    omega
  have hm (htok : V.p3 (tv t) (BitVec.ofNat 32 p) P = true) :
      (V.r50 (tv t) (BitVec.ofNat 32 p) P).toNat < Mn P := by
    unfold V.p3 at htok
    rw [BV.slt_nat _ (V.r38 P) _ (Mn P) rfl rfl ht h.v] at htok
    exact of_decide_eq_true htok
  unfold V.Lr148 V.Lr176 V.Lr174
  split
  case isFalse => exact .inl rfl
  rename_i hflag
  split
  case isFalse => exact .inl rfl
  rename_i htok
  split
  case isFalse => exact .inl rfl
  rename_i hsize
  exact .inr ⟨rfl, mask_loop P h t j hj hflag hsize, hm htok⟩

theorem mask_c64 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) (j : Nat) (hj : j < nit P) :
    (V.Lr151 (tv t) P (c296 P j) (c333 j)).toNat = 0 ∨ (V.Lr151 (tv t) P (c296 P j) (c333 j)).toNat = 16 ∧ (V.r8 (tv t)).toNat + (64 + 32*j) < Kn P := by
  unfold V.Lr151 V.Lr174
  split
  case isFalse => exact .inl rfl
  rename_i hflag
  split
  case isFalse => exact .inl rfl
  rename_i hsize
  exact .inr ⟨rfl, mask_loop P h t j hj hflag hsize⟩

theorem mask_c65 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) (j : Nat) (hj : j < nit P) :
    (V.Lr151 (tv t) P (c296 P j) (c333 j)).toNat = 0 ∨ (V.Lr151 (tv t) P (c296 P j) (c333 j)).toNat = 16 ∧ (V.r8 (tv t)).toNat + (64 + 32*j) < Kn P := by
  unfold V.Lr151 V.Lr174
  split
  case isFalse => exact .inl rfl
  rename_i hflag
  split
  case isFalse => exact .inl rfl
  rename_i hsize
  exact .inr ⟨rfl, mask_loop P h t j hj hflag hsize⟩

end M
