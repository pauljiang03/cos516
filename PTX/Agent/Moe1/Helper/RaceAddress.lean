import Agent.Moe1.Helper.RaceMeta
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
namespace M
open RaceLib BV
variable {e : Nat}

theorem r8_align : ∀ t : Fin 128, (V.r8 (tv t)).toNat % 8 = 0 := by decide +kernel

theorem cp_mad_align (v s r : BitVec 32) (hs : s.toNat % 8 = 0) (hr : r.toNat % 8 = 0) :
    (v * s + r).toNat % 8 = 0 := by
  have := mul_mod_right _ v.toNat _ hs
  rw [BitVec.toNat_add,BitVec.toNat_mul]
  omega

theorem cp_ptr_align (x : BitVec 32) (a : BitVec 64) (hx : x.toNat % 8 = 0) (ha : a.toNat % 16 = 0) :
    (wide true x * wide true 2 + a).toNat % 16 = 0 := by
  have h2 : (wide true (2 : BitVec 32)).toNat = 2 := rfl
  have := wide_mod8 x
  rw [BitVec.toNat_add,BitVec.toNat_mul,h2]
  omega

theorem cp_shift (x : BitVec 64) : x <<< (1 : Nat) = x * wide true 2 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_mul]
  rfl

theorem cp_next_offset (x : BitVec 64) (j : Nat) :
    x + 128 + BitVec.ofNat 64 j * 64 = x + BitVec.ofNat 64 (2 * (64 + 32*j)) := by
  rw [BitVec.add_assoc,Nat.mul_add,BitVec.ofNat_add,← Nat.mul_assoc]
  rw [Nat.mul_comm (2*32),BitVec.ofNat_mul,BitVec.ofNat_mul]
  rfl

theorem cp_mad_nat (v s r : BitVec 32) (hv : v.toNat * s.toNat + r.toNat < 2^31) :
    (wide true (v * s + r)).toNat = v.toNat * s.toNat + r.toNat := by
  apply wide_nat _ _ _ hv
  rw [BitVec.toNat_add,BitVec.toNat_mul]
  omega

theorem src_A (P : Inputs) (h : PR e P) (l : LV e P) (t : Fin 128) (v : BitVec 32)
    (k : Nat) (hk : k % 8 = 0) (z : BitVec 32)
    (hz : z.toNat = 0 ∨ z.toNat = 16 ∧ (V.r8 (tv t)).toNat + k < Kn P ∧ v.toNat < rows P) :
    SrcOK e P (wide true (v * V.r39 P + V.r8 (tv t)) * wide true 2 + V.q6 P +
      BitVec.ofNat 64 (2 * k)) z := by
  have hr := r8_align t
  have ha := cp_ptr_align _ (V.q6 P) (cp_mad_align v (V.r39 P) _ h.sa8 hr) h.a16
  refine ⟨by omega,?_,?_⟩
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  rcases hz with h0|⟨h16,hk',hv⟩
  · exact .inl h0
  have hv' := Nat.mul_le_mul_right (Sa P) (show v.toNat ≤ rows P - 1 by omega)
  have hb := h.ba
  have hu : (wide true (v * V.r39 P + V.r8 (tv t))).toNat = v.toNat * Sa P + (V.r8 (tv t)).toNat :=
    cp_mad_nat _ (P.b32 11) _ (by unfold Sa at hv' hb; omega)
  have h2 : (wide true (2 : BitVec 32)).toNat = 2 := rfl
  have hl : Aa P + 2 * ((rows P - 1) * Sa P + Kn P) ≤ 2^64 := l.2.1 _ (memA e P)
  have hk8 := h.k8
  refine .inr ⟨_,memA e P,rfl,?_,?_⟩ <;>
    simp only [bufA,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat,hu,h2,V.q6] <;> unfold Aa at hl <;> omega

theorem src_B (P : Inputs) (h : PR e P) (l : LV e P) (t : Fin 128) (v u : BitVec 32)
    (hv : v.toNat < Nn P) (hu : u.toNat < e)
    (k : Nat) (hk : k % 8 = 0) (z : BitVec 32)
    (hz : z.toNat = 0 ∨ z.toNat = 16 ∧ (V.r8 (tv t)).toNat + k < Kn P) :
    SrcOK e P (wide true (v * V.r41 P + V.r8 (tv t)) * wide true 2 +
      (wide true (u * V.r40 P) * wide true 2 + V.q7 P) + BitVec.ofNat 64 (2 * k)) z := by
  have hr := r8_align t
  have he8 : (u * V.r40 P).toNat % 8 = 0 := by
    have hh := mul_mod_right _ u.toNat _ h.se8; unfold Se at hh
    rw [BitVec.toNat_mul,V.r40]; omega
  have ha := cp_ptr_align _ _ (cp_mad_align v (V.r41 P) _ h.sb8 hr) (cp_ptr_align _ (V.q7 P) he8 h.b16)
  refine ⟨by omega,?_,?_⟩
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  rcases hz with h0|⟨h16,hk'⟩
  · exact .inl h0
  have hv' := Nat.mul_le_mul_right (Sb P) (show v.toNat ≤ Nn P - 1 by omega)
  have hu' := Nat.mul_le_mul_right (Se P) (show u.toNat ≤ e - 1 by omega)
  have hb := h.bb; have he := h.be
  have hw : (wide true (v * V.r41 P + V.r8 (tv t))).toNat = v.toNat * Sb P + (V.r8 (tv t)).toNat :=
    cp_mad_nat _ (P.b32 13) _ (by unfold Sb at hv' hb; omega)
  have hu0 : (wide true (u * V.r40 P)).toNat = u.toNat * Se P :=
    wide_nat _ _ (mul_nat u (P.b32 12) _ (Se P) rfl rfl (by omega)) (by omega)
  have h2 : (wide true (2 : BitVec 32)).toNat = 2 := rfl
  have hl : Ba P + 2 * ((e-1)*Se P + (Nn P - 1) * Sb P + Kn P) ≤ 2^64 := l.2.1 _ (memB e P)
  have hk8 := h.k8
  refine .inr ⟨_,memB e P,rfl,?_,?_⟩ <;>
    simp only [bufB,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat,hw,hu0,h2,V.q7] <;> unfold Ba at hl <;> omega

theorem col_rem (P : Inputs) (h : PR e P) (v : BitVec 32) (hv : v.toNat < 2^31) :
    (v.srem (V.r35 P)).toNat < Nn P := by
  rw [srem_nat v (V.r35 P) _ (Nn P) rfl rfl hv (by have := h.n;omega)]
  exact Nat.mod_lt _ h.n1

theorem b_cols (P : Inputs) (h : PR e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) :
    (V.r84 (tv t) (BitVec.ofNat 32 p) P).toNat < Nn P ∧
    (V.r85 (tv t) (BitVec.ofNat 32 p) P).toNat < Nn P := by
  have pn' := h.pnlt hp; unfold gn at pn'
  have := h.n
  have hc := r81_nat P h p hp
  have ht := r76_nat t
  have hr : (V.r82 (tv t) (BitVec.ofNat 32 p) P).toNat = 64 * pn P p + t.val / 4 := by
    rw [V.r82,or_nat _ _ 6 (by omega) (by omega),hc,ht]
  refine ⟨col_rem P h _ (by omega),col_rem P h _ ?_⟩
  rw [V.r83, BitVec.toNat_or]
  have u : ∀ a : Nat, a ||| (32 : BitVec 32).toNat ≤ a + 32 := fun a => Nat.or_le_add
  exact Nat.lt_of_le_of_lt (u _) (by omega)

theorem half_row (P : Inputs) (h : PR e P) (r : BitVec 32) (hr : r.toNat < Mn P) :
    ((r + (r >>> (31 : Nat))).sshiftRight 1).toNat < rows P := by
  have := h.v
  have he : (r >>> (31 : Nat)).toNat = 0 := by rw [ushr_nat _ 31 _ rfl];omega
  have hx := add_nat r _ _ _ rfl he (by omega)
  rw [sshr_nat _ 1 _ hx (by omega)]
  unfold rows; omega

theorem src_q19 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) (z : BitVec 32)
    (hz : z.toNat = 0 ∨ z.toNat = 16 ∧ (V.r8 (tv t)).toNat + 0 < Kn P ∧ (V.r49 (tv t) (BitVec.ofNat 32 p) P).toNat < Mn P) :
    SrcOK e P (V.q19 (tv t) (BitVec.ofNat 32 p) P) z := by
  rw [← BitVec.add_zero (V.q19 (tv t) (BitVec.ofNat 32 p) P)]
  refine src_A P h l t (V.r88 (tv t) (BitVec.ofNat 32 p) P) 0 (by omega) z ?_
  rcases hz with h0|⟨h16,hk,hv⟩
  · exact .inl h0
  · exact .inr ⟨h16,hk,half_row P h _ hv⟩

theorem src_q20 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) (z : BitVec 32)
    (hz : z.toNat = 0 ∨ z.toNat = 16 ∧ (V.r8 (tv t)).toNat + 0 < Kn P ∧ (V.r50 (tv t) (BitVec.ofNat 32 p) P).toNat < Mn P) :
    SrcOK e P (V.q20 (tv t) (BitVec.ofNat 32 p) P) z := by
  rw [← BitVec.add_zero (V.q20 (tv t) (BitVec.ofNat 32 p) P)]
  refine src_A P h l t (V.r91 (tv t) (BitVec.ofNat 32 p) P) 0 (by omega) z ?_
  rcases hz with h0|⟨h16,hk,hv⟩
  · exact .inl h0
  · exact .inr ⟨h16,hk,half_row P h _ hv⟩

theorem src_q21 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) (z : BitVec 32)
    (hz : z.toNat = 0 ∨ z.toNat = 16 ∧ (V.r8 (tv t)).toNat + 0 < Kn P) :
    SrcOK e P (V.q21 (tv t) (BitVec.ofNat 32 p) P) z := by
  rw [← BitVec.add_zero (V.q21 (tv t) (BitVec.ofNat 32 p) P)]
  refine src_B P h l t (V.r84 (tv t) (BitVec.ofNat 32 p) P) (V.r55 (BitVec.ofNat 32 p) P)
    (b_cols P h p hp t).1 ?_ 0 (by omega) z hz
  rw [val_r55 P h l p hp t ha];exact h.x _ ha

theorem src_q22 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) (z : BitVec 32)
    (hz : z.toNat = 0 ∨ z.toNat = 16 ∧ (V.r8 (tv t)).toNat + 0 < Kn P) :
    SrcOK e P (V.q22 (tv t) (BitVec.ofNat 32 p) P) z := by
  rw [← BitVec.add_zero (V.q22 (tv t) (BitVec.ofNat 32 p) P)]
  refine src_B P h l t (V.r85 (tv t) (BitVec.ofNat 32 p) P) (V.r55 (BitVec.ofNat 32 p) P)
    (b_cols P h p hp t).2 ?_ 0 (by omega) z hz
  rw [val_r55 P h l p hp t ha];exact h.x _ ha

theorem src_q23 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) (z : BitVec 32)
    (hz : z.toNat = 0 ∨ z.toNat = 16 ∧ (V.r8 (tv t)).toNat + 32 < Kn P ∧ (V.r49 (tv t) (BitVec.ofNat 32 p) P).toNat < Mn P) :
    SrcOK e P (V.q23 (tv t) (BitVec.ofNat 32 p) P) z := by
  refine src_A P h l t (V.r88 (tv t) (BitVec.ofNat 32 p) P) 32 (by omega) z ?_
  rcases hz with h0|⟨h16,hk,hv⟩
  · exact .inl h0
  · exact .inr ⟨h16,hk,half_row P h _ hv⟩

theorem src_q24 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) (z : BitVec 32)
    (hz : z.toNat = 0 ∨ z.toNat = 16 ∧ (V.r8 (tv t)).toNat + 32 < Kn P ∧ (V.r50 (tv t) (BitVec.ofNat 32 p) P).toNat < Mn P) :
    SrcOK e P (V.q24 (tv t) (BitVec.ofNat 32 p) P) z := by
  refine src_A P h l t (V.r91 (tv t) (BitVec.ofNat 32 p) P) 32 (by omega) z ?_
  rcases hz with h0|⟨h16,hk,hv⟩
  · exact .inl h0
  · exact .inr ⟨h16,hk,half_row P h _ hv⟩

theorem src_q25 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) (z : BitVec 32)
    (hz : z.toNat = 0 ∨ z.toNat = 16 ∧ (V.r8 (tv t)).toNat + 32 < Kn P) :
    SrcOK e P (V.q25 (tv t) (BitVec.ofNat 32 p) P) z := by
  refine src_B P h l t (V.r84 (tv t) (BitVec.ofNat 32 p) P) (V.r55 (BitVec.ofNat 32 p) P)
    (b_cols P h p hp t).1 ?_ 32 (by omega) z hz
  rw [val_r55 P h l p hp t ha];exact h.x _ ha

theorem src_q26 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) (z : BitVec 32)
    (hz : z.toNat = 0 ∨ z.toNat = 16 ∧ (V.r8 (tv t)).toNat + 32 < Kn P) :
    SrcOK e P (V.q26 (tv t) (BitVec.ofNat 32 p) P) z := by
  refine src_B P h l t (V.r85 (tv t) (BitVec.ofNat 32 p) P) (V.r55 (BitVec.ofNat 32 p) P)
    (b_cols P h p hp t).2 ?_ 32 (by omega) z hz
  rw [val_r55 P h l p hp t ha];exact h.x _ ha

theorem src_c53 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) (j : Nat) (z : BitVec 32)
    (hz : z.toNat = 0 ∨ z.toNat = 16 ∧ (V.r8 (tv t)).toNat + (64 + 32*j) < Kn P ∧ (V.r49 (tv t) (BitVec.ofNat 32 p) P).toNat < Mn P) :
    SrcOK e P (c53 (tv t) (BitVec.ofNat 32 p) P j) z := by
  unfold c53 V.q53 V.q43 V.q42 V.q1
  change SrcOK e P (((_ : BitVec 64) <<< (1 : Nat)) + _ + 128 + BitVec.ofNat 64 j * 64) z
  rw [cp_next_offset, cp_shift]
  refine src_A P h l t (V.r88 (tv t) (BitVec.ofNat 32 p) P) (64 + 32*j) (by omega) z ?_
  rcases hz with h0|⟨h16,hk,hv⟩
  · exact .inl h0
  · exact .inr ⟨h16,hk,half_row P h _ hv⟩

theorem src_c54 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) (j : Nat) (z : BitVec 32)
    (hz : z.toNat = 0 ∨ z.toNat = 16 ∧ (V.r8 (tv t)).toNat + (64 + 32*j) < Kn P ∧ (V.r50 (tv t) (BitVec.ofNat 32 p) P).toNat < Mn P) :
    SrcOK e P (c54 (tv t) (BitVec.ofNat 32 p) P j) z := by
  unfold c54 V.q54 V.q41 V.q40 V.q2
  change SrcOK e P (((_ : BitVec 64) <<< (1 : Nat)) + _ + 128 + BitVec.ofNat 64 j * 64) z
  rw [cp_next_offset, cp_shift]
  refine src_A P h l t (V.r91 (tv t) (BitVec.ofNat 32 p) P) (64 + 32*j) (by omega) z ?_
  rcases hz with h0|⟨h16,hk,hv⟩
  · exact .inl h0
  · exact .inr ⟨h16,hk,half_row P h _ hv⟩

theorem src_c55 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) (j : Nat) (z : BitVec 32)
    (hz : z.toNat = 0 ∨ z.toNat = 16 ∧ (V.r8 (tv t)).toNat + (64 + 32*j) < Kn P) :
    SrcOK e P (c55 (tv t) (BitVec.ofNat 32 p) P j) z := by
  unfold c55 V.q55 V.q39 V.q38 V.q33 V.q37 V.q3 V.q4
  change SrcOK e P (((_ : BitVec 64) <<< (1 : Nat)) + ((_ : BitVec 64) <<< (1 : Nat)) + _ + 128 + BitVec.ofNat 64 j * 64) z
  rw [cp_next_offset,cp_shift,cp_shift,BitVec.add_comm (wide true _ * _) (wide true _ * _),BitVec.add_assoc _ _ (V.q7 P)]
  refine src_B P h l t (V.r84 (tv t) (BitVec.ofNat 32 p) P) (V.r55 (BitVec.ofNat 32 p) P)
    (b_cols P h p hp t).1 ?_ (64 + 32*j) (by omega) z hz
  rw [val_r55 P h l p hp t ha];exact h.x _ ha

theorem src_c56 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) (j : Nat) (z : BitVec 32)
    (hz : z.toNat = 0 ∨ z.toNat = 16 ∧ (V.r8 (tv t)).toNat + (64 + 32*j) < Kn P) :
    SrcOK e P (c56 (tv t) (BitVec.ofNat 32 p) P j) z := by
  unfold c56 V.q56 V.q36 V.q35 V.q33 V.q34 V.q3 V.q5
  change SrcOK e P (((_ : BitVec 64) <<< (1 : Nat)) + ((_ : BitVec 64) <<< (1 : Nat)) + _ + 128 + BitVec.ofNat 64 j * 64) z
  rw [cp_next_offset,cp_shift,cp_shift,BitVec.add_comm (wide true _ * _) (wide true _ * _),BitVec.add_assoc _ _ (V.q7 P)]
  refine src_B P h l t (V.r85 (tv t) (BitVec.ofNat 32 p) P) (V.r55 (BitVec.ofNat 32 p) P)
    (b_cols P h p hp t).2 ?_ (64 + 32*j) (by omega) z hz
  rw [val_r55 P h l p hp t ha];exact h.x _ ha

end M
