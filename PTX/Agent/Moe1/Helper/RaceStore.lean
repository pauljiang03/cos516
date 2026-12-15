import Agent.Moe1.Helper.RaceMeta

set_option autoImplicit false
namespace M
open BV RaceLib
variable {e : Nat}

theorem st_col (P : Inputs) (h : PR e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) :
    (V.r6 (tv t) (BitVec.ofNat 32 p) P).toNat = ccol P p t ∧ ccol P p t < 2^31 := by
  have hr := r81_nat P h p hp
  have ht := r78_nat t
  have hn := h.pnlt hp
  have := h.n
  unfold gn at hn
  unfold ccol
  rw [V.r6,or_nat _ _ 6 (by omega) (by omega),hr,ht]
  exact ⟨rfl,by omega⟩

theorem store_core (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) (i : Nat) (hi : i < 4) (r : BitVec 32)
    (hr : r.toNat = crow P p t i)
    (hg : (BitVec.slt (V.r6 (tv t) (BitVec.ofNat 32 p) P) (V.r35 P) && BitVec.slt r (V.r38 P)) = true) :
    StC P p t i (wide true (r * V.r42 P) * wide true 2 + V.q8 P +
        wide true (V.r6 (tv t) (BitVec.ofNat 32 p) P) * wide true 2) := by
  have hu : ci P p t i < used P := by have := used_bound P p ha;unfold ci;omega
  have ht : crow P p t i < 2^31 := h.t _ hu
  have hn : Nn P < 2^31 := by have := h.n;omega
  obtain ⟨hc,hc'⟩ := st_col P h p hp t
  rw [slt_nat _ (V.r35 P) _ (Nn P) hc rfl hc' hn, slt_nat r (V.r38 P) _ (Mn P) hr rfl ht h.v] at hg
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hg
  have hc8 : ccol P p t % 8 = 0 := by unfold ccol;omega
  have hcL : ccol P p t + 8 ≤ Nn P := by have := h.n8;omega
  refine ⟨hi,?_,hg.2,hcL,hu⟩
  have hb := Nat.mul_le_mul_right (Sc P) (show crow P p t i ≤ Mn P - 1 by omega)
  have hb' := h.bc
  have hl : Ca P + 2 * ((Mn P - 1) * Sc P + Nn P) ≤ 2^64 := l.2.1 _ (memC e P)
  have hprod := mul_nat r (V.r42 P) _ (Sc P) hr rfl (by omega)
  have row := wide_nat _ _ hprod (by omega)
  have col := wide_nat _ _ hc hc'
  have h2 : (wide true (2 : BitVec 32)).toNat = 2 := rfl
  have hq : (V.q8 P).toNat = Ca P := rfl
  rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_mul,row,col,h2,hq]
  omega

theorem st_C0 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) (hg : V.Lp15 (tv t) (BitVec.ofNat 32 p) P = true) :
    StC P p t 0 (V.Lq44 (tv t) (BitVec.ofNat 32 p) P) :=
  store_core P h l p hp t ha 0 (by decide) _ (val_r51 P h l p hp t ha) hg

theorem st_C1 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) (hg : V.Lp16 (tv t) (BitVec.ofNat 32 p) P = true) :
    StC P p t 1 (V.Lq45 (tv t) (BitVec.ofNat 32 p) P) :=
  store_core P h l p hp t ha 1 (by decide) _ (val_r52 P h l p hp t ha) hg

theorem st_C2 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) (hg : V.Lp17 (tv t) (BitVec.ofNat 32 p) P = true) :
    StC P p t 2 (V.Lq46 (tv t) (BitVec.ofNat 32 p) P) :=
  store_core P h l p hp t ha 2 (by decide) _ (val_r53 P h l p hp t ha) hg

theorem st_C3 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) (hg : V.Lp18 (tv t) (BitVec.ofNat 32 p) P = true) :
    StC P p t 3 (V.Lq47 (tv t) (BitVec.ofNat 32 p) P) :=
  store_core P h l p hp t ha 3 (by decide) _ (val_r54 P h l p hp t ha) hg

end M
