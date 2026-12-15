import Agent.Moe2.Helper.RaceMeta
set_option autoImplicit false
namespace M
open BV RaceLib
variable {e : Nat}

/-- A guarded half load is safe when the token addresses a real output row. -/
theorem weight_read (P : Inputs) (h : PR e P) (l : LV e P) (r : BitVec 32)
    (i : Nat) (hi : i < used P) (hr : r.toNat = tok P i)
    (hg : r.slt (V.r38 P) = true) :
    LoadOK e P (wide true r * wide true 2 + V.q9 P) 2 := by
  have ht := h.t i hi
  rw [slt_nat r (V.r38 P) _ (Mn P) hr rfl ht h.v] at hg
  have hv := of_decide_eq_true hg
  have hm : (⟨P.b64 3,2 * Mn P,false⟩ : Buffer) ∈ (LP e P).buffers := by
    repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  have hb : (P.b64 3).toNat + 2 * Mn P ≤ 2^64 := l.2.1 _ hm
  have ha : (wide true r * wide true 2 + V.q9 P).toNat = (P.b64 3).toNat + 2 * tok P i := by
    have h2 : (wide true (2 : BitVec 32)).toNat = 2 := rfl
    rw [BitVec.toNat_add,BitVec.toNat_mul,wide_nat _ _ hr ht,h2,V.q9];omega
  have := h.w2
  refine ⟨by omega,.inr ⟨_,hm,rfl,?_,?_⟩⟩ <;> simp only [ha] <;> omega

theorem weight0 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) (hg : V.Lp15 (tv t) (BitVec.ofNat 32 p) P = true) :
    LoadOK e P (V.Lq49 (tv t) (BitVec.ofNat 32 p) P) 2 :=
  weight_read P h l _ _ (by have := used_bound P p ha; have := wt_idx t; omega)
    (val_r51 P h l p hp t ha) hg

theorem weight1 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) (hg : V.Lp16 (tv t) (BitVec.ofNat 32 p) P = true) :
    LoadOK e P (V.Lq50 (tv t) (BitVec.ofNat 32 p) P) 2 :=
  weight_read P h l _ _ (by have := used_bound P p ha; have := wt_idx t; omega)
    (val_r52 P h l p hp t ha) hg

theorem weight2 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) (hg : V.Lp17 (tv t) (BitVec.ofNat 32 p) P = true) :
    LoadOK e P (V.Lq51 (tv t) (BitVec.ofNat 32 p) P) 2 :=
  weight_read P h l _ _ (by have := used_bound P p ha; have := wt_idx t; omega)
    (val_r53 P h l p hp t ha) hg

theorem weight3 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) (hg : V.Lp18 (tv t) (BitVec.ofNat 32 p) P = true) :
    LoadOK e P (V.Lq52 (tv t) (BitVec.ofNat 32 p) P) 2 :=
  weight_read P h l _ _ (by have := used_bound P p ha; have := wt_idx t; omega)
    (val_r54 P h l p hp t ha) hg

end M
