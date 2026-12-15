import Agent.Moe2.Helper.RaceMath
import Agent.Moe2.Helper.RaceGlob
import Agent.Moe2.Helper.RaceBV

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
namespace M
open RaceLib BV
variable {e : Nat}

theorem ceil64 (x : BitVec 32) (h : x.toNat + 63 < 2^31) :
    let y := x + 63
    ((y + (y.sshiftRight 31 >>> 26)).sshiftRight 6).toNat = (x.toNat + 63) / 64 := by
  let y := x + 63
  have hy : y.toNat = x.toNat + 63 := BV.add_nat x 63 _ 63 rfl rfl (by omega)
  have hz := sshr_nat y 31 _ hy h
  have h0 : y.sshiftRight 31 >>> 26 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [ushr_nat _ 26 _ hz]; simp; omega
  change ((y + (y.sshiftRight 31 >>> 26)).sshiftRight 6).toNat = _
  simp [h0]
  exact sshr_nat y 6 _ hy h

theorem wideU (a : BitVec 32) : wide false a = BitVec.ofNat 64 a.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [wide]

theorem idx4 (a : BitVec 32) (x : Nat) (ha : a.toNat = x) (b : BitVec 64) :
    wide false a * wide false 4 + b = b + BitVec.ofNat 64 (4 * x) := by
  rw [wideU, ha, wideU,BitVec.add_comm, Nat.mul_comm,BitVec.ofNat_mul]
  rfl

theorem addOffset4 (b : BitVec 64) (x y : Nat) :
    b + BitVec.ofNat 64 (4 * x) + BitVec.ofNat 64 (4 * y) = b + BitVec.ofNat 64 (4 * (x+y)) := by
  rw [BitVec.add_assoc,Nat.mul_add,BitVec.ofNat_add]

theorem r48_nat (P : Inputs) (h : PR e P) : (V.r48 P).toNat = gn P :=
  ceil64 (P.b32 7) h.n
theorem r78_nat (P : Inputs) (h : PR e P) : (V.r78 P).toNat = gm P :=
  ceil64 (P.b32 9) h.m

theorem r2_nat (P : Inputs) (h : PR e P) (p : Nat) (hp : p < gm P * gn P) :
    (V.r2 (BitVec.ofNat 32 p) P).toNat = pm P p := by
  have := h.grid
  have hd : gn P < 2^31 := by have := h.n; unfold gn;omega
  exact srem_nat _ _ p (gn P) (by simp [V.r1];omega) (r48_nat P h) (by omega) hd

theorem r79_nat (P : Inputs) (h : PR e P) (p : Nat) (hp : p < gm P * gn P) :
    (V.r79 (BitVec.ofNat 32 p) P).toNat = pn P p := by
  have := h.grid
  have hd : gm P < 2^31 := by have := h.m; unfold gm;omega
  exact sdiv_nat _ _ p (gm P) (by simp [V.r1];omega) (r78_nat P h) (by omega) hd

theorem pm_bound (P : Inputs) (h : PR e P) (p : Nat) : 64 * pm P p + 63 < 2^31 := by
  have hh : pm P p < gn P := Nat.mod_lt p h.gn1
  have := h.n; unfold gn at hh;omega

theorem r3_nat (P : Inputs) (h : PR e P) (p : Nat) (hp : p < gm P * gn P) :
    (V.r3 (BitVec.ofNat 32 p) P).toNat = 64 * pm P p := by
  rw [Nat.mul_comm]
  exact shl_nat _ 6 _ (r2_nat P h p hp) (by have := pm_bound P h p;omega)

theorem r88_nat (P : Inputs) (h : PR e P) (p : Nat) (hp : p < gm P * gn P) :
    (V.r88 (BitVec.ofNat 32 p) P).toNat = 64 * pn P p := by
  have hh := h.pnlt hp; have := h.n; unfold gn at hh
  rw [Nat.mul_comm]
  exact shl_nat _ 6 _ (r79_nat P h p hp) (by omega)

theorem p1_iff (P : Inputs) (h : PR e P) (p : Nat) (hp : p < gm P * gn P) :
    V.p1 (BitVec.ofNat 32 p) P = true ↔ active P p := by
  have hn : np P < 2^31 := by have hh := h.u; have := h.m; unfold used at hh; omega
  have hh : (V.r43 P).toNat = np P := by simp [V.r43,V.q12,np]
  rw [V.p1,slt_nat _ _ _ _ (r3_nat P h p hp) hh (by have := pm_bound P h p;omega) hn]
  simp [active]

theorem r81_nat : ∀ t : Fin 128, (V.r81 (tv t)).toNat = t.val / 4 := by decide +kernel
theorem r83_nat : ∀ t : Fin 128, (V.r83 (tv t)).toNat = t.val / 8 := by decide +kernel
theorem r84_nat : ∀ t : Fin 128, (V.r84 (tv t)).toNat = 8 * (t.val % 8) := by decide +kernel

theorem used_bound (P : Inputs) (p : Nat) (ha : active P p) : 64 * pm P p + 64 ≤ used P := by
  unfold active at ha; unfold used; omega

theorem load4 (P : Inputs) (l : LV e P) (b : BitVec 64) (size i : Nat)
    (hb : (⟨b,size,false⟩ : Buffer) ∈ (LP e P).buffers)
    (h4 : b.toNat % 4 = 0) (hi : 4 * i + 4 ≤ size) :
    LoadOK e P (b + BitVec.ofNat 64 (4 * i)) 4 := by
  have hl : b.toNat + size ≤ 2^64 := l.2.1 _ hb
  have ha : (b + BitVec.ofNat 64 (4*i)).toNat = b.toNat + 4*i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  refine ⟨by omega, .inr ⟨_,hb,rfl,?_,?_⟩⟩ <;> simp only [ha] <;> omega

theorem load_q12 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) : LoadOK e P (V.q12 P) 4 := by
  have hb : (⟨P.b64 6,4,false⟩ : Buffer) ∈ (LP e P).buffers := by
    repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  exact ⟨h.p4,.inr ⟨_,hb,rfl,Nat.le_refl _,Nat.le_refl _⟩⟩

theorem load_token (P : Inputs) (h : PR e P) (l : LV e P) (i : Nat) (hi : i < used P) :
    LoadOK e P (P.b64 4 + BitVec.ofNat 64 (4 * i)) 4 := by
  apply load4 P l _ (4 * Em P) _ _ h.t4 (by have := h.u;omega)
  repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem

theorem load_q23 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) : LoadOK e P (V.q23 (BitVec.ofNat 32 p) P) 4 := by
  rw [V.q23,idx4 _ _ (r2_nat P h p hp)]
  apply load4 P l _ (4 * gm P) _ _ h.x4
  · have := used_bound P p ha; have := h.u; unfold gm;omega
  · repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem

theorem val_r59 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P)
    (t : Fin 128) (ha : active P p) : (V.r59 (BitVec.ofNat 32 p) P).toNat = ex P (pm P p) := by
  rw [V.r59,V.q23,idx4 _ _ (r2_nat P h p hp)]; simp [ex,V.q11]

theorem wt_idx : ∀ t : Fin 128, (V.r82 (tv t)).toNat ≤ 23 := by decide +kernel
theorem idx_shift (x : Nat) :
    (BitVec.ofNat 64 x <<< (2 : Nat)) = BitVec.ofNat 64 (4*x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem addr_q13 (P : Inputs) (h : PR e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) :
    V.q13 (tv t) (BitVec.ofNat 32 p) P = P.b64 4 + BitVec.ofNat 64 (4 * (64 * pm P p + t.val / 4 + 0)) := by
  have hn : (V.r81 (tv t)).toNat < 2^6 := by rw [r81_nat]; omega
  have hh := r3_nat P h p hp
  rw [V.q13,V.r85,idx4 _ _ (or_nat _ _ 6 (by rw [hh]; omega) hn), hh, r81_nat]
  rfl

theorem load_q13 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    LoadOK e P (V.q13 (tv t) (BitVec.ofNat 32 p) P) 4 := by
  rw [addr_q13 P h p hp t]
  apply load_token P h l
  have := used_bound P p ha
  have := t.isLt
  omega

theorem val_r49 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    (V.r49 (tv t) (BitVec.ofNat 32 p) P).toNat = tok P (64 * pm P p + t.val / 4 + 0) := by
  simp [V.r49, addr_q13 P h p hp t,tok]

theorem addr_q14 (P : Inputs) (h : PR e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) :
    V.q14 (tv t) (BitVec.ofNat 32 p) P = P.b64 4 + BitVec.ofNat 64 (4 * (64 * pm P p + t.val / 4 + 32)) := by
  rw [V.q14,V.q36,V.q35,V.q34,V.q32,V.q33,wideU,wideU,r3_nat P h p hp,
    r81_nat,← BitVec.ofNat_add]
  change P.b64 4 + (BitVec.ofNat 64 _ <<< (2 : Nat)) + _ = _
  rw [idx_shift]
  exact addOffset4 _ _ 32

theorem load_q14 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    LoadOK e P (V.q14 (tv t) (BitVec.ofNat 32 p) P) 4 := by
  rw [addr_q14 P h p hp t]
  apply load_token P h l
  have := used_bound P p ha
  have := t.isLt
  omega

theorem val_r50 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    (V.r50 (tv t) (BitVec.ofNat 32 p) P).toNat = tok P (64 * pm P p + t.val / 4 + 32) := by
  simp [V.r50, addr_q14 P h p hp t,tok]

theorem addr_q15 (P : Inputs) (h : PR e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) :
    V.q15 (tv t) (BitVec.ofNat 32 p) P = P.b64 4 + BitVec.ofNat 64 (4 * (64 * pm P p + (V.r82 (tv t)).toNat + 0)) := by
  have hn : (V.r82 (tv t)).toNat < 2^6 := by have := wt_idx t; omega
  have hh := r3_nat P h p hp
  rw [V.q15,V.r86,idx4 _ _ (or_nat _ _ 6 (by rw [hh]; omega) hn), hh]
  rfl

theorem load_q15 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    LoadOK e P (V.q15 (tv t) (BitVec.ofNat 32 p) P) 4 := by
  rw [addr_q15 P h p hp t]
  apply load_token P h l
  have := used_bound P p ha
  have := wt_idx t
  omega

theorem val_r51 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    (V.r51 (tv t) (BitVec.ofNat 32 p) P).toNat = tok P (64 * pm P p + (V.r82 (tv t)).toNat + 0) := by
  simp [V.r51, addr_q15 P h p hp t,tok]

theorem addr_q16 (P : Inputs) (h : PR e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) :
    V.q16 (tv t) (BitVec.ofNat 32 p) P = P.b64 4 + BitVec.ofNat 64 (4 * (64 * pm P p + (V.r82 (tv t)).toNat + 8)) := by
  rw [V.q16,addr_q15 P h p hp t]
  exact addOffset4 _ (64 * pm P p + (V.r82 (tv t)).toNat) 8

theorem load_q16 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    LoadOK e P (V.q16 (tv t) (BitVec.ofNat 32 p) P) 4 := by
  rw [addr_q16 P h p hp t]
  apply load_token P h l
  have := used_bound P p ha
  have := wt_idx t
  omega

theorem val_r52 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    (V.r52 (tv t) (BitVec.ofNat 32 p) P).toNat = tok P (64 * pm P p + (V.r82 (tv t)).toNat + 8) := by
  simp [V.r52, addr_q16 P h p hp t,tok]

theorem addr_q17 (P : Inputs) (h : PR e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) :
    V.q17 (tv t) (BitVec.ofNat 32 p) P = P.b64 4 + BitVec.ofNat 64 (4 * (64 * pm P p + (V.r82 (tv t)).toNat + 32)) := by
  rw [V.q17,addr_q15 P h p hp t]
  exact addOffset4 _ (64 * pm P p + (V.r82 (tv t)).toNat) 32

theorem load_q17 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    LoadOK e P (V.q17 (tv t) (BitVec.ofNat 32 p) P) 4 := by
  rw [addr_q17 P h p hp t]
  apply load_token P h l
  have := used_bound P p ha
  have := wt_idx t
  omega

theorem val_r53 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    (V.r53 (tv t) (BitVec.ofNat 32 p) P).toNat = tok P (64 * pm P p + (V.r82 (tv t)).toNat + 32) := by
  simp [V.r53, addr_q17 P h p hp t,tok]

theorem addr_q18 (P : Inputs) (h : PR e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) :
    V.q18 (tv t) (BitVec.ofNat 32 p) P = P.b64 4 + BitVec.ofNat 64 (4 * (64 * pm P p + (V.r82 (tv t)).toNat + 40)) := by
  rw [V.q18,addr_q15 P h p hp t]
  exact addOffset4 _ (64 * pm P p + (V.r82 (tv t)).toNat) 40

theorem load_q18 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    LoadOK e P (V.q18 (tv t) (BitVec.ofNat 32 p) P) 4 := by
  rw [addr_q18 P h p hp t]
  apply load_token P h l
  have := used_bound P p ha
  have := wt_idx t
  omega

theorem val_r54 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    (V.r54 (tv t) (BitVec.ofNat 32 p) P).toNat = tok P (64 * pm P p + (V.r82 (tv t)).toNat + 40) := by
  simp [V.r54, addr_q18 P h p hp t,tok]

theorem addr_q19 (P : Inputs) (h : PR e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) :
    V.q19 (tv t) (BitVec.ofNat 32 p) P = P.b64 4 + BitVec.ofNat 64 (4 * (ci P p t 0)) := by
  have hn : (V.r83 (tv t)).toNat < 2^6 := by rw [r83_nat]; omega
  have hh := r3_nat P h p hp
  rw [V.q19,V.r87,idx4 _ _ (or_nat _ _ 6 (by rw [hh]; omega) hn), hh, r83_nat]
  rfl

theorem load_q19 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    LoadOK e P (V.q19 (tv t) (BitVec.ofNat 32 p) P) 4 := by
  rw [addr_q19 P h p hp t]
  apply load_token P h l
  have := used_bound P p ha
  unfold ci
  omega

theorem val_r55 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    (V.r55 (tv t) (BitVec.ofNat 32 p) P).toNat = tok P (ci P p t 0) := by
  simp [V.r55, addr_q19 P h p hp t,tok]

theorem addr_q20 (P : Inputs) (h : PR e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) :
    V.q20 (tv t) (BitVec.ofNat 32 p) P = P.b64 4 + BitVec.ofNat 64 (4 * (ci P p t 1)) := by
  rw [V.q20,addr_q19 P h p hp t]
  exact addOffset4 _ (64 * pm P p + t.val / 8) 16

theorem load_q20 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    LoadOK e P (V.q20 (tv t) (BitVec.ofNat 32 p) P) 4 := by
  rw [addr_q20 P h p hp t]
  apply load_token P h l
  have := used_bound P p ha
  unfold ci
  omega

theorem val_r56 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    (V.r56 (tv t) (BitVec.ofNat 32 p) P).toNat = tok P (ci P p t 1) := by
  simp [V.r56, addr_q20 P h p hp t,tok]

theorem addr_q21 (P : Inputs) (h : PR e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) :
    V.q21 (tv t) (BitVec.ofNat 32 p) P = P.b64 4 + BitVec.ofNat 64 (4 * (ci P p t 2)) := by
  rw [V.q21,addr_q19 P h p hp t]
  exact addOffset4 _ (64 * pm P p + t.val / 8) 32

theorem load_q21 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    LoadOK e P (V.q21 (tv t) (BitVec.ofNat 32 p) P) 4 := by
  rw [addr_q21 P h p hp t]
  apply load_token P h l
  have := used_bound P p ha
  unfold ci
  omega

theorem val_r57 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    (V.r57 (tv t) (BitVec.ofNat 32 p) P).toNat = tok P (ci P p t 2) := by
  simp [V.r57, addr_q21 P h p hp t,tok]

theorem addr_q22 (P : Inputs) (h : PR e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) :
    V.q22 (tv t) (BitVec.ofNat 32 p) P = P.b64 4 + BitVec.ofNat 64 (4 * (ci P p t 3)) := by
  rw [V.q22,addr_q19 P h p hp t]
  exact addOffset4 _ (64 * pm P p + t.val / 8) 48

theorem load_q22 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    LoadOK e P (V.q22 (tv t) (BitVec.ofNat 32 p) P) 4 := by
  rw [addr_q22 P h p hp t]
  apply load_token P h l
  have := used_bound P p ha
  unfold ci
  omega

theorem val_r58 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    (V.r58 (tv t) (BitVec.ofNat 32 p) P).toNat = tok P (ci P p t 3) := by
  simp [V.r58, addr_q22 P h p hp t,tok]

end M
