import Agent.Moe2.Helper.RaceMeta
open RaceLib Instr
set_option autoImplicit false
namespace M
variable {e : Nat}
theorem div_ne (P : Inputs) (h : PR e P) (p : Nat) (_hp : p < gm P * gn P) :
    V.r48 P ≠ 0 ∧ V.r78 P ≠ 0 ∧ V.r35 P ≠ 0 := by
  refine ⟨?_,?_,?_⟩
  · intro z; have he := r48_nat P h; rw [z] at he
    have h0 : (0 : BitVec 32).toNat = 0 := rfl
    have := h.gn1; omega
  · intro z; have he := r78_nat P h; rw [z] at he
    have h0 : (0 : BitVec 32).toNat = 0 := rfl
    have := h.gm1; omega
  · intro z; have hh : 0 < (V.r35 P).toNat := h.n1; rw [z] at hh; cases hh

theorem p4_false (P : Inputs) (h : PR e P) : V.p4 P = false := by
  have hk := h.k; have hk1 := h.k1
  have hv : (V.r98 P).toNat = Kn P + 31 := BV.add_nat _ _ _ _ rfl rfl (by omega)
  unfold V.p4
  rw [BV.slt_nat _ _ _ 32 hv rfl hk (by decide),decide_eq_false (by omega)]

theorem v_r9 (P : Inputs) (h : PR e P) : (V.r9 P).toNat = nit P := by
  have hk := h.k
  have hv : (V.r98 P).toNat = Kn P + 31 := BV.add_nat _ _ _ _ rfl rfl (by omega)
  have hh : (V.r99 P).toNat = 0 := by
    change ((V.r98 P).sshiftRight 31).toNat = _
    rw [BV.sshr_nat _ 31 _ hv hk];omega
  have h2 : (V.r100 P).toNat = 0 := by
    change ((V.r99 P) >>> 27).toNat = _
    rw [BV.ushr_nat _ 27 _ hh]
  have h3 := BV.add_nat _ _ _ _ hv h2 (by omega)
  exact BV.sshr_nat _ 5 _ h3 (by omega)

theorem c333v (j : Nat) (hj : j < 2^32) : (c333 j).toNat = j := by
  simp [c333,Nat.mod_eq_of_lt hj]
theorem p14_iff (P : Inputs) (h : PR e P) (j : Nat) (hj : j < nit P) :
    V.Lp14 P (c333 j) = true ↔ j + 1 ≠ nit P := by
  have nb := nit_b P h
  show ((V.r9 P) != (V.Lr333 (c333 j))) = true ↔ _
  rw [n333, bne_iff_ne]
  constructor
  · intro hne e; apply hne; apply BitVec.eq_of_toNat_eq
    rw [v_r9 P h, c333v (j + 1) (by omega)]; omega
  · intro hne e; apply hne
    have x := congrArg BitVec.toNat e
    rw [v_r9 P h, c333v (j + 1) (by omega)] at x; omega

end M
theorem control_not_bra_next (p : PredReg) (t : Label) (w : WarpState)
    (h : (Instr.guard_not p (bra t)).control w = some Control.next) (l : Fin 32) :
    (!(w l).pred p) = false := by
  simp only [Instr.control, Instr.core, Instr.lanes, Bool.true_and] at h
  cases hx : agree (fun lane => !(w lane).pred p) with
  | none => rw [hx] at h; simp at h
  | some b =>
    cases b with
    | true => rw [hx] at h; simp at h
    | false => exact agree_false_all _ hx l

theorem control_not_bra_jump (p : PredReg) (t : Label) (w : WarpState) (t' : Label)
    (h : (Instr.guard_not p (bra t)).control w = some (Control.jump t')) (l : Fin 32) :
    (!(w l).pred p) = true ∧ t' = t := by
  simp only [Instr.control, Instr.core, Instr.lanes, Bool.true_and] at h
  cases hx : agree (fun lane => !(w lane).pred p) with
  | none => rw [hx] at h; simp at h
  | some b =>
    cases b with
    | false => rw [hx] at h; simp at h
    | true =>
      rw [hx] at h
      simp at h
      exact ⟨agree_true_all _ hx l, h.symm⟩
