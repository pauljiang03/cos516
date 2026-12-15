import Agent.Model.Helper.Common.Warp

/-! Basic facts of `stepActive`: extensionality, guards (`plain`, `goL`, `stepActive_unguard`), folds over
the 32 lanes, lanes that are not active, the bytes that a lane reads (`RdS`, `RdG`). -/

namespace Model

/-! ### Extensionality -/

theorem state_ext {s t : State} (h1 : s.warp = t.warp) (h2 : s.shared = t.shared)
    (h3 : s.global = t.global) (h4 : s.async = t.async) (h5 : s.params = t.params) : s = t := by
  cases s; cases t; simp_all

theorem grid_ext {gx gy gz n : Nat} {s t : Grid gx gy gz n} (h1 : s.warp = t.warp)
    (h2 : s.async = t.async) (h3 : s.shared = t.shared) (h4 : s.global = t.global)
    (h5 : s.params = t.params) : s = t := by
  cases s; cases t; simp_all

theorem glc_ext {gx gy gz n : Nat} {s t : GridLaneConfig gx gy gz n} (h1 : s.grid = t.grid)
    (h2 : s.pos = t.pos) : s = t := by
  cases s; cases t; simp_all

theorem gc_ext {gx gy gz n : Nat} {s t : GridConfig gx gy gz n} (h1 : s.grid = t.grid)
    (h2 : s.pos = t.pos) : s = t := by
  cases s; cases t; simp_all

/-! ### Guards -/

/-- true if all guards of the instruction are true for the lane with registers `s` -/
def goL : Instr → LaneState → Bool
  | Instr.guard p I, s => s.pred p && goL I s
  | Instr.guard_not p I, s => !s.pred p && goL I s
  | _, _ => true

/-- true if the instruction is not a guard -/
def plain : Instr → Bool
  | Instr.guard _ _ => false
  | Instr.guard_not _ _ => false
  | _ => true

/-- true for the control instructions (without guard) -/
def isCtl : Instr → Bool
  | Instr.bra _ => true
  | Instr.bra_uni _ => true
  | Instr.ret => true
  | Instr.bar_sync _ => true
  | _ => false

theorem lanes_eq (instr : Instr) : ∀ (warp : WarpState) (act : Fin 32 → Bool) (l : Fin 32),
    instr.lanes warp act l = (act l && goL instr (warp l)) := by
  induction instr with
  | guard p I ih => intro warp act l; simp only [Instr.lanes, goL]; rw [ih]; simp [Bool.and_assoc]
  | guard_not p I ih => intro warp act l; simp only [Instr.lanes, goL]; rw [ih]; simp [Bool.and_assoc]
  | _ => intro warp act l; simp [Instr.lanes, goL]

theorem core_plain (instr : Instr) : plain instr.core = true := by
  induction instr with
  | guard p I ih => simpa [Instr.core] using ih
  | guard_not p I ih => simpa [Instr.core] using ih
  | _ => rfl

theorem stepActive_unguard (arith : Arith) (instr : Instr) : ∀ (act : Fin 32 → Bool) (s : State),
    stepActive arith act instr s = stepActive arith (instr.lanes s.warp act) instr.core s := by
  induction instr with
  | guard p I ih => intro act s; simp only [stepActive, Instr.lanes, Instr.core]; exact ih _ _
  | guard_not p I ih => intro act s; simp only [stepActive, Instr.lanes, Instr.core]; exact ih _ _
  | _ => intro act s; rfl

theorem stepActive_ctl (arith : Arith) {I : Instr} (h : isCtl I = true) (act : Fin 32 → Bool)
    (s : State) : stepActive arith act I s = s := by
  cases I <;> first | rfl | simp [isCtl] at h

/-! ### Folds over the lanes -/

theorem foldl_noop {α β : Type} (xs : List α) (g : α → β → β) (act : α → Bool)
    (h : ∀ y ∈ xs, act y = false) (m0 : β) :
    xs.foldl (fun m y => if act y = true then g y m else m) m0 = m0 := by
  induction xs generalizing m0 with
  | nil => rfl
  | cons y ys ih =>
    have hy := h y (by simp)
    simp only [List.foldl_cons, hy, Bool.false_eq_true, ite_false]
    exact ih (fun z hz => h z (by simp [hz])) m0

theorem foldl_congr_act {α β : Type} (xs : List α) (g : α → β → β) (act act' : α → Bool)
    (h : ∀ y ∈ xs, act y = act' y) (m0 : β) :
    xs.foldl (fun m y => if act y = true then g y m else m) m0 =
      xs.foldl (fun m y => if act' y = true then g y m else m) m0 := by
  induction xs generalizing m0 with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rw [h y (by simp)]
    exact ih (fun z hz => h z (by simp [hz])) _

/-- the fold over the lanes with one more lane `j`, when `j` is after all active lanes -/
theorem foldl_split {β : Type} (g : Fin 32 → β → β) (act : Fin 32 → Bool) (j : Fin 32)
    (hj : ∀ y, act y = true → y < j) (m0 : β) :
    (List.finRange 32).foldl (fun m y => if (act y || decide (y = j)) = true then g y m else m) m0 =
      g j ((List.finRange 32).foldl (fun m y => if act y = true then g y m else m) m0) := by
  obtain ⟨pre, post, hxs⟩ := List.append_of_mem (List.mem_finRange j)
  have hpw := List.pairwise_lt_finRange 32
  rw [hxs] at hpw ⊢
  rw [List.pairwise_append] at hpw
  obtain ⟨_, hpost, hpre⟩ := hpw
  have hpre' : ∀ y ∈ pre, y < j := fun y hy => hpre y hy j (by simp)
  have hpost' : ∀ y ∈ post, j < y := fun y hy => (List.pairwise_cons.1 hpost).1 y hy
  have hactj : act j = false := by
    cases h : act j
    · rfl
    · exact absurd (hj j h) (Fin.lt_irrefl j)
  simp only [List.foldl_append, List.foldl_cons]
  have e1 : pre.foldl (fun m y => if (act y || decide (y = j)) = true then g y m else m) m0 =
      pre.foldl (fun m y => if act y = true then g y m else m) m0 := by
    apply foldl_congr_act
    intro y hy
    have : y ≠ j := Fin.ne_of_lt (hpre' y hy)
    simp [this]
  rw [e1]
  have e2 : ∀ m, post.foldl (fun m y => if (act y || decide (y = j)) = true then g y m else m) m = m := by
    intro m
    apply foldl_noop
    intro y hy
    have h1 : y ≠ j := Fin.ne_of_gt (hpost' y hy)
    have h2 : act y = false := by
      cases h : act y
      · rfl
      · exact absurd (hj y h) (Fin.lt_asymm (hpost' y hy))
    simp [h1, h2]
  have e3 : ∀ m, post.foldl (fun m y => if act y = true then g y m else m) m = m := by
    intro m
    apply foldl_noop
    intro y hy
    cases h : act y
    · rfl
    · exact absurd (hj y h) (Fin.lt_asymm (hpost' y hy))
  rw [e2, e3]
  simp [hactj]

/-- the fold over the lanes when only lane `l` is active -/
theorem foldl_single {β : Type} (g : Fin 32 → β → β) (l : Fin 32) (m0 : β) :
    (List.finRange 32).foldl (fun m y => if decide (y = l) = true then g y m else m) m0 = g l m0 := by
  have h := foldl_split g (fun _ => false) l (by simp) m0
  simp only [Bool.false_or] at h
  rw [h, foldl_noop _ _ _ (by simp)]

/-! ### Frame facts of `stepActive` for all instructions -/

theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) (xs : List α)
    (h : ∀ b a, P b → P (f b a)) (b0 : β) (h0 : P b0) : P (xs.foldl f b0) := by
  induction xs generalizing b0 with
  | nil => exact h0
  | cons y ys ih => exact ih _ (h _ _ h0)

theorem atomAddWarp_inactive (arith : Arith) (act : Fin 32 → Bool) (dst : Reg32) (addr : Addr 64)
    (src : Src32) (before : WarpState) (mem : GlobalMem) (x : Fin 32) (hx : act x = false) :
    (atomAddWarp arith act dst addr src before mem).1 x = before x := by
  unfold atomAddWarp
  apply foldl_inv (fun acc : WarpState × GlobalMem => acc.1 x = before x)
  · intro acc y h
    by_cases hy : act y = true
    · have : x ≠ y := by intro e; rw [e, hy] at hx; cases hx
      simp [hy, this, h]
    · simp [hy, h]
  · rfl

theorem stepActive_inactive (arith : Arith) (instr : Instr) :
    ∀ (act : Fin 32 → Bool) (s : State) (x : Fin 32), act x = false →
      (stepActive arith act instr s).warp x = s.warp x ∧
      (stepActive arith act instr s).async x = s.async x := by
  induction instr with
  | guard p I ih => intro act s x hx; simp only [stepActive]; exact ih _ _ _ (by simp [hx])
  | guard_not p I ih => intro act s x hx; simp only [stepActive]; exact ih _ _ _ (by simp [hx])
  | atom_global_gpu_acq_rel_add_noftz_f16x2 dst addr src =>
    intro act s x hx
    simp only [stepActive]
    exact ⟨atomAddWarp_inactive arith act dst addr src s.warp s.global x hx, trivial⟩
  | _ =>
    intro act s x hx
    simp [stepActive, onActive, hx, (stepStores_rest arith _ _ s).1, (stepStores_rest arith _ _ s).2.1]

theorem stepActive_params (arith : Arith) (instr : Instr) :
    ∀ (act : Fin 32 → Bool) (s : State), (stepActive arith act instr s).params = s.params := by
  induction instr with
  | guard p I ih => intro act s; simp only [stepActive]; exact ih _ _
  | guard_not p I ih => intro act s; simp only [stepActive]; exact ih _ _
  | _ => intro act s; first | rfl | exact (stepStores_rest arith _ _ s).2.2

/-! ### The bytes that a lane reads, the step of one lane -/

/-- byte `a` of shared memory is in an access of the lane that is not a write -/
def RdS (arith : Arith) (I : Instr) (s : State) (l : Fin 32) (a : BitVec 32) : Prop :=
  ∃ acc, acc ∈ I.accesses arith s l ∧ acc.write = false ∧ acc.range.hasShared a

/-- byte `a` of global memory is in an access of the lane that is not a write -/
def RdG (arith : Arith) (I : Instr) (s : State) (l : Fin 32) (a : BitVec 64) : Prop :=
  ∃ acc, acc ∈ I.accesses arith s l ∧ acc.write = false ∧ acc.range.hasGlobal a

/-- the step of one lane -/
abbrev S1 (arith : Arith) (l : Fin 32) (I : Instr) (s : State) : State :=
  stepActive arith (fun y => decide (y = l)) I s

end Model
