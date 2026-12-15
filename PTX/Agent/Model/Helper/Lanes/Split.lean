import Agent.Model.Helper.Common.Frames

/-! One warp step of an instruction that is not collective is the same as the 32 steps of the lanes
in the order of the lanes (`step_split`). -/

namespace Model

theorem act_j_false {act : Fin 32 → Bool} {j : Fin 32} (hj : ∀ y, act y = true → y < j) :
    act j = false := by
  cases h : act j
  · rfl
  · exact absurd (hj j h) (Fin.lt_irrefl j)

theorem foldl_split_single {β : Type} (g : Fin 32 → β → β) (act : Fin 32 → Bool) (j : Fin 32)
    (hj : ∀ y, act y = true → y < j) (m0 : β) :
    (List.finRange 32).foldl (fun m y => if (act y || decide (y = j)) = true then g y m else m) m0 =
      (List.finRange 32).foldl (fun m y => if decide (y = j) = true then g y m else m)
        ((List.finRange 32).foldl (fun m y => if act y = true then g y m else m) m0) :=
  (foldl_split g act j hj m0).trans (foldl_single g j _).symm

theorem atomAddWarp_split (arith : Arith) (act : Fin 32 → Bool) (j : Fin 32)
    (hj : ∀ y, act y = true → y < j) (dst : Reg32) (addr : Addr 64) (src : Src32)
    (w : WarpState) (m : GlobalMem) :
    atomAddWarp arith (fun y => act y || decide (y = j)) dst addr src w m =
      atomAddWarp arith (fun y => decide (y = j)) dst addr src
        (atomAddWarp arith act dst addr src w m).1 (atomAddWarp arith act dst addr src w m).2 := by
  have hin := atomAddWarp_inactive arith act dst addr src w m j (act_j_false hj)
  unfold atomAddWarp at hin ⊢
  refine (foldl_split_single _ act j hj (w, m)).trans ?_
  congr 1
  funext acc lane
  by_cases h : lane = j
  · subst h; simp only [hin]
  · simp [h]

/-- the stores of the active lanes and of one more lane `j` (after all active lanes) are the stores
of the active lanes, then the stores of lane `j` (with the accesses of `j` in a state `s'` that has
the same accesses of `j`) -/
theorem stepStores_split (arith : Arith) (K : Instr) (act : Fin 32 → Bool) (j : Fin 32)
    (hj : ∀ y, act y = true → y < j) (s s' : State)
    (hacc : K.accesses arith s' j = K.accesses arith s j)
    (hs : s'.shared = (stepStores arith act K s).shared)
    (hg : s'.global = (stepStores arith act K s).global) :
    (stepStores arith (fun y => act y || decide (y = j)) K s).shared =
      (stepStores arith (fun y => decide (y = j)) K s').shared ∧
    (stepStores arith (fun y => act y || decide (y = j)) K s).global =
      (stepStores arith (fun y => decide (y = j)) K s').global := by
  have e1 : stepStores arith (fun y => act y || decide (y = j)) K s =
      applyStores arith (fun y => decide (y = j)) K s (stepStores arith act K s) :=
    foldl_split_single (fun lane m => (K.accesses arith s lane).foldl State.apply m) act j hj s
  have e2 : stepStores arith (fun y => decide (y = j)) K s' =
      applyStores arith (fun y => decide (y = j)) K s s' :=
    congrFun (applyStores_congr fun l hl => by rw [of_decide_eq_true hl]; exact hacc) s'
  rw [e1, e2]
  obtain ⟨h1, h2⟩ := applyStores_mem arith (fun y => decide (y = j)) K s hs hg
  exact ⟨h1.symm, h2.symm⟩

/-- a step with no active lane does not change the state -/
theorem stepActive_none_plain (arith : Arith) (I : Instr) (hpl : plain I = true) (s : State) :
    stepActive arith (fun _ => false) I s = s := by
  have hst : ∀ K, stepStores arith (fun _ => false) K s = s := fun K =>
    foldl_noop _ (fun lane m => (K.accesses arith s lane).foldl State.apply m) (fun _ => false)
      (fun _ _ => rfl) s
  cases I <;>
    first
    | (simp [plain] at hpl; done)
    | rfl
    | exact hst _
    | (simp only [stepActive, hst]
       apply state_ext <;> try rfl
       funext lane
       simp [onActive])
    | skip

theorem stepActive_none (arith : Arith) (instr : Instr) (s : State) :
    stepActive arith (fun _ => false) instr s = s := by
  rw [stepActive_unguard]
  have e : instr.lanes s.warp (fun _ => false) = fun _ => false := by
    funext y; rw [lanes_eq]; rfl
  rw [e]
  exact stepActive_none_plain arith instr.core (core_plain instr) s

/-- `step_split` for an instruction without guard -/
theorem step_split_plain (arith : Arith) (I : Instr) (hpl : plain I = true)
    (hnc : I.collective = false) (act : Fin 32 → Bool) (j : Fin 32)
    (hj : ∀ y, act y = true → y < j) (s : State) :
    stepActive arith (fun y => act y || decide (y = j)) I s =
      stepActive arith (fun y => decide (y = j)) I (stepActive arith act I s) := by
  have haj := act_j_false hj
  have hin := stepActive_inactive arith I act s j haj
  have hrest := fun L => stepStores_rest arith L I s
  have hsp := stepStores_split arith I act j hj s (stepActive arith act I s)
  have hr' := stepStores_rest arith (fun y => decide (y = j)) I (stepActive arith act I s)
  cases I <;>
    first
    | (simp [plain] at hpl; done)
    | (simp [Instr.collective] at hnc; done)
    | rfl
    | (simp only [stepActive]
       apply state_ext <;> try rfl
       funext lane
       by_cases h : lane = j
       · subst h
         simp [onActive, haj, Instr.loaded, Instr.accesses, State.load, State.read, startCopy,
           copySource]
       · simp [onActive, h])
    | (obtain ⟨h1, h2⟩ := hsp (by simp only [Instr.accesses, hin.1, hin.2]) rfl rfl
       obtain ⟨r1, r2, r3⟩ := hr'
       apply state_ext
       · exact (hrest _).1.trans ((hrest _).1.symm.trans r1.symm)
       · exact h1
       · exact h2
       · first
           | exact (hrest _).2.1.trans ((hrest _).2.1.symm.trans r2.symm)
           | (funext lane
              by_cases h : lane = j
              · subst h; simp [stepActive, onActive, haj]
              · simp [stepActive, onActive, h])
       · exact (hrest _).2.2.trans ((hrest _).2.2.symm.trans r3.symm))
    | skip
  case atom_global_gpu_acq_rel_add_noftz_f16x2 dst addr src =>
    simp only [stepActive]
    rw [atomAddWarp_split arith act j hj]

/-- the step of the active lanes and of one more lane `j` (after all active lanes) is the step
of the active lanes, then the step of lane `j` alone -/
theorem step_split (arith : Arith) (instr : Instr) (hnc : instr.core.collective = false)
    (act : Fin 32 → Bool) (j : Fin 32) (hj : ∀ y, act y = true → y < j) (s : State) :
    stepActive arith (fun y => act y || decide (y = j)) instr s =
      S1 arith j instr (stepActive arith act instr s) := by
  have haj := act_j_false hj
  have hwj : (stepActive arith act instr s).warp j = s.warp j :=
    (stepActive_inactive arith instr act s j haj).1
  unfold S1
  rw [stepActive_unguard arith instr (fun y => act y || decide (y = j)) s,
    stepActive_unguard arith instr (fun y => decide (y = j)) (stepActive arith act instr s)]
  have hX : stepActive arith act instr s =
      stepActive arith (fun y => act y && goL instr (s.warp y)) instr.core s := by
    rw [stepActive_unguard]
    congr 1
    funext y; rw [lanes_eq]
  cases hgo : goL instr (s.warp j)
  · have e1 : instr.lanes s.warp (fun y => act y || decide (y = j)) =
        fun y => act y && goL instr (s.warp y) := by
      funext y
      rw [lanes_eq]
      by_cases h : y = j
      · subst h; simp [haj, hgo]
      · simp [h]
    have e2 : instr.lanes (stepActive arith act instr s).warp (fun y => decide (y = j)) =
        fun _ => false := by
      funext y
      rw [lanes_eq]
      by_cases h : y = j
      · subst h; simp [hwj, hgo]
      · simp [h]
    rw [e1, e2, stepActive_none, hX]
  · have e1 : instr.lanes s.warp (fun y => act y || decide (y = j)) =
        fun y => (act y && goL instr (s.warp y)) || decide (y = j) := by
      funext y
      rw [lanes_eq]
      by_cases h : y = j
      · subst h; simp [hgo]
      · simp [h]
    have e2 : instr.lanes (stepActive arith act instr s).warp (fun y => decide (y = j)) =
        fun y => decide (y = j) := by
      funext y
      rw [lanes_eq]
      by_cases h : y = j
      · subst h; simp [hwj, hgo]
      · simp [h]
    rw [e1, e2, hX]
    exact step_split_plain arith instr.core (core_plain instr)
      hnc (fun y => act y && goL instr (s.warp y)) j
      (fun y hy => hj y (by simp at hy; exact hy.1)) s

end Model
