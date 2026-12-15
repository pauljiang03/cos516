import Agent.Model.Helper.Lanes.Footprints

/-! Model part of the proof of `LanesAgree`: the state of one warp in the grid (`gget`, `gput`), normal
forms of `stepLane` and `warpStep`, and the footprint (`LFoot`, `StepOK`) of each real lane step. -/

namespace Model

variable {gx gy gz n : Nat}

/-! ### The state of one warp in the grid -/

/-- the state that warp `w` of block `k` sees -/
def gget (g : Grid gx gy gz n) (k : BlockId gx gy gz) (w : Fin n) : State := (g.view k).view w

/-- the grid with a new state of warp `w` of block `k` -/
def gput (g : Grid gx gy gz n) (k : BlockId gx gy gz) (w : Fin n) (s : State) : Grid gx gy gz n :=
  g.update k ((g.view k).update w s)

theorem gput_warp (g : Grid gx gy gz n) (k : BlockId gx gy gz) (w : Fin n) (s : State)
    (k' : BlockId gx gy gz) (w' : Fin n) :
    (gput g k w s).warp k' w' = if k' = k ∧ w' = w then s.warp else g.warp k' w' := by
  unfold gput Grid.update Block.update Grid.view
  by_cases hk : k' = k
  · by_cases hw : w' = w <;> simp [hk, hw]
  · simp [hk]

theorem gput_async (g : Grid gx gy gz n) (k : BlockId gx gy gz) (w : Fin n) (s : State)
    (k' : BlockId gx gy gz) (w' : Fin n) :
    (gput g k w s).async k' w' = if k' = k ∧ w' = w then s.async else g.async k' w' := by
  unfold gput Grid.update Block.update Grid.view
  by_cases hk : k' = k
  · by_cases hw : w' = w <;> simp [hk, hw]
  · simp [hk]

theorem gput_shared (g : Grid gx gy gz n) (k : BlockId gx gy gz) (w : Fin n) (s : State)
    (k' : BlockId gx gy gz) :
    (gput g k w s).shared k' = if k' = k then s.shared else g.shared k' := by
  unfold gput Grid.update Block.update Grid.view
  by_cases hk : k' = k <;> simp [hk]

theorem gput_global (g : Grid gx gy gz n) (k : BlockId gx gy gz) (w : Fin n) (s : State) :
    (gput g k w s).global = s.global := rfl

theorem gget_gput (g : Grid gx gy gz n) (k : BlockId gx gy gz) (w : Fin n) (s : State)
    (hp : s.params = g.params) : gget (gput g k w s) k w = s := by
  apply state_ext
  · show (gput g k w s).warp k w = s.warp
    rw [gput_warp]; simp
  · show (gput g k w s).shared k = s.shared
    rw [gput_shared]; simp
  · rfl
  · show (gput g k w s).async k w = s.async
    rw [gput_async]; simp
  · exact hp.symm

theorem gput_gput (g : Grid gx gy gz n) (k : BlockId gx gy gz) (w : Fin n) (s s' : State) :
    gput (gput g k w s) k w s' = gput g k w s' := by
  apply grid_ext
  · funext k' w'
    rw [gput_warp, gput_warp, gput_warp]
    by_cases h : k' = k ∧ w' = w <;> simp [h]
  · funext k' w'
    rw [gput_async, gput_async, gput_async]
    by_cases h : k' = k ∧ w' = w <;> simp [h]
  · funext k'
    rw [gput_shared, gput_shared, gput_shared]
    by_cases h : k' = k <;> simp [h]
  · rfl
  · rfl

theorem gput_gget (g : Grid gx gy gz n) (k : BlockId gx gy gz) (w : Fin n) :
    gput g k w (gget g k w) = g := by
  apply grid_ext
  · funext k' w'
    rw [gput_warp]
    by_cases h : k' = k ∧ w' = w
    · obtain ⟨rfl, rfl⟩ := h; simp [gget, Block.view, Grid.view]
    · simp [h]
  · funext k' w'
    rw [gput_async]
    by_cases h : k' = k ∧ w' = w
    · obtain ⟨rfl, rfl⟩ := h; simp [gget, Block.view, Grid.view]
    · simp [h]
  · funext k'
    rw [gput_shared]
    by_cases h : k' = k
    · subst h; simp [gget, Block.view, Grid.view]
    · simp [h]
  · rfl
  · rfl

/-- new position for one lane -/
def setPos1 (pos : BlockId gx gy gz → Fin n → Fin 32 → Pos) (k : BlockId gx gy gz) (w : Fin n)
    (l : Fin 32) (p : Pos) : BlockId gx gy gz → Fin n → Fin 32 → Pos :=
  fun k' w' l' => if k' = k ∧ w' = w ∧ l' = l then p else pos k' w' l'

/-- new position for all lanes of one warp -/
def setPosW (pos : BlockId gx gy gz → Fin n → Fin 32 → Pos) (k : BlockId gx gy gz) (w : Fin n)
    (p : Pos) : BlockId gx gy gz → Fin n → Fin 32 → Pos :=
  fun k' w' l' => if k' = k ∧ w' = w then p else pos k' w' l'

/-! ### Guards and the step of one lane -/

theorem S1_go (arith : Arith) (instr : Instr) (l : Fin 32) (s : State)
    (hgo : goL instr (s.warp l) = true) : S1 arith l instr s = S1 arith l instr.core s := by
  unfold S1
  rw [stepActive_unguard]
  congr 1
  funext y
  rw [lanes_eq]
  by_cases h : y = l
  · subst h; simp [hgo]
  · simp [h]

theorem S1_nogo (arith : Arith) (instr : Instr) (l : Fin 32) (s : State)
    (hgo : goL instr (s.warp l) = false) : S1 arith l instr s = s := by
  unfold S1
  rw [stepActive_unguard]
  have : instr.lanes s.warp (fun y => decide (y = l)) = fun _ => false := by
    funext y
    rw [lanes_eq]
    by_cases h : y = l
    · subst h; simp [hgo]
    · simp [h]
  rw [this]
  exact stepActive_none arith _ s

theorem step_ctl (arith : Arith) (instr : Instr) (h : isCtl instr.core = true)
    (act : Fin 32 → Bool) (s : State) : stepActive arith act instr s = s := by
  rw [stepActive_unguard]
  exact stepActive_ctl arith h _ s

/-- a store access is a write access -/
theorem store_write {acc : Access} (h : acc.kind = AccessKind.store) : acc.write = true := by
  unfold Access.write
  rw [h]

/-- footprint of the step of one lane, with guards -/
theorem foot_guard (arith : Arith) (instr : Instr) (hnc : instr.core.collective = false)
    (l : Fin 32) (s s' : State)
    (hw : s'.warp l = s.warp l) (ha : s'.async l = s.async l) (hp : s'.params = s.params)
    (hrs : goL instr (s.warp l) = true → ∀ a, RdS arith instr.core s l a →
      s'.shared a = s.shared a)
    (hrg : goL instr (s.warp l) = true → ∀ a, RdG arith instr.core s l a →
      s'.global a = s.global a) :
    (S1 arith l instr s').warp l = (S1 arith l instr s).warp l ∧
    (S1 arith l instr s').async l = (S1 arith l instr s).async l ∧
    (∀ a, ((goL instr (s.warp l) = true ∧ WrS arith instr.core s l a) →
            (S1 arith l instr s').shared a = (S1 arith l instr s).shared a) ∧
          (¬ (goL instr (s.warp l) = true ∧ WrS arith instr.core s l a) →
            (S1 arith l instr s').shared a = s'.shared a)) ∧
    (∀ a, ((goL instr (s.warp l) = true ∧ WrG arith instr.core s l a) →
            (S1 arith l instr s').global a = (S1 arith l instr s).global a) ∧
          (¬ (goL instr (s.warp l) = true ∧ WrG arith instr.core s l a) →
            (S1 arith l instr s').global a = s'.global a)) := by
  cases hgo : goL instr (s.warp l)
  · rw [S1_nogo arith instr l s hgo, S1_nogo arith instr l s' (by rw [hw]; exact hgo)]
    refine ⟨hw, ha, fun a => ⟨fun h => ?_, fun _ => rfl⟩, fun a => ⟨fun h => ?_, fun _ => rfl⟩⟩
    · exact absurd h.1 (by simp)
    · exact absurd h.1 (by simp)
  · rw [S1_go arith instr l s hgo, S1_go arith instr l s' (by rw [hw]; exact hgo)]
    have hl : decide (l = l) = true := decide_eq_true rfl
    obtain ⟨f1, f3, f4⟩ := core_step arith (fun y => decide (y = l)) instr.core (core_plain instr)
      s s' (fun y hy => by rw [of_decide_eq_true hy]; exact ⟨hw.symm, ha.symm⟩)
      (fun h => by rw [hnc] at h; cases h) hp.symm
      (fun y hy a hr => by rw [of_decide_eq_true hy] at hr; exact (hrs hgo a hr).symm)
      (fun y hy a hr => by rw [of_decide_eq_true hy] at hr; exact (hrg hgo a hr).symm)
    refine ⟨(f1 l hl).1.symm, (f1 l hl).2.symm, fun a => ⟨fun h => ((f3 a).1 ⟨l, hl, h.2⟩).symm,
      fun h => ((f3 a).2 (fun ⟨y, hy, hwr⟩ => h ⟨rfl, of_decide_eq_true hy ▸ hwr⟩)).2⟩,
      fun a => ⟨fun h => ((f4 a).1 ⟨l, hl, h.2⟩).symm,
      fun h => ((f4 a).2 (fun ⟨y, hy, hwr⟩ => h ⟨rfl, of_decide_eq_true hy ▸ hwr⟩)).2⟩⟩

/-! ### Control -/

theorem agree_true {act : Fin 32 → Bool} (h : agree act = some true) (j : Fin 32) :
    act j = true := by
  unfold agree at h
  split at h
  · rename_i h1
    exact List.all_eq_true.1 h1 j (List.mem_finRange j)
  · split at h <;> simp at h

theorem agree_false {act : Fin 32 → Bool} (h : agree act = some false) (j : Fin 32) :
    act j = false := by
  unfold agree at h
  split at h
  · simp at h
  · split at h
    · rename_i h1
      have := List.all_eq_true.1 h1 j (List.mem_finRange j)
      simpa using this
    · simp at h

/-- position of a lane after its step (instruction without guard `core`, `go` is true if the
guards of the lane are true) -/
def npos (kernel : List Instr) (core : Instr) (pc : Nat) (go : Bool) : Option Pos :=
  match core with
  | Instr.bra target =>
      if go then (findLabel kernel target).map fun pc' => { pc := pc', status := Status.running }
      else some { pc := pc + 1, status := Status.running }
  | Instr.bra_uni target =>
      if go then (findLabel kernel target).map fun pc' => { pc := pc', status := Status.running }
      else some { pc := pc + 1, status := Status.running }
  | Instr.ret =>
      some (if go then { pc := pc, status := Status.done } else { pc := pc + 1, status := Status.running })
  | Instr.bar_sync _ =>
      some (if go then { pc := pc, status := Status.waiting }
        else { pc := pc + 1, status := Status.running })
  | _ => some { pc := pc + 1, status := Status.running }

/-- position of a warp after its step with control `c` -/
def ctlPos (kernel : List Instr) (pc : Nat) : Control → Option Pos
  | Control.next => some { pc := pc + 1, status := Status.running }
  | Control.jump target =>
      (findLabel kernel target).map fun pc' => { pc := pc', status := Status.running }
  | Control.stop => some { pc := pc, status := Status.done }
  | Control.sync => some { pc := pc, status := Status.waiting }

theorem lanes_all (instr : Instr) (warp : WarpState) (j : Fin 32) :
    instr.lanes warp (fun _ => true) j = goL instr (warp j) := by
  rw [lanes_eq]; simp

/-- if the warp has a control, each lane goes to the position of the warp -/
theorem npos_of_control (kernel : List Instr) (instr : Instr)
    (hnc : instr.core.collective = false) (warp : WarpState) (pc : Nat) (c : Control)
    (hc : instr.control warp = some c) (j : Fin 32) :
    npos kernel instr.core pc (goL instr (warp j)) = ctlPos kernel pc c := by
  have hl := lanes_all instr warp
  unfold Instr.control at hc
  generalize instr.core = core at hc hnc
  cases core with
  | bra t =>
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hc
    cases g
    · have := agree_false hg j; rw [hl] at this; simp [npos, ctlPos, this]
    · have := agree_true hg j; rw [hl] at this; simp [npos, ctlPos, this]
  | bra_uni t =>
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hc
    cases g
    · have := agree_false hg j; rw [hl] at this; simp [npos, ctlPos, this]
    · have := agree_true hg j; rw [hl] at this; simp [npos, ctlPos, this]
  | ret =>
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hc
    cases g
    · have := agree_false hg j; rw [hl] at this; simp [npos, ctlPos, this]
    · have := agree_true hg j; rw [hl] at this; simp [npos, ctlPos, this]
  | bar_sync b =>
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hc
    cases g
    · have := agree_false hg j; rw [hl] at this; simp [npos, ctlPos, this]
    · have := agree_true hg j; rw [hl] at this; simp [npos, ctlPos, this]
  | _ =>
    first
    | (simp [Instr.collective] at hnc; done)
    | (simp only [Option.some.injEq] at hc; subst hc; rfl)

/-- a control that is not `next` comes from a control instruction -/
theorem control_ctl (instr : Instr) (warp : WarpState) (c : Control)
    (hc : instr.control warp = some c) : c = Control.next ∨ isCtl instr.core = true := by
  unfold Instr.control at hc
  generalize instr.core = core at hc
  cases core with
  | bra t => exact Or.inr rfl
  | bra_uni t => exact Or.inr rfl
  | ret => exact Or.inr rfl
  | bar_sync b => exact Or.inr rfl
  | mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hc; exact Or.inl rfl
  | ldmatrix_sync_aligned_m8n8_x4_shared_b16 d a =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hc; exact Or.inl rfl
  | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 d a =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hc; exact Or.inl rfl
  | shfl_sync_bfly_b32 d a b c' m =>
    left
    simp only at hc
    split at hc
    · split at hc
      · simp only [Option.some.injEq] at hc; exact hc.symm
      · cases hc
    · simp only [Option.some.injEq] at hc; exact hc.symm
    · cases hc
  | _ => simp only [Option.some.injEq] at hc; exact Or.inl hc.symm

theorem ctl_not_coll {I : Instr} (h : isCtl I = true) : I.collective = false := by
  cases I <;> first | rfl | simp [isCtl] at h

theorem control_coll (instr : Instr) (warp : WarpState) (c : Control)
    (hc : instr.control warp = some c) (hcl : instr.core.collective = true) : c = Control.next := by
  rcases control_ctl instr warp c hc with h | h
  · exact h
  · rw [ctl_not_coll h] at hcl; cases hcl

/-- normal form of a warp step that is possible -/
theorem warpStep_some {arith : Arith} {kernel : List Instr} {pc : Nat} {s : State}
    {r : Pos × State} (h : warpStep arith kernel pc s = some r) :
    ∃ instr c, kernel[pc]? = some instr ∧ instr.control s.warp = some c ∧
      ctlPos kernel pc c = some r.1 ∧ r.2 = step arith instr s := by
  unfold warpStep at h
  split at h
  · cases h
  · rename_i instr hk
    have hstep : ∀ c, instr.control s.warp = some c → c ≠ Control.next →
        step arith instr s = s := by
      intro c hc hne
      rcases control_ctl instr s.warp c hc with h1 | h1
      · exact absurd h1 hne
      · exact step_ctl arith instr h1 _ s
    split at h
    · cases h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      exact ⟨instr, _, hk, hc, rfl, (hstep _ hc (by simp)).symm⟩
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      exact ⟨instr, _, hk, hc, rfl, (hstep _ hc (by simp)).symm⟩
    · rename_i target hc
      obtain ⟨pc', hpc, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ⟨instr, _, hk, hc, ?_, (hstep _ hc (by simp)).symm⟩
      simp [ctlPos, hpc]
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      exact ⟨instr, _, hk, hc, rfl, rfl⟩

/-! ### Normal form of the step of a lane -/

/-- the step of a lane that runs at an instruction that is not collective -/
theorem stepLane_nf (arith : Arith) (kernel : List Instr) (w : Fin n) (l : Fin 32)
    (c : LaneConfig n) (instr : Instr) (hrun : (c.pos w l).status = Status.running)
    (hins : kernel[(c.pos w l).pc]? = some instr) (hnc : instr.core.collective = false) :
    stepLane arith kernel w l c =
      (npos kernel instr.core (c.pos w l).pc (goL instr (c.block.warp w l))).map fun p =>
        c.setLane w l p (S1 arith l instr (c.block.view w)) := by
  have hl : instr.lanes (c.block.view w).warp (fun _ => true) l = goL instr (c.block.warp w l) :=
    lanes_all instr _ l
  have hS : ∀ (hct : isCtl instr.core = true),
      S1 arith l instr (c.block.view w) = c.block.view w := fun hct => step_ctl arith instr hct _ _
  unfold stepLane
  simp only [hrun, hins, hnc, hl]
  generalize hcore : instr.core = core at hS
  cases core with
  | bra t =>
    simp only [npos]
    rw [hS rfl]
    cases goL instr (c.block.warp w l) <;> simp [Option.map_map, Function.comp_def]
  | bra_uni t =>
    simp only [npos]
    rw [hS rfl]
    cases goL instr (c.block.warp w l) <;> simp [Option.map_map, Function.comp_def]
  | ret =>
    simp only [npos]
    rw [hS rfl]
    simp
  | bar_sync b =>
    simp only [npos]
    rw [hS rfl]
    simp
  | _ => simp [npos, S1]

/-- the step of a lane at a collective instruction does not depend on the lane -/
theorem stepLane_coll_eq (arith : Arith) (kernel : List Instr) (w : Fin n) (l l' : Fin 32)
    (c : LaneConfig n) (instr : Instr) (hpos : c.pos w l' = c.pos w l)
    (hins : kernel[(c.pos w l).pc]? = some instr) (hcl : instr.core.collective = true) :
    stepLane arith kernel w l' c = stepLane arith kernel w l c := by
  unfold stepLane
  rw [hpos]
  cases (c.pos w l).status <;> simp [hins, hcl]

theorem together_true (c : LaneConfig n) (w : Fin n) (pc : Nat)
    (h : ∀ x, (c.pos w x).status = Status.running ∧ (c.pos w x).pc = pc) :
    c.together w pc = true := by
  unfold LaneConfig.together
  rw [List.all_eq_true]
  intro x _
  simpa using h x

theorem together_all (c : LaneConfig n) (w : Fin n) (pc : Nat) (h : c.together w pc = true)
    (x : Fin 32) : (c.pos w x).status = Status.running ∧ (c.pos w x).pc = pc := by
  unfold LaneConfig.together at h
  rw [List.all_eq_true] at h
  simpa using h x (List.mem_finRange x)

/-- the grid step of a lane that runs at an instruction that is not collective -/
theorem rawStep_single (arith : Arith) (kernel : List Instr) (h : GLC gx gy gz n)
    (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32) (instr : Instr)
    (hrun : (h.pos k w l).status = Status.running)
    (hins : kernel[(h.pos k w l).pc]? = some instr) (hnc : instr.core.collective = false) :
    rawStep arith kernel k w l h =
      (npos kernel instr.core (h.pos k w l).pc (goL instr (h.grid.warp k w l))).map fun p =>
        { grid := gput h.grid k w (S1 arith l instr (gget h.grid k w)),
          pos := setPos1 h.pos k w l p } := by
  unfold rawStep
  rw [stepLane_nf arith kernel w l (h.view k) instr hrun hins hnc, Option.map_map]
  congr 1
  funext p
  apply glc_ext
  · rfl
  · funext k' w' l'
    simp only [Function.comp, GridLaneConfig.setBlock, LaneConfig.setLane, GridLaneConfig.view,
      setPos1]
    by_cases hk : k' = k
    · subst hk; simp
    · simp [hk]

/-- the grid step of a lane at a collective instruction when all lanes of the warp are there -/
theorem rawStep_coll (arith : Arith) (kernel : List Instr) (h : GLC gx gy gz n)
    (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32) (instr : Instr)
    (hrun : (h.pos k w l).status = Status.running)
    (hins : kernel[(h.pos k w l).pc]? = some instr) (hcl : instr.core.collective = true)
    (hall : ∀ x, h.pos k w x = h.pos k w l) :
    rawStep arith kernel k w l h =
      (instr.control (h.grid.warp k w)).map fun _ =>
        { grid := gput h.grid k w (step arith instr (gget h.grid k w)),
          pos := setPosW h.pos k w { pc := (h.pos k w l).pc + 1, status := Status.running } } := by
  have htog : (h.view k).together w (h.pos k w l).pc = true := by
    apply together_true
    intro x
    show (h.pos k w x).status = _ ∧ (h.pos k w x).pc = _
    rw [hall x]
    exact ⟨hrun, rfl⟩
  have hrun' : ((h.view k).pos w l).status = Status.running := hrun
  have hpc : ((h.view k).pos w l).pc = (h.pos k w l).pc := rfl
  unfold rawStep stepLane
  simp only [hrun', hins, hpc]
  simp only [hcl, htog, ↓reduceIte]
  unfold warpStep
  simp only [hins]
  have hw : ((h.view k).block.view w).warp = h.grid.warp k w := rfl
  rw [hw]
  cases hctl : instr.control (h.grid.warp k w) with
  | none => rfl
  | some c =>
    have := control_coll instr _ c hctl hcl
    subst this
    simp only [Option.map_some]
    congr 1
    apply glc_ext
    · rfl
    · funext k' w' l'
      simp only [GridLaneConfig.setBlock, LaneConfig.setWarp, GridLaneConfig.view, setPosW]
      by_cases hk : k' = k
      · subst hk; simp
      · simp [hk]

/-! ### Footprints of real steps -/

/-- footprint of the step of one lane -/
def footS (arith : Arith) (instr : Instr) (h : GLC gx gy gz n) (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32) :
    Foot gx gy gz n where
  L := fun k' w' l' => k' = k ∧ w' = w ∧ l' = l
  Rs := fun k' a => k' = k ∧ goL instr (h.grid.warp k w l) = true ∧
    RdS arith instr.core (gget h.grid k w) l a
  Ws := fun k' a => k' = k ∧ goL instr (h.grid.warp k w l) = true ∧
    WrS arith instr.core (gget h.grid k w) l a
  Rg := fun a => goL instr (h.grid.warp k w l) = true ∧
    RdG arith instr.core (gget h.grid k w) l a
  Wg := fun a => goL instr (h.grid.warp k w l) = true ∧
    WrG arith instr.core (gget h.grid k w) l a

theorem lfoot_single (arith : Arith) (kernel : List Instr) (h : GLC gx gy gz n)
    (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32) (instr : Instr) (p : Pos)
    (hrun : (h.pos k w l).status = Status.running)
    (hins : kernel[(h.pos k w l).pc]? = some instr) (hnc : instr.core.collective = false)
    (hp : npos kernel instr.core (h.pos k w l).pc (goL instr (h.grid.warp k w l)) = some p) :
    LFoot (rawStep arith kernel k w l) (footS arith instr h k w l) h
      { grid := gput h.grid k w (S1 arith l instr (gget h.grid k w)),
        pos := setPos1 h.pos k w l p } := by
  constructor
  · rw [rawStep_single arith kernel h k w l instr hrun hins hnc, hp]; rfl
  · rintro h' ⟨ap, al, ars, arg⟩
    obtain ⟨e1, e2, e3⟩ := al k w l ⟨rfl, rfl, rfl⟩
    refine ⟨{ grid := gput h'.grid k w (S1 arith l instr (gget h'.grid k w)),
              pos := setPos1 h'.pos k w l p }, ?_, ?_⟩
    · rw [rawStep_single arith kernel h' k w l instr (by rw [e1]; exact hrun)
        (by rw [e1]; exact hins) hnc, e1, e2, hp]
      rfl
    · obtain ⟨f1, f2, f3, f4⟩ := foot_guard arith instr hnc l (gget h.grid k w)
        (gget h'.grid k w) e2 e3 ap (fun hgo a hr => ars k a ⟨rfl, hgo, hr⟩)
        (fun hgo a hr => arg a ⟨hgo, hr⟩)
      refine ⟨rfl, fun k' w' l' => ⟨?_, ?_⟩, fun k' a => ⟨?_, ?_⟩, fun a => ⟨?_, ?_⟩⟩
      · rintro ⟨rfl, rfl, rfl⟩
        refine ⟨by simp [setPos1], ?_, ?_⟩
        · show (gput _ _ _ _).warp k' w' l' = (gput _ _ _ _).warp k' w' l'
          rw [gput_warp, gput_warp]; simpa using f1
        · show (gput _ _ _ _).async k' w' l' = (gput _ _ _ _).async k' w' l'
          rw [gput_async, gput_async]; simpa using f2
      · intro hL
        have hL' : ¬ (k' = k ∧ w' = w ∧ l' = l) := hL
        refine ⟨by simp [setPos1, hL'], ?_, ?_⟩
        · show (gput _ _ _ _).warp k' w' l' = _
          rw [gput_warp]
          by_cases hkw : k' = k ∧ w' = w
          · obtain ⟨rfl, rfl⟩ := hkw
            have hne : l' ≠ l := fun e => hL' ⟨rfl, rfl, e⟩
            simp only [and_self, ↓reduceIte]
            exact (stepActive_inactive arith instr _ _ l' (by simp [hne])).1
          · simp [hkw]
        · show (gput _ _ _ _).async k' w' l' = _
          rw [gput_async]
          by_cases hkw : k' = k ∧ w' = w
          · obtain ⟨rfl, rfl⟩ := hkw
            have hne : l' ≠ l := fun e => hL' ⟨rfl, rfl, e⟩
            simp only [and_self, ↓reduceIte]
            exact (stepActive_inactive arith instr _ _ l' (by simp [hne])).2
          · simp [hkw]
      · rintro ⟨rfl, hgo, hw⟩
        show (gput _ _ _ _).shared k' a = (gput _ _ _ _).shared k' a
        rw [gput_shared, gput_shared]
        simpa using (f3 a).1 ⟨hgo, hw⟩
      · intro hW
        show (gput _ _ _ _).shared k' a = _
        rw [gput_shared]
        by_cases hk : k' = k
        · subst hk
          simp only [↓reduceIte]
          exact (f3 a).2 (fun hh => hW ⟨rfl, hh.1, hh.2⟩)
        · simp [hk]
      · rintro ⟨hgo, hw⟩
        exact (f4 a).1 ⟨hgo, hw⟩
      · intro hW
        exact (f4 a).2 hW

/-- an access of a collective instruction is a read of shared memory -/
theorem coll_access {arith : Arith} {I : Instr} (hc : I.collective = true) {s : State}
    {x : Fin 32} {acc : Access} (h : acc ∈ I.accesses arith s x) :
    acc.write = false ∧ ∀ a, ¬ acc.range.hasGlobal a := by
  cases I <;>
    first
    | (simp [Instr.collective] at hc; done)
    | (simp [Instr.accesses] at h; done)
    | skip
  all_goals
    simp only [Instr.accesses, ldmatrixAccesses, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    exact ⟨rfl, fun _ h => h⟩

/-- footprint of the step of the lanes `act` at a collective instruction: the step changes only
the registers and the copies, and it reads only the bytes of `RdS` -/
theorem foot_coll (arith : Arith) (I : Instr) (hpl : plain I = true) (hc : I.collective = true)
    (act : Fin 32 → Bool) (s s' : State) (hw : s'.warp = s.warp) (ha : s'.async = s.async)
    (hp : s'.params = s.params)
    (hrs : ∀ x, act x = true → ∀ a, RdS arith I s x a → s'.shared a = s.shared a) :
    (stepActive arith act I s').warp = (stepActive arith act I s).warp ∧
    (stepActive arith act I s').async = (stepActive arith act I s).async ∧
    (stepActive arith act I s').shared = s'.shared ∧
    (stepActive arith act I s').global = s'.global := by
  obtain ⟨f1, f3, f4⟩ := core_step arith act I hpl s s'
    (fun y _ => ⟨(congrFun hw y).symm, (congrFun ha y).symm⟩) (fun _ => hw.symm) hp.symm
    (fun y hy a hr => (hrs y hy a hr).symm)
    (fun y _ a ⟨acc, hacc, _, hg⟩ => ((coll_access hc hacc).2 a hg).elim)
  have hnw : ∀ y acc, acc ∈ I.accesses arith s y → acc.kind ≠ AccessKind.store := by
    intro y acc hacc hk
    have h1 := (coll_access hc hacc).1
    rw [store_write hk] at h1
    cases h1
  have hreg : ∀ y, (stepActive arith act I s').warp y = (stepActive arith act I s).warp y ∧
      (stepActive arith act I s').async y = (stepActive arith act I s).async y := by
    intro y
    cases hy : act y
    · obtain ⟨i1, i2⟩ := stepActive_inactive arith I act s y hy
      obtain ⟨j1, j2⟩ := stepActive_inactive arith I act s' y hy
      exact ⟨by rw [i1, j1, hw], by rw [i2, j2, ha]⟩
    · exact ⟨(f1 y hy).1.symm, (f1 y hy).2.symm⟩
  exact ⟨funext fun y => (hreg y).1, funext fun y => (hreg y).2,
    funext fun a => ((f3 a).2 (fun ⟨y, _, acc, hacc, hk, _⟩ => hnw y acc hacc hk)).2,
    funext fun a => ((f4 a).2 (fun ⟨y, _, acc, hacc, hk, _⟩ => hnw y acc hacc hk)).2⟩

/-- footprint of the step of a collective instruction -/
def footC (arith : Arith) (instr : Instr) (h : GLC gx gy gz n) (k : BlockId gx gy gz) (w : Fin n) :
    Foot gx gy gz n where
  L := fun k' w' _ => k' = k ∧ w' = w
  Rs := fun k' a => k' = k ∧ ∃ x, goL instr (h.grid.warp k w x) = true ∧
    RdS arith instr.core (gget h.grid k w) x a
  Ws := fun _ _ => False
  Rg := fun _ => False
  Wg := fun _ => False

theorem step_goL (arith : Arith) (instr : Instr) (s : State) :
    step arith instr s = stepActive arith (fun x => goL instr (s.warp x)) instr.core s := by
  unfold step
  rw [stepActive_unguard]
  congr 1
  funext x
  exact lanes_all instr s.warp x

theorem lfoot_coll (arith : Arith) (kernel : List Instr) (h : GLC gx gy gz n)
    (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32) (instr : Instr) (c : Control)
    (hrun : (h.pos k w l).status = Status.running)
    (hins : kernel[(h.pos k w l).pc]? = some instr) (hcl : instr.core.collective = true)
    (hall : ∀ x, h.pos k w x = h.pos k w l)
    (hctl : instr.control (h.grid.warp k w) = some c) :
    LFoot (rawStep arith kernel k w l) (footC arith instr h k w) h
      { grid := gput h.grid k w (step arith instr (gget h.grid k w)),
        pos := setPosW h.pos k w { pc := (h.pos k w l).pc + 1, status := Status.running } } := by
  constructor
  · rw [rawStep_coll arith kernel h k w l instr hrun hins hcl hall, hctl]; rfl
  · rintro h' ⟨ap, al, ars, arg⟩
    have epos : ∀ x, h'.pos k w x = h.pos k w x := fun x => (al k w x ⟨rfl, rfl⟩).1
    have ewarp : h'.grid.warp k w = h.grid.warp k w := by
      funext x; exact (al k w x ⟨rfl, rfl⟩).2.1
    have easync : h'.grid.async k w = h.grid.async k w := by
      funext x; exact (al k w x ⟨rfl, rfl⟩).2.2
    refine ⟨{ grid := gput h'.grid k w (step arith instr (gget h'.grid k w)),
              pos := setPosW h'.pos k w { pc := (h.pos k w l).pc + 1, status := Status.running } },
      ?_, ?_⟩
    · rw [rawStep_coll arith kernel h' k w l instr (by rw [epos]; exact hrun)
        (by rw [epos]; exact hins) hcl (fun x => by rw [epos, epos]; exact hall x), ewarp, hctl,
        epos]
      rfl
    · have hw : (gget h'.grid k w).warp = (gget h.grid k w).warp := ewarp
      have hrd : ∀ x, goL instr ((gget h.grid k w).warp x) = true → ∀ a,
          RdS arith instr.core (gget h.grid k w) x a →
          (gget h'.grid k w).shared a = (gget h.grid k w).shared a :=
        fun x hx a hr => ars k a ⟨rfl, x, hx, hr⟩
      obtain ⟨f1, f2, f3, f4⟩ := foot_coll arith instr.core (core_plain instr) hcl
        (fun x => goL instr ((gget h.grid k w).warp x)) (gget h.grid k w) (gget h'.grid k w) hw
        easync ap hrd
      have s1 : step arith instr (gget h.grid k w) =
          stepActive arith (fun x => goL instr ((gget h.grid k w).warp x)) instr.core
            (gget h.grid k w) := step_goL arith instr _
      have s2 : step arith instr (gget h'.grid k w) =
          stepActive arith (fun x => goL instr ((gget h.grid k w).warp x)) instr.core
            (gget h'.grid k w) := by
        rw [step_goL, hw]
      refine ⟨rfl, fun k' w' l' => ⟨?_, ?_⟩, fun k' a => ⟨fun hF => hF.elim, fun _ => ?_⟩,
        fun a => ⟨fun hF => hF.elim, fun _ => ?_⟩⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨by simp [setPosW], ?_, ?_⟩
        · show (gput _ _ _ _).warp k' w' l' = (gput _ _ _ _).warp k' w' l'
          rw [gput_warp, gput_warp, s1, s2]; simp [f1]
        · show (gput _ _ _ _).async k' w' l' = (gput _ _ _ _).async k' w' l'
          rw [gput_async, gput_async, s1, s2]
          simp only [and_self, ↓reduceIte]
          rw [f2]
      · intro hL
        have hL' : ¬ (k' = k ∧ w' = w) := hL
        refine ⟨by simp [setPosW, hL'], ?_, ?_⟩
        · show (gput _ _ _ _).warp k' w' l' = _
          rw [gput_warp]; simp [hL']
        · show (gput _ _ _ _).async k' w' l' = _
          rw [gput_async]; simp [hL']
      · show (gput _ _ _ _).shared k' a = _
        rw [gput_shared]
        by_cases hk : k' = k
        · subst hk
          simp only [↓reduceIte]
          rw [s2, f3]; rfl
        · simp [hk]
      · show (step arith instr (gget h'.grid k w)).global a = _
        rw [s2, f4]; rfl

/-! ### Steps of catch-up runs -/

variable {arith : Arith} {kernel : List Instr} {log : BlockId gx gy gz → List (Event n)}

/-- a real step of one lane is a step of a catch-up run, if its accesses are in the log -/
theorem stepOK_single (h : GLC gx gy gz n) (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32)
    (instr : Instr) (p : Pos)
    (hrun : (h.pos k w l).status = Status.running)
    (hins : kernel[(h.pos k w l).pc]? = some instr) (hnc : instr.core.collective = false)
    (hp : npos kernel instr.core (h.pos k w l).pc (goL instr (h.grid.warp k w l)) = some p)
    (hpr : p.status = Status.running)
    (hlog : goL instr (h.grid.warp k w l) = true → ∀ acc,
      acc ∈ instr.core.accesses arith (gget h.grid k w) l →
      ({ warp := w, lane := l, access := acc, closed := false } : Event n) ∈ log k)
    (ev : Fin 32 → List Access) (asB asA : Fin 32 → AsyncState)
    (hev : ev l = evAt arith instr h.grid k w l) (hB : asB l = h.grid.async k w l)
    (hA : asA l = (S1 arith l instr (gget h.grid k w)).async l)
    (wS : BitVec 32 → Prop) (vS : BitVec 32 → BitVec 8) (wG : BitVec 64 → Prop)
    (vG : BitVec 64 → BitVec 8)
    (hwS : ∀ a, (goL instr (h.grid.warp k w l) = true ∧
      WrS arith instr.core (gget h.grid k w) l a) ↔ wS a)
    (hvS : vS = (S1 arith l instr (gget h.grid k w)).shared)
    (hwG : ∀ a, (goL instr (h.grid.warp k w l) = true ∧
      WrG arith instr.core (gget h.grid k w) l a) ↔ wG a)
    (hvG : vG = (S1 arith l instr (gget h.grid k w)).global) :
    StepOK arith kernel log
      { k := k, w := w, l := l, coll := false, ev := ev, asB := asB, asA := asA,
        wS := wS, vS := vS, wG := wG, vG := vG } h
      { grid := gput h.grid k w (S1 arith l instr (gget h.grid k w)),
        pos := setPos1 h.pos k w l p } := by
  refine ⟨footS arith instr h k w l, lfoot_single arith kernel h k w l instr p hrun hins hnc hp, ?_, ?_,
    ⟨instr, hins, hnc.symm⟩, fun hc => (by cases hc), ?_, ?_, ?_⟩
  · refine ⟨fun k' w' l' => by simp [footS, PStep.dom], ?_, ?_, ?_, ?_⟩
    · rintro k' a ⟨rfl, hgo, acc, hacc, hw, ha⟩
      exact ⟨rfl, _, hlog hgo acc hacc, rfl, ⟨rfl, rfl, Or.inl rfl⟩, hw, ha⟩
    · rintro k' a ⟨rfl, hgo, acc, hacc, hw, ha⟩
      exact ⟨rfl, _, hlog hgo acc hacc, rfl, ⟨rfl, rfl, Or.inl rfl⟩, store_write hw, ha⟩
    · rintro a ⟨hgo, acc, hacc, hw, ha⟩
      exact ⟨_, hlog hgo acc hacc, rfl, ⟨rfl, rfl, Or.inl rfl⟩, hw, ha⟩
    · rintro a ⟨hgo, acc, hacc, hw, ha⟩
      exact ⟨_, hlog hgo acc hacc, rfl, ⟨rfl, rfl, Or.inl rfl⟩, store_write hw, ha⟩
  · rintro x ⟨_, _, hx⟩
    rcases hx with rfl | hx
    · exact ⟨hrun, by simp [setPos1, hpr]⟩
    · cases hx
  · intro instr' hi' x hx
    have hi'' : kernel[(h.pos k w l).pc]? = some instr' := hi'
    rw [hins] at hi''
    cases hi''
    obtain ⟨_, _, hx⟩ := hx
    rcases hx with hx | hx
    · have hx' : x = l := hx
      subst hx'
      refine ⟨hev, hB, ?_⟩
      show asA x = (gput h.grid k w (S1 arith x instr (gget h.grid k w))).async k w x
      rw [gput_async]
      simp only [and_self, ↓reduceIte]
      exact hA
    · cases hx
  · rintro x ⟨_, _, hx⟩ acc hacc hwr
    rcases hx with hx | hx
    · have hx' : x = l := hx
      subst hx'
      have hacc' : acc ∈ ev x := hacc
      rw [hev] at hacc'
      unfold evAt at hacc'
      split at hacc'
      · next hgo =>
        exact ⟨fun a ha => ⟨rfl, hgo, acc, hacc', hwr, ha⟩, fun a ha => ⟨hgo, acc, hacc', hwr, ha⟩⟩
      · cases hacc'
    · cases hx
  · refine ⟨fun a => ?_, fun a _ => ?_, fun a => ?_, fun a _ => ?_⟩
    · exact ⟨fun hh => (hwS a).1 hh.2, fun hh => ⟨rfl, (hwS a).2 hh⟩⟩
    · show (gput h.grid k w (S1 arith l instr (gget h.grid k w))).shared k a = vS a
      rw [gput_shared, hvS]
      simp only [↓reduceIte]
    · exact hwG a
    · show (gput h.grid k w (S1 arith l instr (gget h.grid k w))).global a = vG a
      rw [gput_global, hvG]

/-- a real step of a collective instruction is a step of a catch-up run, if its accesses are in
the log -/
theorem stepOK_coll (h : GLC gx gy gz n) (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32)
    (instr : Instr) (c : Control)
    (hrun : (h.pos k w l).status = Status.running)
    (hins : kernel[(h.pos k w l).pc]? = some instr) (hcl : instr.core.collective = true)
    (hall : ∀ x, h.pos k w x = h.pos k w l)
    (hctl : instr.control (h.grid.warp k w) = some c)
    (hlog : ∀ x acc, goL instr (h.grid.warp k w x) = true →
      acc ∈ instr.core.accesses arith (gget h.grid k w) x →
      ({ warp := w, lane := x, access := acc, closed := false } : Event n) ∈ log k)
    (ev : Fin 32 → List Access) (asB asA : Fin 32 → AsyncState)
    (hev : ∀ x, ev x = evAt arith instr h.grid k w x) (hB : ∀ x, asB x = h.grid.async k w x)
    (hA : ∀ x, asA x = (step arith instr (gget h.grid k w)).async x)
    (wS : BitVec 32 → Prop) (vS : BitVec 32 → BitVec 8) (wG : BitVec 64 → Prop)
    (vG : BitVec 64 → BitVec 8) (hwS : ∀ a, ¬ wS a) (hwG : ∀ a, ¬ wG a) :
    StepOK arith kernel log
      { k := k, w := w, l := l, coll := true, ev := ev, asB := asB, asA := asA,
        wS := wS, vS := vS, wG := wG, vG := vG } h
      { grid := gput h.grid k w (step arith instr (gget h.grid k w)),
        pos := setPosW h.pos k w { pc := (h.pos k w l).pc + 1, status := Status.running } } := by
  refine ⟨footC arith instr h k w, lfoot_coll arith kernel h k w l instr c hrun hins hcl hall hctl, ?_, ?_,
    ⟨instr, hins, hcl.symm⟩, fun _ x => hall x, ?_, ?_,
    ⟨fun a => ⟨fun hF => hF.elim, fun hh => (hwS a hh).elim⟩, fun _ hF => hF.elim,
      fun a => ⟨fun hF => hF.elim, fun hh => (hwG a hh).elim⟩, fun _ hF => hF.elim⟩⟩
  · refine ⟨fun k' w' l' => by simp [footC, PStep.dom], ?_, fun _ _ hF => hF.elim,
      fun _ hF => hF.elim, fun _ hF => hF.elim⟩
    rintro k' a ⟨rfl, x, hgo, acc, hacc, hw, ha⟩
    exact ⟨rfl, _, hlog x acc hgo hacc, rfl, ⟨rfl, rfl, Or.inr rfl⟩, hw, ha⟩
  · intro x _
    refine ⟨by rw [hall x]; exact hrun, by simp [setPosW]⟩
  · intro instr' hi' x hx
    have hi'' : kernel[(h.pos k w l).pc]? = some instr' := hi'
    rw [hins] at hi''
    cases hi''
    refine ⟨hev x, hB x, ?_⟩
    show asA x = (gput h.grid k w (step arith instr (gget h.grid k w))).async k w x
    rw [gput_async]
    simp only [and_self, ↓reduceIte]
    exact hA x
  · rintro x _ acc hacc hwr
    have hacc' : acc ∈ ev x := hacc
    rw [hev x] at hacc'
    unfold evAt at hacc'
    split at hacc'
    · next hgo =>
      exact ⟨fun a ha => ⟨rfl, x, hgo, acc, hacc', hwr, ha⟩,
        fun a ha => (coll_access hcl hacc').2 a ha⟩
    · cases hacc'

end Model
