import Agent.Model.Helper.Lanes.Steps

/-!
Barriers, schedules, traces and the log, for the proof of `LanesAgree`.
-/

namespace Model

variable {gx gy gz n : Nat}

/-! ### Barrier of the lane model -/

theorem latBarrier_norun {c : LaneConfig n} (h : c.atBarrier = true) (w : Fin n) (l : Fin 32) :
    (c.pos w l).status ≠ Status.running := by
  unfold LaneConfig.atBarrier at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨_, h2⟩, _⟩ := h
  have h3 := List.all_eq_true.1 h2 w (List.mem_finRange w)
  have h4 := List.all_eq_true.1 h3 l (List.mem_finRange l)
  simpa using h4

theorem latBarrier_running {c : LaneConfig n} {w : Fin n} {l : Fin 32}
    (h : (c.pos w l).status = Status.running) : c.atBarrier = false := by
  cases hb : c.atBarrier
  · rfl
  · exact absurd h (latBarrier_norun hb w l)

theorem latBarrier_congr {c c' : LaneConfig n} (h : c.pos = c'.pos) :
    c.atBarrier = c'.atBarrier := by
  unfold LaneConfig.atBarrier
  rw [h]

theorem lrelease_not {c : LaneConfig n} (h : c.atBarrier = false) : c.release = c := by
  unfold LaneConfig.release
  simp [h]

theorem lrelease_block (c : LaneConfig n) : c.release.block = c.block := by
  unfold LaneConfig.release
  split <;> rfl

theorem lrelease_pos_congr {c c' : LaneConfig n} (h : c.pos = c'.pos) :
    c.release.pos = c'.release.pos := by
  have hb := latBarrier_congr h
  unfold LaneConfig.release
  rw [hb]
  split
  · simp only [h]
  · exact h

theorem lrelease_atBarrier (c : LaneConfig n) : c.release.atBarrier = false := by
  cases h : c.atBarrier
  · rw [lrelease_not h]; exact h
  · cases hb : c.release.atBarrier
    · rfl
    · exfalso
      unfold LaneConfig.atBarrier at hb
      simp only [Bool.and_eq_true] at hb
      obtain ⟨⟨h1, _⟩, _⟩ := hb
      obtain ⟨w, _, h2⟩ := List.any_eq_true.1 h1
      obtain ⟨l, _, h3⟩ := List.any_eq_true.1 h2
      have h4 : (c.release.pos w l).status = Status.waiting := by simpa using h3
      have h5 : c.release.pos w l =
          if (c.pos w l).status = Status.waiting then
            { pc := (c.pos w l).pc + 1, status := Status.running }
          else c.pos w l := by
        unfold LaneConfig.release
        simp [h]
      rw [h5] at h4
      split at h4
      · cases h4
      · rename_i hne; exact hne h4

/-! ### Barrier of the warp model -/

theorem atBarrier_norun {c : Config n} (h : c.atBarrier = true) (w : Fin n) :
    (c.pos w).status ≠ Status.running := by
  unfold Config.atBarrier at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨_, h2⟩, _⟩ := h
  have h3 := List.all_eq_true.1 h2 w (List.mem_finRange w)
  simpa using h3

theorem atBarrier_running {c : Config n} {w : Fin n} (h : (c.pos w).status = Status.running) :
    c.atBarrier = false := by
  cases hb : c.atBarrier
  · rfl
  · exact absurd h (atBarrier_norun hb w)

theorem atBarrier_congr {c c' : Config n} (h : c.pos = c'.pos) : c.atBarrier = c'.atBarrier := by
  unfold Config.atBarrier
  rw [h]

theorem release_atBarrier (c : Config n) : c.release.atBarrier = false := by
  cases h : c.atBarrier
  · rw [release_not h]; exact h
  · cases hb : c.release.atBarrier
    · rfl
    · exfalso
      unfold Config.atBarrier at hb
      simp only [Bool.and_eq_true] at hb
      obtain ⟨⟨h1, _⟩, _⟩ := hb
      obtain ⟨w, _, h2⟩ := List.any_eq_true.1 h1
      have h4 : (c.release.pos w).status = Status.waiting := by simpa using h2
      have h5 : c.release.pos w =
          if (c.pos w).status = Status.waiting then
            { pc := (c.pos w).pc + 1, status := Status.running }
          else c.pos w := by
        unfold Config.release
        simp [h]
      rw [h5] at h4
      split at h4
      · cases h4
      · rename_i hne; exact hne h4

theorem any_const32 (b : Bool) : (List.finRange 32).any (fun _ => b) = b := by
  cases b
  · simp
  · rw [List.any_eq_true]; exact ⟨0, List.mem_finRange _, rfl⟩

theorem all_const32 (b : Bool) : (List.finRange 32).all (fun _ => b) = b := by
  cases b
  · cases h : (List.finRange 32).all (fun _ => false)
    · rfl
    · have := List.all_eq_true.1 h 0 (List.mem_finRange _); cases this
  · simp

/-- a lane configuration where all lanes of a warp have the position of the warp is at the
barrier if and only if the warp configuration is -/
theorem atBarrier_image (lc : LaneConfig n) (c : Config n) (h : ∀ w l, lc.pos w l = c.pos w) :
    lc.atBarrier = c.atBarrier := by
  have e : lc.pos = fun w _ => c.pos w := by funext w l; exact h w l
  unfold LaneConfig.atBarrier Config.atBarrier
  rw [e]
  simp only [any_const32, all_const32]

theorem release_image (lc : LaneConfig n) (c : Config n) (h : ∀ w l, lc.pos w l = c.pos w)
    (w : Fin n) (l : Fin 32) : lc.release.pos w l = c.release.pos w := by
  have hb := atBarrier_image lc c h
  unfold LaneConfig.release Config.release
  rw [hb]
  split
  · simp only [h]
  · exact h w l

/-! ### Blocks of the grid -/

theorem grid_update_view (g : Grid gx gy gz n) (k : BlockId gx gy gz) :
    g.update k (g.view k) = g := by
  apply grid_ext
  · funext j; simp only [Grid.update, Grid.view]; split <;> simp_all
  · funext j; simp only [Grid.update, Grid.view]; split <;> simp_all
  · funext j; simp only [Grid.update, Grid.view]; split <;> simp_all
  · rfl
  · rfl

theorem glc_setBlock_view (c : GLC gx gy gz n) (k : BlockId gx gy gz) :
    c.setBlock k (c.view k) = c := by
  apply glc_ext
  · exact grid_update_view c.grid k
  · funext j; simp only [GridLaneConfig.setBlock, GridLaneConfig.view]; split <;> simp_all

theorem gc_setBlock_view (c : GridConfig gx gy gz n) (k : BlockId gx gy gz) :
    c.setBlock k (c.view k) = c := by
  apply gc_ext
  · exact grid_update_view c.grid k
  · funext j; simp only [GridConfig.setBlock, GridConfig.view]; split <;> simp_all

/-- the barrier of block `k` opens if all lanes of the block have arrived -/
def relK (k : BlockId gx gy gz) (c : GLC gx gy gz n) : GLC gx gy gz n :=
  c.setBlock k (c.view k).release

theorem relK_not {k : BlockId gx gy gz} {c : GLC gx gy gz n}
    (h : (c.view k).atBarrier = false) : relK k c = c := by
  unfold relK
  rw [lrelease_not h, glc_setBlock_view]

theorem relK_grid (k : BlockId gx gy gz) (c : GLC gx gy gz n) : (relK k c).grid = c.grid := by
  unfold relK
  show c.grid.update k (c.view k).release.block = c.grid
  rw [lrelease_block]
  exact grid_update_view c.grid k

theorem relK_pos (k : BlockId gx gy gz) (c : GLC gx gy gz n) (j : BlockId gx gy gz) :
    (relK k c).pos j = if j = k then (c.view k).release.pos else c.pos j := rfl

theorem setBlock_release_eq (c : GLC gx gy gz n) (k : BlockId gx gy gz) (b : LaneConfig n) :
    c.setBlock k b.release = relK k (c.setBlock k b) := by
  have hp : ((c.setBlock k b).view k).pos = b.pos := by
    simp [GridLaneConfig.setBlock, GridLaneConfig.view]
  apply glc_ext
  · rw [relK_grid]
    show c.grid.update k b.release.block = c.grid.update k b.block
    rw [lrelease_block]
  · funext j
    rw [relK_pos]
    simp only [GridLaneConfig.setBlock]
    by_cases hj : j = k
    · simp only [hj, ↓reduceIte]
      exact (lrelease_pos_congr hp).symm
    · simp [hj]

/-- the barrier is not open after a step of the lane model -/
theorem nb_relK (k : BlockId gx gy gz) (c : GLC gx gy gz n)
    (h : ∀ j, j ≠ k → (c.view j).atBarrier = false) (j : BlockId gx gy gz) :
    ((relK k c).view j).atBarrier = false := by
  by_cases hj : j = k
  · subst hj
    have hp : ((relK j c).view j).pos = (c.view j).release.pos := by
      show (relK j c).pos j = _
      rw [relK_pos]; simp
    rw [latBarrier_congr hp]
    exact lrelease_atBarrier _
  · have hp : ((relK k c).view j).pos = (c.view j).pos := by
      show (relK k c).pos j = c.pos j
      rw [relK_pos]; simp [hj]
    rw [latBarrier_congr hp]
    exact h j hj

theorem nb_setBlock (k : BlockId gx gy gz) (c : GLC gx gy gz n) (b : LaneConfig n)
    (h : ∀ j, (c.view j).atBarrier = false) (j : BlockId gx gy gz) :
    ((c.setBlock k b.release).view j).atBarrier = false := by
  rw [setBlock_release_eq]
  apply nb_relK
  intro i hi
  have hp : ((c.setBlock k b).view i).pos = (c.view i).pos := by
    simp [GridLaneConfig.setBlock, GridLaneConfig.view, hi]
  rw [latBarrier_congr hp]
  exact h i

theorem nb_start (g : Grid gx gy gz n) (k : BlockId gx gy gz) :
    ((GridLaneConfig.start g).view k).atBarrier = false := by
  cases hb : ((GridLaneConfig.start g).view k).atBarrier
  · rfl
  · exfalso
    unfold LaneConfig.atBarrier at hb
    simp only [Bool.and_eq_true] at hb
    obtain ⟨⟨h1, _⟩, _⟩ := hb
    obtain ⟨w, _, h2⟩ := List.any_eq_true.1 h1
    obtain ⟨l, _, h3⟩ := List.any_eq_true.1 h2
    simp [GridLaneConfig.start, GridLaneConfig.view] at h3

theorem wf_start (g : Grid gx gy gz n) (k : BlockId gx gy gz) :
    ((GridConfig.start g).view k).atBarrier = false := by
  cases hb : ((GridConfig.start g).view k).atBarrier
  · rfl
  · exfalso
    unfold Config.atBarrier at hb
    simp only [Bool.and_eq_true] at hb
    obtain ⟨⟨h1, _⟩, _⟩ := hb
    obtain ⟨w, _, h2⟩ := List.any_eq_true.1 h1
    simp [GridConfig.start, GridConfig.view] at h2

theorem wf_setBlock (k : BlockId gx gy gz) (c : GridConfig gx gy gz n) (b : Config n)
    (h : ∀ j, (c.view j).atBarrier = false) (j : BlockId gx gy gz) :
    ((c.setBlock k b.release).view j).atBarrier = false := by
  by_cases hj : j = k
  · subst hj
    have hp : ((c.setBlock j b.release).view j).pos = b.release.pos := by
      simp [GridConfig.setBlock, GridConfig.view]
    rw [atBarrier_congr hp]
    exact release_atBarrier b
  · have hp : ((c.setBlock k b.release).view j).pos = (c.view j).pos := by
      simp [GridConfig.setBlock, GridConfig.view, hj]
    rw [atBarrier_congr hp]
    exact h j

/-! ### Schedules -/

variable {arith : Arith} {kernel : List Instr}

theorem rev_ind {α : Type} {P : List α → Prop} (h0 : P [])
    (hs : ∀ s x, P s → P (s ++ [x])) : ∀ s, P s := by
  have : ∀ r : List α, P r.reverse := by
    intro r
    induction r with
    | nil => exact h0
    | cons x r ih => rw [List.reverse_cons]; exact hs _ x ih
  intro s
  have h := this s.reverse
  rwa [List.reverse_reverse] at h

theorem runGridLanes_append (a b : List (BlockId gx gy gz × Fin n × Fin 32))
    (c : GLC gx gy gz n) :
    runGridLanes arith kernel (a ++ b) c =
      (runGridLanes arith kernel a c).bind (runGridLanes arith kernel b) := by
  induction a generalizing c with
  | nil => rfl
  | cons x a ih =>
    obtain ⟨k, w, l⟩ := x
    simp only [List.cons_append, runGridLanes]
    cases stepLane arith kernel w l (c.view k) with
    | none => rfl
    | some b' => simp only [Option.bind_some]; exact ih _

theorem runGrid_append (a b : List (BlockId gx gy gz × Fin n)) (c : GridConfig gx gy gz n) :
    runGrid arith kernel (a ++ b) c = (runGrid arith kernel a c).bind (runGrid arith kernel b) := by
  induction a generalizing c with
  | nil => rfl
  | cons x a ih =>
    obtain ⟨k, w⟩ := x
    simp only [List.cons_append, runGrid]
    cases stepWarp arith kernel w (c.view k) with
    | none => rfl
    | some b' => simp only [Option.bind_some]; exact ih _

theorem traceGrid_append (a b : List (BlockId gx gy gz × Fin n)) (c : GridConfig gx gy gz n)
    (log : BlockId gx gy gz → List (Event n)) :
    traceGrid arith kernel (a ++ b) c log =
      (traceGrid arith kernel a c log).bind fun r => traceGrid arith kernel b r.1 r.2 := by
  induction a generalizing c log with
  | nil => rfl
  | cons x a ih =>
    obtain ⟨k, w⟩ := x
    simp only [List.cons_append, traceGrid]
    cases stepWarp arith kernel w (c.view k) with
    | none => rfl
    | some b' => simp only [Option.bind_some]; exact ih _ _

theorem trace_run (s : List (BlockId gx gy gz × Fin n)) (c : GridConfig gx gy gz n)
    (log : BlockId gx gy gz → List (Event n)) :
    (traceGrid arith kernel s c log).map Prod.fst = runGrid arith kernel s c := by
  induction s generalizing c log with
  | nil => rfl
  | cons x s ih =>
    obtain ⟨k, w⟩ := x
    simp only [traceGrid, runGrid]
    cases stepWarp arith kernel w (c.view k) with
    | none => rfl
    | some b' => simp only [Option.bind_some]; exact ih _ _

theorem run_of_trace {s : List (BlockId gx gy gz × Fin n)} {c c' : GridConfig gx gy gz n}
    {log log' : BlockId gx gy gz → List (Event n)}
    (h : traceGrid arith kernel s c log = some (c', log')) : runGrid arith kernel s c = some c' := by
  rw [← trace_run s c log, h]; rfl

/-- the trace after one more step -/
theorem trace_ext {s : List (BlockId gx gy gz × Fin n)} {c0 wc : GridConfig gx gy gz n}
    {log0 log : BlockId gx gy gz → List (Event n)}
    (h : traceGrid arith kernel s c0 log0 = some (wc, log)) {k : BlockId gx gy gz} {w : Fin n}
    {b : Config n} (hb : stepWarp arith kernel w (wc.view k) = some b) :
    traceGrid arith kernel (s ++ [(k, w)]) c0 log0 =
      some (wc.setBlock k b.release, fun j =>
        if j = k then
          (if b.atBarrier then closeLog b (log k ++ warpEvents arith kernel w (wc.view k))
           else log k ++ warpEvents arith kernel w (wc.view k))
        else log j) := by
  rw [traceGrid_append, h]
  simp only [Option.bind_some, traceGrid, hb]

theorem trace_snoc {s : List (BlockId gx gy gz × Fin n)} {c0 c : GridConfig gx gy gz n}
    {k : BlockId gx gy gz} {w : Fin n} {log0 log : BlockId gx gy gz → List (Event n)}
    (h : traceGrid arith kernel (s ++ [(k, w)]) c0 log0 = some (c, log)) :
    ∃ wc lg b, traceGrid arith kernel s c0 log0 = some (wc, lg) ∧
      stepWarp arith kernel w (wc.view k) = some b ∧
      log = fun j =>
        if j = k then
          (if b.atBarrier then closeLog b (lg k ++ warpEvents arith kernel w (wc.view k))
           else lg k ++ warpEvents arith kernel w (wc.view k))
        else lg j := by
  rw [traceGrid_append] at h
  cases h1 : traceGrid arith kernel s c0 log0 with
  | none => rw [h1] at h; cases h
  | some r =>
    obtain ⟨wc, lg⟩ := r
    rw [h1] at h
    simp only [Option.bind_some, traceGrid] at h
    cases h2 : stepWarp arith kernel w (wc.view k) with
    | none => rw [h2] at h; cases h
    | some b =>
      rw [h2] at h
      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨wc, lg, b, rfl, h2, h.2.symm⟩

/-- if the kernel terminates, each warp can do a step after each schedule -/
theorem no_none {start : Grid gx gy gz n} (hterm : gridTerminates arith kernel start)
    {sched : List (BlockId gx gy gz × Fin n)} {wc : GridConfig gx gy gz n}
    (hrun : runGrid arith kernel sched (GridConfig.start start) = some wc)
    (k : BlockId gx gy gz) (w : Fin n) : ∃ b, stepWarp arith kernel w (wc.view k) = some b := by
  obtain ⟨more, c, h, _⟩ := hterm (sched ++ [(k, w)])
  rw [runGrid_append, runGrid_append, hrun] at h
  simp only [Option.bind_some, runGrid] at h
  cases h2 : stepWarp arith kernel w (wc.view k) with
  | none => rw [h2] at h; cases h
  | some b => exact ⟨b, rfl⟩

theorem wf_run (s : List (BlockId gx gy gz × Fin n)) (c c' : GridConfig gx gy gz n)
    (h : ∀ j, (c.view j).atBarrier = false) (hr : runGrid arith kernel s c = some c') :
    ∀ j, (c'.view j).atBarrier = false := by
  induction s generalizing c with
  | nil => simp only [runGrid, Option.some.injEq] at hr; subst hr; exact h
  | cons x s ih =>
    obtain ⟨k, w⟩ := x
    simp only [runGrid] at hr
    cases h2 : stepWarp arith kernel w (c.view k) with
    | none => rw [h2] at hr; cases hr
    | some b =>
      rw [h2] at hr
      exact ih _ (wf_setBlock k c b h) hr

/-! ### Catch-up runs are runs of the lane model -/

theorem run_cons_raw {c c1 : GLC gx gy gz n} {k : BlockId gx gy gz} {w : Fin n} {l : Fin 32}
    (h : rawStep arith kernel k w l c = some c1)
    (rest : List (BlockId gx gy gz × Fin n × Fin 32)) :
    runGridLanes arith kernel ((k, w, l) :: rest) c = runGridLanes arith kernel rest (relK k c1) := by
  unfold rawStep at h
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [runGridLanes, hb, Option.bind_some]
  rw [setBlock_release_eq]

/-- a real step where the lane runs after the step is a step of the lane model (the barrier
does not open) -/
theorem raw_to_step {c c1 : GLC gx gy gz n} {k : BlockId gx gy gz} {w : Fin n} {l : Fin 32}
    (h : rawStep arith kernel k w l c = some c1)
    (hr : (c1.pos k w l).status = Status.running) :
    ∃ b, stepLane arith kernel w l (c.view k) = some b ∧ c.setBlock k b.release = c1 := by
  unfold rawStep at h
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨b, hb, ?_⟩
  have hp : b.pos w l = (c.setBlock k b).pos k w l := by simp [GridLaneConfig.setBlock]
  rw [lrelease_not (latBarrier_running (by rw [hp]; exact hr))]

theorem Catch.run {log : BlockId gx gy gz → List (Event n)} {cs : List (PStep gx gy gz n)}
    {h t : GLC gx gy gz n} (hc : Catch arith kernel log cs h t) :
    runGridLanes arith kernel (cs.map fun y => (y.k, y.w, y.l)) h = some t := by
  induction hc with
  | nil h => rfl
  | @cons y cs h h1 t hok _ ih =>
    obtain ⟨F, hf, _, hrun, _, _⟩ := hok
    simp only [List.map_cons]
    rw [run_cons_raw hf.1]
    have hnb : (h1.view y.k).atBarrier = false :=
      latBarrier_running (w := y.w) (l := y.l) (hrun y.l (dom_self y)).2
    rw [relK_not hnb]
    exact ih

/-! ### The log of a trace without race -/

theorem conflict_symm {e f : Event n} (h : e.conflict f) : f.conflict e := by
  obtain ⟨ho, hw⟩ := h
  refine ⟨?_, hw.symm⟩
  rcases ho with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
  · exact Or.inl ⟨a, h2, h1⟩
  · exact Or.inr ⟨a, h2, h1⟩

theorem conflict_access {e f e' f' : Event n} (he : e'.access = e.access)
    (hf : f'.access = f.access) (h : e'.conflict f') : e.conflict f := by
  unfold Event.conflict at h ⊢
  rw [he, hf] at h
  exact h

theorem global_of_conflict {e f : Event n} (h : e.conflict f)
    (hg : e.access.range.isGlobal = true) : f.access.range.isGlobal = true := by
  obtain ⟨ho, _⟩ := h
  rcases ho with ⟨a, h1, _⟩ | ⟨a, _, h2⟩
  · cases hr : e.access.range with
    | shared _ _ => rw [hr] at hg; cases hg
    | global _ _ => rw [hr] at h1; exact absurd h1 (by simp [Range.hasShared])
  · exact isGlobal_of_hasGlobal h2

theorem closeLog_mem {c : Config n} {L : List (Event n)} {e' : Event n}
    (h : e' ∈ closeLog c L) :
    ∃ e, e ∈ L ∧ e'.warp = e.warp ∧ e'.lane = e.lane ∧ e'.access = e.access ∧
      (e'.closed = false → e' = e) := by
  unfold closeLog at h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  refine ⟨e, he, ?_⟩
  split
  · exact ⟨rfl, rfl, rfl, fun hc => by cases hc⟩
  · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem logOK_close {log : BlockId gx gy gz → List (Event n)} (h : LogOK log)
    (k : BlockId gx gy gz) (c : Config n) :
    LogOK (fun j => if j = k then closeLog c (log k) else log j) := by
  have hm : ∀ j e', e' ∈ (if j = k then closeLog c (log k) else log j) →
      ∃ e, e ∈ log j ∧ e'.warp = e.warp ∧ e'.lane = e.lane ∧ e'.access = e.access ∧
        (e'.closed = false → e' = e) := by
    intro j e' he'
    by_cases hj : j = k
    · subst hj
      simp only [↓reduceIte] at he'
      exact closeLog_mem he'
    · simp only [hj, ↓reduceIte] at he'
      exact ⟨e', he', rfl, rfl, rfl, fun _ => rfl⟩
  constructor
  · intro j e' f' he' hf' hec hfc hne hcf
    obtain ⟨e, he, _, _, _, e5⟩ := hm j e' he'
    obtain ⟨f, hf, _, _, _, f5⟩ := hm j f' hf'
    have := e5 hec; subst this
    have := f5 hfc; subst this
    exact h.1 j _ _ he hf hec hfc hne hcf
  · intro i j e' f' hij he' hf' hg hcf
    obtain ⟨e, he, _, _, e4, _⟩ := hm i e' he'
    obtain ⟨f, hf, _, _, f4, _⟩ := hm j f' hf'
    exact h.2 i j e f hij he hf (by rw [← e4]; exact hg) (conflict_access e4 f4 hcf)

/-- the log after the events of a step without race -/
theorem logOK_add {log : BlockId gx gy gz → List (Event n)} (h : LogOK log)
    (k : BlockId gx gy gz) (w : Fin n) (evs : List (Event n))
    (hev : ∀ e, e ∈ evs → e.warp = w ∧ e.closed = false)
    (r1 : ∀ e f, e ∈ log k → f ∈ evs → e.conflict f → e.ordered f)
    (r2 : ∀ f g, f ∈ evs → g ∈ evs → f.lane ≠ g.lane → f.conflict g →
      f.access.write = true ∧ g.access.write = true ∧ f.access.range = g.access.range)
    (r3 : ∀ j e f, j ≠ k → e ∈ log j → f ∈ evs → e.access.range.isGlobal = true →
      ¬ e.conflict f) :
    LogOK (fun j => if j = k then log k ++ evs else log j) := by
  have old_new : ∀ e f, e ∈ log k → f ∈ evs → e.closed = false →
      ¬ (e.warp = f.warp ∧ e.lane = f.lane) → ¬ e.conflict f := by
    intro e f he hf hec hne hcf
    rcases r1 e f he hf hcf with ⟨h1, h2, _⟩ | h1
    · exact hne ⟨h1, h2⟩
    · rw [hec] at h1; cases h1
  constructor
  · intro j e f he hf hec hfc hne hcf
    by_cases hj : j = k
    · subst hj
      simp only [↓reduceIte] at he hf
      rcases List.mem_append.1 he with he | he <;> rcases List.mem_append.1 hf with hf | hf
      · exact h.1 j e f he hf hec hfc hne hcf
      · exact (old_new e f he hf hec hne hcf).elim
      · exact (old_new f e hf he hfc (fun hh => hne ⟨hh.1.symm, hh.2.symm⟩)
          (conflict_symm hcf)).elim
      · refine r2 e f he hf (fun hl => hne ⟨?_, hl⟩) hcf
        rw [(hev e he).1, (hev f hf).1]
    · simp only [hj, ↓reduceIte] at he hf
      exact h.1 j e f he hf hec hfc hne hcf
  · intro i j e f hij he hf hg hcf
    by_cases hi : i = k
    · subst hi
      have hj : j ≠ i := fun e => hij e.symm
      simp only [↓reduceIte] at he
      simp only [hj, ↓reduceIte] at hf
      rcases List.mem_append.1 he with he | he
      · exact h.2 i j e f hij he hf hg hcf
      · exact r3 j f e hj hf he (global_of_conflict hcf hg) (conflict_symm hcf)
    · simp only [hi, ↓reduceIte] at he
      by_cases hj : j = k
      · subst hj
        simp only [↓reduceIte] at hf
        rcases List.mem_append.1 hf with hf | hf
        · exact h.2 i j e f hij he hf hg hcf
        · exact r3 i e f hi he hf hg hcf
      · simp only [hj, ↓reduceIte] at hf
        exact h.2 i j e f hij he hf hg hcf

/-- the log of each trace of a kernel without race has no conflict between open events -/
theorem logOK_of_raceFree {start : Grid gx gy gz n} (hrf : gridRaceFree arith kernel start) :
    ∀ (sched : List (BlockId gx gy gz × Fin n)) (c : GridConfig gx gy gz n)
      (log : BlockId gx gy gz → List (Event n)),
      traceGrid arith kernel sched (GridConfig.start start) (fun _ => []) = some (c, log) →
      LogOK log := by
  intro sched
  induction sched using rev_ind with
  | h0 =>
    intro c log h
    simp only [traceGrid, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨fun _ _ _ he => (by cases he), fun _ _ _ _ _ he => (by cases he)⟩
  | hs s x ih =>
    obtain ⟨k, w⟩ := x
    intro c log h
    obtain ⟨wc, lg, b, h1, hb, rfl⟩ := trace_snoc h
    have hlg := ih wc lg h1
    obtain ⟨hr1, hr2⟩ := hrf s wc lg h1 k w b hb
    have hadd : LogOK (fun j => if j = k then lg k ++ warpEvents arith kernel w (wc.view k) else lg j) := by
      apply logOK_add hlg k w _ (fun e he => by
        obtain ⟨_, _, _, _, _, _, _, rfl⟩ := (mem_warpEvents _ _ _ _ _).mp he
        exact ⟨rfl, rfl⟩)
      · intro e f he hf hcf
        apply Classical.byContradiction
        intro hno
        exact hr1 (Or.inl ⟨e, f, he, hf, hcf, hno⟩)
      · intro f g hf hg hne hcf
        apply Classical.byContradiction
        intro hno
        exact hr1 (Or.inr (Or.inl ⟨f, g, hf, hg, hne, hcf, fun hs => hno ⟨store_write hs.1, store_write hs.2.1, hs.2.2.1⟩⟩))
      · intro j e f hj he hf hg hcf
        exact hr2 ⟨j, e, f, hj, he, hf, hg, hcf⟩
    cases hab : b.atBarrier
    · simpa [hab] using hadd
    · have := logOK_close hadd k b
      have e : (fun j => if j = k then
            (if true = true then closeLog b (lg k ++ warpEvents arith kernel w (wc.view k))
              else lg k ++ warpEvents arith kernel w (wc.view k))
          else lg j) =
          (fun j => if j = k then
            closeLog b ((fun j => if j = k then lg k ++ warpEvents arith kernel w (wc.view k) else lg j) k)
          else (fun j => if j = k then lg k ++ warpEvents arith kernel w (wc.view k) else lg j) j) := by
        funext j
        by_cases hj : j = k
        · simp [hj]
        · simp [hj]
      rw [e]
      exact this

end Model
