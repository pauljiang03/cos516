import Agent.Model.Helper.Graph.Step

/-!
Second part of the proof of `GraphHasRuns`: the records of the real run.

* `realSteps`: the schedule, each entry with the real memory of its block as the view.
* `Real`: the records are the steps of a real run (each view is the real memory).
* `runViews_real`: `runViews` with `realSteps` follows `runGridLanes`.
* `Real.rd_start`, `Real.rd_after`: the view of a step shows the start memory, or the memory after an
  earlier step, if no step between them has a store access (not `cp.async`) to the byte.
* `Real.closes_after`: a copy that is open after a step and not open after a later step was
  completed by a `wait_group` step between them.
* `Real.bars_mono`: the number of barrier releases of a block does not decrease.
-/

namespace Model.GraphRuns

variable {gx gy gz n : Nat}

/-! ### The real views -/

/-- the memory that block `k` sees in the configuration `c` -/
def realView (c : GridLaneConfig gx gy gz n) (k : BlockId gx gy gz) : View :=
  { shared := c.grid.shared k, global := c.grid.global }

/-- the schedule with the real memory as the view of each step -/
def realSteps (arith : Arith) (kernel : List Instr) :
    List (BlockId gx gy gz × Fin n × Fin 32) → GridLaneConfig gx gy gz n →
      List (LaneStep gx gy gz n)
  | [], _ => []
  | (k, w, l) :: rest, c =>
      { block := k, warp := w, lane := l, view := realView c k } ::
        match stepLane arith kernel w l (c.view k) with
        | none => []
        | some b => realSteps arith kernel rest (c.setBlock k b.release)

theorem see_real (c : GridLaneConfig gx gy gz n) (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32) :
    c.see { block := k, warp := w, lane := l, view := realView c k } = c.view k := rfl

/-- `rs` are the records of a real run from `c` (each view is the real memory) -/
inductive Real (arith : Arith) (kernel : List Instr) :
    GridLaneConfig gx gy gz n → (BlockId gx gy gz → Nat) → List (Record gx gy gz n) → Prop
  | nil (c : GridLaneConfig gx gy gz n) (bars : BlockId gx gy gz → Nat) : Real arith kernel c bars []
  | cons (c : GridLaneConfig gx gy gz n) (bars : BlockId gx gy gz → Nat) (r : Record gx gy gz n)
      (rs : List (Record gx gy gz n)) :
      stepLane arith kernel r.step.warp r.step.lane r.before = some r.after →
      r.before = c.view r.step.block →
      r.step.view = realView c r.step.block →
      r.bars = bars r.step.block →
      Real arith kernel (c.setBlock r.step.block r.after.release)
        (fun j => if j = r.step.block ∧ r.after.atBarrier = true then bars j + 1 else bars j) rs →
      Real arith kernel c bars (r :: rs)

/-- `runViews` with the real views follows the real run -/
theorem runViews_real (arith : Arith) (kernel : List Instr) :
    ∀ (sched : List (BlockId gx gy gz × Fin n × Fin 32)) (c c' : GridLaneConfig gx gy gz n)
      (bars : BlockId gx gy gz → Nat),
      runGridLanes arith kernel sched c = some c' →
      ∃ records, runViews arith kernel (realSteps arith kernel sched c) c bars = some records ∧
        Real arith kernel c bars records ∧
        (realSteps arith kernel sched c).map (fun s => (s.block, s.warp, s.lane)) = sched
  | [], c, _, bars, _ => ⟨[], rfl, Real.nil c bars, rfl⟩
  | (k, w, l) :: rest, c, c', bars, h => by
    unfold runGridLanes at h
    cases hb : stepLane arith kernel w l (c.view k) with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h
      obtain ⟨rs, h1, h2, h3⟩ := runViews_real arith kernel rest (c.setBlock k b.release) c'
        (fun j => if j = k ∧ b.atBarrier = true then bars j + 1 else bars j) h
      refine ⟨{ step := ⟨k, w, l, realView c k⟩, before := c.view k, after := b, bars := bars k } :: rs,
        ?_, Real.cons c bars _ rs hb rfl rfl rfl h2, ?_⟩
      · simp only [realSteps, hb, runViews, see_real, Option.bind_some, h1, Option.map_some]
      · simp only [realSteps, hb, List.map_cons, h3]

/-! ### Records: values and store accesses -/

/-- the record is at the block of the location (true for each global location) -/
def On (r : Record gx gy gz n) (l : Loc gx gy gz) : Prop :=
  match l with
  | Loc.shared k _ => r.step.block = k
  | Loc.global _ => True

/-- the value of the location in the view of the record -/
def rd (r : Record gx gy gz n) (l : Loc gx gy gz) : BitVec 8 :=
  match l with
  | Loc.shared _ a => r.step.view.shared a
  | Loc.global a => r.step.view.global a

/-- the value of the location after the step of the record -/
def wrv (r : Record gx gy gz n) (l : Loc gx gy gz) : BitVec 8 :=
  match l with
  | Loc.shared _ a => r.after.block.shared a
  | Loc.global a => r.after.block.global a

/-- access `acc` of the record touches the location (same as `GEvent.touches`) -/
def Touch (r : Record gx gy gz n) (acc : Access) (l : Loc gx gy gz) : Prop :=
  match l with
  | Loc.shared k a => r.step.block = k ∧ acc.range.hasShared a
  | Loc.global a => acc.range.hasGlobal a

/-- the record has a store access to the location, and its instruction is not `cp.async` -/
def Wr (arith : Arith) (kernel : List Instr) (r : Record gx gy gz n) (l : Loc gx gy gz) : Prop :=
  ∃ instr lane acc, r.instr kernel = some instr ∧ (issuesCopy instr.core) = false ∧
    lane ∈ r.lanes kernel ∧ acc ∈ instr.core.accesses arith (r.before.block.view r.step.warp) lane ∧
    acc.write = true ∧ Touch r acc l

/-- the record is a `wait_group` step in which `lane` completes the copy `cp` -/
def Waits (kernel : List Instr) (r : Record gx gy gz n) (lane : Fin 32) (cp : AsyncCopy) : Prop :=
  ∃ instr m, r.instr kernel = some instr ∧ instr.core = Instr.cp_async_wait_group m ∧
    lane ∈ r.lanes kernel ∧ cp ∈ ((r.before.block.view r.step.warp).async lane).done m

theorem instr_eq {kernel : List Instr} {r : Record gx gy gz n} {instr : Instr}
    (hrun : (r.before.pos r.step.warp r.step.lane).status = Status.running)
    (hins : kernel[(r.before.pos r.step.warp r.step.lane).pc]? = some instr) :
    r.instr kernel = some instr := by
  simp [Record.instr, hrun, hins]

theorem instr_some {kernel : List Instr} {r : Record gx gy gz n} {instr : Instr}
    (h : r.instr kernel = some instr) :
    (r.before.pos r.step.warp r.step.lane).status = Status.running ∧
      kernel[(r.before.pos r.step.warp r.step.lane).pc]? = some instr := by
  unfold Record.instr at h
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

/-- the lanes of a record at an instruction that is not collective -/
theorem lanes_single {kernel : List Instr} {r : Record gx gy gz n} {instr : Instr}
    (h : r.instr kernel = some instr) (hnc : instr.core.collective = false) (lane : Fin 32) :
    lane ∈ r.lanes kernel ↔
      lane = r.step.lane ∧ goL instr (r.before.block.warp r.step.warp r.step.lane) = true := by
  have hl : instr.lanes (r.before.block.view r.step.warp).warp (fun _ => true) r.step.lane =
      goL instr (r.before.block.warp r.step.warp r.step.lane) := lanes_all instr _ _
  unfold Record.lanes
  simp only [h, hnc, hl]
  cases goL instr (r.before.block.warp r.step.warp r.step.lane) <;> simp

theorem release_block (b : LaneConfig n) : b.release.block = b.block := by
  unfold LaneConfig.release
  split <;> rfl

theorem copyOpen_congr {b b' : Block n} (w : Fin n) (l : Fin 32) (id : Nat) (cp : AsyncCopy)
    (h : b.async w l = b'.async w l) : b.copyOpen w l id cp ↔ b'.copyOpen w l id cp := by
  unfold Block.copyOpen
  rw [h]

/-! ### One step of the real run -/

section step

variable {arith : Arith} {kernel : List Instr} {c : GridLaneConfig gx gy gz n}
  {r : Record gx gy gz n}

theorem rd_real (hv : r.step.view = realView c r.step.block) (l : Loc gx gy gz) (hon : On r l) :
    rd r l = c.grid.value l := by
  cases l with
  | shared k a =>
    have hk : r.step.block = k := hon
    subst hk
    simp [rd, hv, realView, Grid.value]
  | global a => simp [rd, hv, realView, Grid.value]

theorem value_after (l : Loc gx gy gz) (hon : On r l) :
    (c.setBlock r.step.block r.after.release).grid.value l = wrv r l := by
  cases l with
  | shared k a =>
    have hk : r.step.block = k := hon
    subst hk
    show (if r.step.block = r.step.block then r.after.release.block.shared
      else c.grid.shared r.step.block) a = r.after.block.shared a
    rw [ite_eq_left rfl, release_block]
  | global a =>
    show r.after.release.block.global a = r.after.block.global a
    rw [release_block]

theorem value_frame (hs : stepLane arith kernel r.step.warp r.step.lane r.before = some r.after)
    (hb : r.before = c.view r.step.block) (l : Loc gx gy gz)
    (hne : (c.setBlock r.step.block r.after.release).grid.value l ≠ c.grid.value l) :
    Wr arith kernel r l := by
  obtain ⟨f1, f2⟩ := lane_frame arith kernel r.step.warp r.step.lane r.before r.after hs
  cases l with
  | shared k a =>
    by_cases hk : k = r.step.block
    · subst hk
      have h1 : r.after.block.shared a ≠ r.before.block.shared a := by
        intro e
        apply hne
        show (if r.step.block = r.step.block then r.after.release.block.shared
          else c.grid.shared r.step.block) a = c.grid.shared r.step.block a
        rw [ite_eq_left rfl, release_block, e, hb]
        rfl
      obtain ⟨instr, acc, hrun, hins, hcl, hcopy, hgo, hacc, hw, hr⟩ := f1 a h1
      have hi := instr_eq hrun hins
      exact ⟨instr, r.step.lane, acc, hi, hcopy, (lanes_single hi hcl _).2 ⟨rfl, hgo⟩, hacc, hw,
        rfl, hr⟩
    · exfalso
      apply hne
      show (if k = r.step.block then r.after.release.block.shared else c.grid.shared k) a =
        c.grid.shared k a
      rw [ite_eq_right hk]
  | global a =>
    have h1 : r.after.block.global a ≠ r.before.block.global a := by
      intro e
      apply hne
      show r.after.release.block.global a = c.grid.global a
      rw [release_block, e, hb]
      rfl
    obtain ⟨instr, acc, hrun, hins, hcl, hcopy, hgo, hacc, hw, hr⟩ := f2 a h1
    have hi := instr_eq hrun hins
    exact ⟨instr, r.step.lane, acc, hi, hcopy, (lanes_single hi hcl _).2 ⟨rfl, hgo⟩, hacc, hw, hr⟩

theorem async_after (k : BlockId gx gy gz) (hk : r.step.block = k) :
    ((c.setBlock r.step.block r.after.release).view k).block.async = r.after.block.async := by
  subst hk
  show (if r.step.block = r.step.block then r.after.release.block.async
    else c.grid.async r.step.block) = r.after.block.async
  rw [ite_eq_left rfl, release_block]

theorem async_other (k : BlockId gx gy gz) (hk : ¬ k = r.step.block) :
    ((c.setBlock r.step.block r.after.release).view k).block.async = (c.view k).block.async := by
  show (if k = r.step.block then r.after.release.block.async else c.grid.async k) = c.grid.async k
  rw [ite_eq_right hk]

theorem open_frame (hs : stepLane arith kernel r.step.warp r.step.lane r.before = some r.after)
    (hb : r.before = c.view r.step.block) (k : BlockId gx gy gz) (w : Fin n) (lane : Fin 32)
    (id : Nat) (cp : AsyncCopy) (h1 : (c.view k).block.copyOpen w lane id cp)
    (h2 : ¬ ((c.setBlock r.step.block r.after.release).view k).block.copyOpen w lane id cp) :
    r.step.block = k ∧ r.step.warp = w ∧ Waits kernel r lane cp := by
  by_cases hk : k = r.step.block
  · subst hk
    rw [copyOpen_congr w lane id cp (congrFun (congrFun (async_after (c := c) _ rfl) w) lane)] at h2
    rw [← hb] at h1
    obtain ⟨hw, hl, instr, m, hrun, hins, hcore, hgo, hd⟩ :=
      lane_async arith kernel r.step.warp r.step.lane r.before r.after hs w lane id cp h1 h2
    subst hw hl
    have hi := instr_eq hrun hins
    have hcl : instr.core.collective = false := by rw [hcore]; rfl
    exact ⟨rfl, rfl, instr, m, hi, hcore, (lanes_single hi hcl _).2 ⟨rfl, hgo⟩, hd⟩
  · exfalso
    apply h2
    rw [copyOpen_congr w lane id cp (congrFun (congrFun (async_other (c := c) k hk) w) lane)]
    exact h1

end step

/-! ### The run -/

section run

variable {arith : Arith} {kernel : List Instr} {c : GridLaneConfig gx gy gz n}
  {bars : BlockId gx gy gz → Nat} {rs : List (Record gx gy gz n)}

theorem Real.cons_inv {r : Record gx gy gz n} (h : Real arith kernel c bars (r :: rs)) :
    stepLane arith kernel r.step.warp r.step.lane r.before = some r.after ∧
    r.before = c.view r.step.block ∧ r.step.view = realView c r.step.block ∧
    r.bars = bars r.step.block ∧
    Real arith kernel (c.setBlock r.step.block r.after.release)
      (fun j => if j = r.step.block ∧ r.after.atBarrier = true then bars j + 1 else bars j) rs := by
  cases h with
  | cons _ _ _ _ h1 h2 h3 h4 h5 => exact ⟨h1, h2, h3, h4, h5⟩

theorem Real.drop (h : Real arith kernel c bars rs) :
    ∀ j, ∃ c0 bars0, Real arith kernel c0 bars0 (rs.drop j) := by
  induction h with
  | nil c bars =>
    intro j
    exact ⟨c, bars, by rw [List.drop_nil]; exact Real.nil c bars⟩
  | cons c bars r rs h1 h2 h3 h4 h5 ih =>
    intro j
    cases j with
    | zero => exact ⟨c, bars, Real.cons c bars r rs h1 h2 h3 h4 h5⟩
    | succ j => exact ih j

/-- the run from the step of record `i` -/
theorem Real.at (h : Real arith kernel c bars rs) {i : Nat} {r : Record gx gy gz n}
    (hi : rs[i]? = some r) : ∃ c0 bars0, Real arith kernel c0 bars0 (r :: rs.drop (i + 1)) := by
  obtain ⟨c0, bars0, h0⟩ := h.drop i
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
  rw [List.drop_eq_getElem_cons hlt] at h0
  exact ⟨c0, bars0, h0⟩

theorem Real.step (h : Real arith kernel c bars rs) {i : Nat} {r : Record gx gy gz n}
    (hi : rs[i]? = some r) :
    stepLane arith kernel r.step.warp r.step.lane r.before = some r.after := by
  obtain ⟨c0, bars0, h0⟩ := h.at hi
  exact h0.cons_inv.1

/-- the view of a step shows the start memory at a location if no earlier step stores to it -/
theorem Real.rd_start (h : Real arith kernel c bars rs) (l : Loc gx gy gz) :
    ∀ (i : Nat) (r : Record gx gy gz n), rs[i]? = some r → On r l →
      (∀ (j : Nat) (rj : Record gx gy gz n), j < i → rs[j]? = some rj → ¬ Wr arith kernel rj l) →
      rd r l = c.grid.value l := by
  induction h with
  | nil c bars =>
    intro i r hi
    simp at hi
  | cons c bars r0 rs h1 h2 h3 h4 h5 ih =>
    intro i r hi hon hno
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact rd_real h3 l hon
    | succ i =>
      rw [List.getElem?_cons_succ] at hi
      rw [ih i r hi hon (fun j rj hj hrj => hno (j + 1) rj (by omega)
        (by rw [List.getElem?_cons_succ]; exact hrj))]
      exact Classical.byContradiction fun hne =>
        hno 0 r0 (by omega) rfl (value_frame h1 h2 l hne)

/-- the view of a step shows the memory after an earlier step at a location if no step between
them stores to it -/
theorem Real.rd_after (h : Real arith kernel c bars rs) (l : Loc gx gy gz) {i j : Nat}
    {r rw : Record gx gy gz n} (hj : rs[j]? = some rw) (hi : rs[i]? = some r) (hji : j < i)
    (hon : On r l) (honw : On rw l)
    (hno : ∀ (m : Nat) (rm : Record gx gy gz n), j < m → m < i → rs[m]? = some rm → ¬ Wr arith kernel rm l) :
    rd r l = wrv rw l := by
  obtain ⟨c0, bars0, h0⟩ := h.at hj
  obtain ⟨_, _, _, _, h5⟩ := h0.cons_inv
  have hi' : (rs.drop (j + 1))[i - (j + 1)]? = some r := by
    rw [List.getElem?_drop]
    have e : j + 1 + (i - (j + 1)) = i := by omega
    rw [e]
    exact hi
  rw [h5.rd_start l _ r hi' hon (fun m rm hm hrm => hno (j + 1 + m) rm (by omega) (by omega)
    (by rw [List.getElem?_drop] at hrm; exact hrm))]
  exact value_after l honw

/-- a copy that is open at the start and not open after step `i` was completed by a `wait_group`
step not later than step `i` -/
theorem Real.closes (h : Real arith kernel c bars rs) (k : BlockId gx gy gz) (w : Fin n)
    (lane : Fin 32) (id : Nat) (cp : AsyncCopy) :
    ∀ (i : Nat) (rf : Record gx gy gz n), (c.view k).block.copyOpen w lane id cp → rs[i]? = some rf →
      rf.step.block = k → ¬ rf.after.block.copyOpen w lane id cp →
      ∃ (m : Nat) (rm : Record gx gy gz n), m ≤ i ∧ rs[m]? = some rm ∧ rm.step.block = k ∧ rm.step.warp = w ∧
        Waits kernel rm lane cp := by
  induction h with
  | nil c bars =>
    intro i rf _ hi
    simp at hi
  | cons c bars r0 rs h1 h2 h3 h4 h5 ih =>
    intro i rf hopen hi hk hclosed
    by_cases ho : ((c.setBlock r0.step.block r0.after.release).view k).block.copyOpen w lane id cp
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact absurd ((copyOpen_congr w lane id cp
          (congrFun (congrFun (async_after (c := c) k hk) w) lane)).1 ho) hclosed
      | succ i =>
        rw [List.getElem?_cons_succ] at hi
        obtain ⟨m, rm, hm, hrm, hb, hw, hwait⟩ := ih i rf ho hi hk hclosed
        exact ⟨m + 1, rm, by omega, by rw [List.getElem?_cons_succ]; exact hrm, hb, hw, hwait⟩
    · obtain ⟨hb, hw, hwait⟩ := open_frame h1 h2 k w lane id cp hopen ho
      exact ⟨0, r0, by omega, rfl, hb, hw, hwait⟩

/-- a copy that is open after step `j` and not open after the later step `i` of the same block
was completed by a `wait_group` step after `j` and not later than `i` -/
theorem Real.closes_after (h : Real arith kernel c bars rs) {i j : Nat} {rw rf : Record gx gy gz n}
    (hj : rs[j]? = some rw) (hi : rs[i]? = some rf) (hji : j < i)
    (hk : rf.step.block = rw.step.block) (w : Fin n) (lane : Fin 32) (id : Nat) (cp : AsyncCopy)
    (hopen : rw.after.block.copyOpen w lane id cp) (hclosed : ¬ rf.after.block.copyOpen w lane id cp) :
    ∃ (m : Nat) (rm : Record gx gy gz n), j < m ∧ m ≤ i ∧ rs[m]? = some rm ∧ rm.step.block = rw.step.block ∧ rm.step.warp = w ∧
      Waits kernel rm lane cp := by
  obtain ⟨c0, bars0, h0⟩ := h.at hj
  obtain ⟨_, _, _, _, h5⟩ := h0.cons_inv
  have hi' : (rs.drop (j + 1))[i - (j + 1)]? = some rf := by
    rw [List.getElem?_drop]
    have e : j + 1 + (i - (j + 1)) = i := by omega
    rw [e]
    exact hi
  have ho := (copyOpen_congr w lane id cp
    (congrFun (congrFun (async_after (c := c0) (r := rw) rw.step.block rfl) w) lane)).2 hopen
  obtain ⟨m, rm, hm, hrm, hb, hw, hwait⟩ := h5.closes rw.step.block w lane id cp _ rf ho hi' hk hclosed
  rw [List.getElem?_drop] at hrm
  exact ⟨j + 1 + m, rm, by omega, by omega, hrm, hb, hw, hwait⟩

theorem Real.bars_le (h : Real arith kernel c bars rs) :
    ∀ (j : Nat) (r : Record gx gy gz n), rs[j]? = some r → bars r.step.block ≤ r.bars := by
  induction h with
  | nil c bars =>
    intro j r hj
    simp at hj
  | cons c bars r0 rs h1 h2 h3 h4 h5 ih =>
    intro j r hj
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      rw [h4]
      exact Nat.le_refl _
    | succ j =>
      rw [List.getElem?_cons_succ] at hj
      refine Nat.le_trans ?_ (ih j r hj)
      show bars r.step.block ≤ if _ then _ else _
      split
      · exact Nat.le_succ _
      · exact Nat.le_refl _

/-- the number of barrier releases of a block does not decrease -/
theorem Real.bars_mono (h : Real arith kernel c bars rs) :
    ∀ (i j : Nat) (ri rj : Record gx gy gz n), rs[i]? = some ri → rs[j]? = some rj → i ≤ j → ri.step.block = rj.step.block →
      ri.bars ≤ rj.bars := by
  induction h with
  | nil c bars =>
    intro i j ri rj hi
    simp at hi
  | cons c bars r0 rs h1 h2 h3 h4 h5 ih =>
    intro i j ri rj hi hj hij hk
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        exact Nat.le_refl _
      | succ j =>
        rw [List.getElem?_cons_succ] at hj
        rw [h4, hk]
        refine Nat.le_trans ?_ (h5.bars_le j rj hj)
        show bars rj.step.block ≤ if _ then _ else _
        split
        · exact Nat.le_succ _
        · exact Nat.le_refl _
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [List.getElem?_cons_succ] at hi hj
        exact ih i j ri rj hi hj (by omega) hk

end run

end Model.GraphRuns
