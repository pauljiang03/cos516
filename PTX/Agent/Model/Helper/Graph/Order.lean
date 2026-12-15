import Agent.Model.Helper.Graph.LaneSteps
import Agent.Model.Helper.Graph.Events

/-!
The structure of the execution graph of a kernel: the events of a record (`EvAt`,
`mem_graphEvents`), the records of a run with views (`runViews_cons`, `runViews_step`,
`runViews_mono`), and the causal order, which is inside the order of the steps (`causal_ile`).
-/

namespace Model

variable {gx gy gz n : Nat} {arith : Arith} {kernel : List Instr}

theorem gevent_ext {e f : GEvent gx gy gz n} (h1 : e.index = f.index) (h2 : e.lane = f.lane)
    (h3 : e.slot = f.slot) (h4 : e.record = f.record) (h5 : e.access = f.access)
    : e = f := by
  cases e; cases f; simp_all

/-! ### The events of a record -/

/-- `e` is an event of the record `r` -/
def EvAt (arith : Arith) (kernel : List Instr) (r : Record gx gy gz n) (e : GEvent gx gy gz n) : Prop :=
  e.record = r ∧ ∃ instr, laneInstr kernel r.before r.step.warp r.step.lane = some instr ∧
    goL instr (r.before.block.warp r.step.warp e.lane) = true ∧
    (if instr.core.collective = true then
      r.before.together r.step.warp (r.before.pos r.step.warp r.step.lane).pc = true
     else e.lane = r.step.lane) ∧
    (instr.core.accesses arith (r.before.block.view r.step.warp) e.lane)[e.slot]? = some e.access ∧
    e.async = (issuesCopy instr.core)

theorem mem_lanes {r : Record gx gy gz n} {x : Fin 32} :
    x ∈ r.lanes kernel ↔ ∃ instr, laneInstr kernel r.before r.step.warp r.step.lane = some instr ∧
      goL instr (r.before.block.warp r.step.warp x) = true ∧
      (if instr.core.collective = true then
        r.before.together r.step.warp (r.before.pos r.step.warp r.step.lane).pc = true
       else x = r.step.lane) := by
  have hl : ∀ (instr : Instr) (y : Fin 32),
      instr.lanes (r.before.block.view r.step.warp).warp (fun _ => true) y =
      goL instr (r.before.block.warp r.step.warp y) := fun instr y => lanes_all instr _ y
  cases hli : laneInstr kernel r.before r.step.warp r.step.lane with
  | none =>
    have hli' : r.instr kernel = none := hli
    simp [Record.lanes, hli']
  | some instr =>
    have hli' : r.instr kernel = some instr := hli
    unfold Record.lanes
    rw [hli']
    constructor
    · intro h
      refine ⟨instr, rfl, ?_⟩
      by_cases hcl : instr.core.collective = true
      · simp only [hcl, ↓reduceIte] at h ⊢
        by_cases htog :
            r.before.together r.step.warp (r.before.pos r.step.warp r.step.lane).pc = true
        · simp only [htog, ↓reduceIte, List.mem_filter] at h
          exact ⟨by rw [← hl]; exact h.2, htog⟩
        · simp only [htog, Bool.false_eq_true, ↓reduceIte] at h
          cases h
      · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hg : instr.lanes (r.before.block.view r.step.warp).warp (fun _ => true)
            r.step.lane = true
        · simp only [hg, ↓reduceIte, List.mem_singleton] at h
          subst h
          exact ⟨by rw [← hl]; exact hg, rfl⟩
        · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
          cases h
    · rintro ⟨instr', hinj, hgo, hx⟩
      cases hinj
      by_cases hcl : instr.core.collective = true
      · simp only [hcl, ↓reduceIte] at hx ⊢
        simp only [hx, ↓reduceIte, List.mem_filter, List.mem_finRange, true_and]
        rw [hl]; exact hgo
      · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hx ⊢
        subst hx
        rw [hl]
        simp [hgo]

theorem mem_graphEvents {R : List (Record gx gy gz n)} {e : GEvent gx gy gz n} :
    e ∈ graphEvents arith kernel R ↔ R[e.index]? = some e.record ∧ EvAt arith kernel e.record e := by
  rw [GraphRuns.mem_graph, GraphRuns.mem_events]
  constructor
  · rintro ⟨hr, i, hi, hl, ha, _, _, has⟩
    obtain ⟨j, hj, hg, hx⟩ := mem_lanes.mp hl
    have hi' : laneInstr kernel e.record.before e.record.step.warp e.record.step.lane = some i := hi
    cases Option.some.inj (hi'.symm.trans hj)
    exact ⟨hr, rfl, i, hi', hg, hx, ha, has⟩
  · rintro ⟨hr, _, i, hi, hg, hx, ha, has⟩
    exact ⟨hr, i, hi, mem_lanes.mpr ⟨i, hi, hg, hx⟩, ha, rfl, rfl, has⟩

/-- the access of an event is an access of its step -/
theorem evAt_laneEv {r : Record gx gy gz n} {e : GEvent gx gy gz n} (h : EvAt arith kernel r e) :
    e.access ∈ laneEv arith kernel r.before r.step.warp r.step.lane e.lane := by
  obtain ⟨_, instr, hli, hgo, hx, hacc, _⟩ := h
  exact mem_laneEv.2 ⟨instr, hli, hgo, hx, List.mem_of_getElem? hacc⟩

/-- each access of a step is the access of an event -/
theorem laneEv_event {R : List (Record gx gy gz n)} {r : Record gx gy gz n} {i : Nat}
    (hr : R[i]? = some r) {x : Fin 32} {acc : Access}
    (h : acc ∈ laneEv arith kernel r.before r.step.warp r.step.lane x) :
    ∃ e, e ∈ graphEvents arith kernel R ∧ e.index = i ∧ e.record = r ∧ e.lane = x ∧ e.access = acc ∧
      ∃ instr, laneInstr kernel r.before r.step.warp r.step.lane = some instr ∧
        e.async = (issuesCopy instr.core) := by
  obtain ⟨instr, hli, hgo, hx, hacc⟩ := mem_laneEv.1 h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hacc
  refine ⟨{ index := i, lane := x, slot := j, record := r, access := acc },
    ?_, rfl, rfl, rfl, rfl, instr, hli, access_async hacc⟩
  exact mem_graphEvents.2 ⟨hr, rfl, instr, hli, hgo, hx, hj, access_async hacc⟩

/-! ### The records of a run with views -/

theorem runViews_cons {s : LaneStep gx gy gz n} {rest : List (LaneStep gx gy gz n)}
    {c : GLC gx gy gz n} {bars : BlockId gx gy gz → Nat} {rs : List (Record gx gy gz n)}
    (h : runViews arith kernel (s :: rest) c bars = some rs) :
    ∃ b rs', stepLane arith kernel s.warp s.lane (c.see s) = some b ∧
      runViews arith kernel rest (c.setBlock s.block b.release)
        (fun j => if j = s.block ∧ b.atBarrier = true then bars j + 1 else bars j) = some rs' ∧
      rs = { step := s, before := c.see s, after := b, bars := bars s.block } :: rs' := by
  simp only [runViews] at h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨rs', hr, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨b, rs', hb, hr, rfl⟩

/-- each record has the result of its step -/
theorem runViews_step : ∀ (steps : List (LaneStep gx gy gz n)) (c : GLC gx gy gz n)
    (bars : BlockId gx gy gz → Nat) (rs : List (Record gx gy gz n)),
    runViews arith kernel steps c bars = some rs →
    ∀ r, r ∈ rs → stepLane arith kernel r.step.warp r.step.lane r.before = some r.after := by
  intro steps
  induction steps with
  | nil =>
    intro c bars rs h r hr
    simp only [runViews, Option.some.injEq] at h
    subst h
    cases hr
  | cons s rest ih =>
    intro c bars rs h r hr
    obtain ⟨b, rs', hb, hrest, rfl⟩ := runViews_cons h
    rcases List.mem_cons.1 hr with rfl | hr'
    · exact hb
    · exact ih _ _ _ hrest r hr'

/-- the number of barriers of a record is not less than the number at the start -/
theorem runViews_lb : ∀ (steps : List (LaneStep gx gy gz n)) (c : GLC gx gy gz n)
    (bars : BlockId gx gy gz → Nat) (rs : List (Record gx gy gz n)),
    runViews arith kernel steps c bars = some rs →
    ∀ r, r ∈ rs → bars r.step.block ≤ r.bars := by
  intro steps
  induction steps with
  | nil =>
    intro c bars rs h r hr
    simp only [runViews, Option.some.injEq] at h
    subst h
    cases hr
  | cons s rest ih =>
    intro c bars rs h r hr
    obtain ⟨b, rs', hb, hrest, rfl⟩ := runViews_cons h
    rcases List.mem_cons.1 hr with rfl | hr'
    · exact Nat.le_refl _
    · have := ih _ _ _ hrest r hr'
      by_cases hc : r.step.block = s.block ∧ b.atBarrier = true
      · simp only [hc, and_self, ↓reduceIte] at this
        rw [hc.1]; omega
      · simp only [hc, ↓reduceIte] at this
        exact this

/-- the number of barriers of a block does not decrease along the records -/
theorem runViews_mono : ∀ (steps : List (LaneStep gx gy gz n)) (c : GLC gx gy gz n)
    (bars : BlockId gx gy gz → Nat) (rs : List (Record gx gy gz n)),
    runViews arith kernel steps c bars = some rs →
    ∀ (i j : Nat) (ri rj : Record gx gy gz n), rs[i]? = some ri → rs[j]? = some rj → i ≤ j →
      ri.step.block = rj.step.block → ri.bars ≤ rj.bars := by
  intro steps
  induction steps with
  | nil =>
    intro c bars rs h i j ri rj hi
    simp only [runViews, Option.some.injEq] at h
    subst h
    simp at hi
  | cons s rest ih =>
    intro c bars rs h i j ri rj hi hj hij hblk
    obtain ⟨b, rs', hb, hrest, rfl⟩ := runViews_cons h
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
        have := runViews_lb _ _ _ _ hrest rj (List.mem_of_getElem? hj)
        have hblk' : s.block = rj.step.block := hblk
        show bars s.block ≤ rj.bars
        by_cases hc : rj.step.block = s.block ∧ b.atBarrier = true
        · simp only [hc, and_self, ↓reduceIte] at this
          omega
        · simp only [hc, ↓reduceIte] at this
          rw [hblk']; exact this
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [List.getElem?_cons_succ] at hi hj
        exact ih _ _ _ hrest i j ri rj hi hj (by omega) hblk

/-! ### The graph -/

section graph

variable {start : Grid gx gy gz n} {R : List (Record gx gy gz n)}
  {rf : Loc gx gy gz → Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop}
  {co : Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop}

theorem g_reads {e : GEvent gx gy gz n} {b : Loc gx gy gz} :
    (graph arith kernel start R rf co).reads (some e) b ↔
      e ∈ graphEvents arith kernel R ∧ e.access.write = false ∧ e.touches b := Iff.rfl

theorem g_writes {e : GEvent gx gy gz n} {b : Loc gx gy gz} :
    (graph arith kernel start R rf co).writes (some e) b ↔
      e ∈ graphEvents arith kernel R ∧ e.access.write = true ∧ e.touches b := Iff.rfl

theorem g_po {e f : GEvent gx gy gz n} :
    (graph arith kernel start R rf co).po (some e) (some f) ↔
      e ∈ graphEvents arith kernel R ∧ f ∈ graphEvents arith kernel R ∧ e.before f := Iff.rfl

theorem g_sync {e f : GEvent gx gy gz n} :
    (graph arith kernel start R rf co).sync (some e) (some f) ↔
      e ∈ graphEvents arith kernel R ∧ f ∈ graphEvents arith kernel R ∧ e.barrier R f := Iff.rfl

theorem g_po_none {f : GEvent gx gy gz n} (h : f ∈ graphEvents arith kernel R) :
    (graph arith kernel start R rf co).causal none (some f) :=
  Execution.causal.po (show (graph arith kernel start R rf co).po none (some f) from h)

theorem conflict_some {e f : GEvent gx gy gz n}
    (h : (graph arith kernel start R rf co).conflict (some e) (some f)) :
    e ∈ graphEvents arith kernel R ∧ f ∈ graphEvents arith kernel R ∧
      ∃ b, e.touches b ∧ f.touches b ∧ (e.access.write = true ∨ f.access.write = true) := by
  obtain ⟨b, ⟨hw, hr | hw'⟩ | ⟨hr, hw⟩⟩ := h
  · obtain ⟨h1, h2, h3⟩ := g_writes.1 hw
    obtain ⟨k1, _, k3⟩ := g_reads.1 hr
    exact ⟨h1, k1, b, h3, k3, Or.inl h2⟩
  · obtain ⟨h1, h2, h3⟩ := g_writes.1 hw
    obtain ⟨k1, _, k3⟩ := g_writes.1 hw'
    exact ⟨h1, k1, b, h3, k3, Or.inl h2⟩
  · obtain ⟨h1, _, h3⟩ := g_reads.1 hr
    obtain ⟨k1, k2, k3⟩ := g_writes.1 hw
    exact ⟨h1, k1, b, h3, k3, Or.inr k2⟩

theorem overlap_of_touch {e f : GEvent gx gy gz n} {b : Loc gx gy gz} (he : e.touches b)
    (hf : f.touches b) : e.access.range.overlap f.access.range := by
  cases b with
  | shared k a => exact Or.inl ⟨a, he.2, hf.2⟩
  | global a => exact Or.inr ⟨a, he, hf⟩

/-- the order of the steps, with the initial event first -/
def ile (a b : Option (GEvent gx gy gz n)) : Prop :=
  match a, b with
  | none, _ => True
  | some _, none => False
  | some e, some f => e.index ≤ f.index

theorem ile_trans {a b c : Option (GEvent gx gy gz n)} (h1 : ile a b) (h2 : ile b c) :
    ile a c := by
  cases a with
  | none => cases c <;> trivial
  | some e =>
    cases b with
    | none => exact False.elim h1
    | some f =>
      cases c with
      | none => exact False.elim h2
      | some g => exact Nat.le_trans h1 h2

/-- the causal order is inside the order of the steps -/
theorem causal_ile
    (hmono : ∀ (i j : Nat) (ri rj : Record gx gy gz n), R[i]? = some ri → R[j]? = some rj → i ≤ j →
      ri.step.block = rj.step.block → ri.bars ≤ rj.bars)
    {a b : Option (GEvent gx gy gz n)} (h : (graph arith kernel start R rf co).causal a b) : ile a b := by
  induction h with
  | @po a b hpo =>
    cases a with
    | none => cases b <;> trivial
    | some e =>
      cases b with
      | none => exact False.elim hpo
      | some f =>
        obtain ⟨_, _, _, hb⟩ := g_po.1 hpo
        rcases hb with ⟨_, h | ⟨h, _⟩⟩ | ⟨_, h, _⟩
        · exact Nat.le_of_lt h
        · exact Nat.le_of_eq h
        · exact Nat.le_of_lt h
  | @sync a b hs =>
    cases a with
    | none => exact False.elim hs
    | some e =>
      cases b with
      | none => exact False.elim hs
      | some f =>
        obtain ⟨he, hf, hblk, _, r, _, _, _, hlt1, hlt2, _⟩ := g_sync.1 hs
        refine Nat.le_of_lt (Nat.lt_of_not_le fun hle => ?_)
        have := hmono f.index e.index f.record e.record (mem_graphEvents.1 hf).1
          (mem_graphEvents.1 he).1 hle hblk.symm
        omega
  | trans _ _ ih1 ih2 => exact ile_trans ih1 ih2

theorem causal_index
    (hmono : ∀ (i j : Nat) (ri rj : Record gx gy gz n), R[i]? = some ri → R[j]? = some rj → i ≤ j →
      ri.step.block = rj.step.block → ri.bars ≤ rj.bars)
    {e f : GEvent gx gy gz n} (h : (graph arith kernel start R rf co).causal (some e) (some f)) :
    e.index ≤ f.index := causal_ile hmono h

/-- a causal path from an async event starts with a `po` edge -/
theorem causal_async_first {a y : Option (GEvent gx gy gz n)}
    (h : (graph arith kernel start R rf co).causal a y) :
    ∀ e, a = some e → e.async = true →
      ∃ g, g ∈ graphEvents arith kernel R ∧ e.before g ∧
        (y = some g ∨ (graph arith kernel start R rf co).causal (some g) y) := by
  induction h with
  | @po a y hpo =>
    intro e ha has
    subst ha
    cases y with
    | none => exact False.elim hpo
    | some f =>
      obtain ⟨_, hf, hb⟩ := g_po.1 hpo
      exact ⟨f, hf, hb, Or.inl rfl⟩
  | @sync a y hs =>
    intro e ha has
    subst ha
    cases y with
    | none => exact False.elim hs
    | some f =>
      obtain ⟨_, _, _, hf, _⟩ := g_sync.1 hs
      rw [hf] at has
      cases has
  | @trans a m y _ h2 ih1 _ =>
    intro e ha has
    obtain ⟨g, hg, hb, hy⟩ := ih1 e ha has
    refine ⟨g, hg, hb, Or.inr ?_⟩
    rcases hy with rfl | hy
    · exact h2
    · exact Execution.causal.trans hy h2

end graph

/-! ### Events of a `cp.async` -/

theorem two_slot {α : Type} {A B acc : α} {i : Nat} (h : [A, B][i]? = some acc) :
    (i = 0 ∧ acc = A) ∨ (i = 1 ∧ acc = B) := by
  match i, h with
  | 0, h => exact Or.inl ⟨rfl, by simpa using h.symm⟩
  | 1, h => exact Or.inr ⟨rfl, by simpa using h.symm⟩
  | i + 2, h => simp at h

/-- an async event has a copy; its access is the load of the copy, or the store to the
destination of the copy -/
theorem async_event {r : Record gx gy gz n} {e : GEvent gx gy gz n}
    (hstep : stepLane arith kernel r.step.warp r.step.lane r.before = some r.after)
    (hev : EvAt arith kernel r e) (has : e.async = true) :
    e.lane = r.step.lane ∧ ∃ c : AsyncCopy × Nat, e.copy = c.2 ∧
      AOpen (r.after.block.async r.step.warp r.step.lane) c ∧
      ((e.slot = 0 ∧ e.access.kind = AccessKind.copyLoad ∧ e.access.write = false ∧
          ∀ a, ¬ e.access.range.hasShared a) ∨
        (e.slot = 1 ∧ e.access = c.1.issue)) := by
  obtain ⟨hrec, instr, hli, hgo, hx, hacc, hcp⟩ := hev
  rw [has] at hcp
  obtain ⟨dst, src, srcSize, hcore⟩ := issues_eq hcp.symm
  have hnc : instr.core.collective = false := by rw [hcore]; rfl
  rw [ite_eq_right (by simp [hnc])] at hx
  rw [hx] at hgo hacc
  have hasync := stepLane_copy hstep hli hgo hcore
  refine ⟨hx, (startCopy dst src srcSize (r.before.block.view r.step.warp) r.step.lane,
    (r.before.block.async r.step.warp r.step.lane).issued), ?_, ?_, ?_⟩
  · unfold GEvent.copy
    rw [hrec, hx]
  · rw [hasync]
    unfold AOpen; rw [open_add]; exact List.mem_append_right _ List.mem_cons_self
  · rw [hcore, Instr.accesses] at hacc
    rcases two_slot hacc with ⟨h0, h⟩ | ⟨h1, h⟩
    · left
      refine ⟨h0, ?_, ?_, ?_⟩
      · rw [h]; rfl
      · rw [h]; rfl
      · intro a; rw [h]; exact id
    · right
      exact ⟨h1, h⟩

end Model
