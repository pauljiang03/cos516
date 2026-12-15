import Agent.Model.Helper.Graph.LaneSteps

namespace Model

variable {gx gy gz n : Nat} {arith : Arith} {kernel : List Instr}

theorem closeLog_mem2 {c : Config n} {L : List (Event n)} {e' : Event n} (h : e' ∈ closeLog c L) :
    ∃ e, e ∈ L ∧ e'.warp = e.warp ∧ e'.lane = e.lane ∧ e'.access = e.access ∧
      (e' = e ∨ (e'.closed = true ∧ e.access.kind ≠ AccessKind.copyLoad)) := by
  unfold closeLog at h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  refine ⟨e, he, ?_⟩
  split
  · next hc => exact ⟨rfl, rfl, rfl, Or.inr ⟨rfl, hc.2⟩⟩
  · exact ⟨rfl, rfl, rfl, Or.inl rfl⟩

theorem mem_closeLog {c : Config n} {L : List (Event n)} {e : Event n} (h : e ∈ L) :
    ∃ cl, ({ warp := e.warp, lane := e.lane, access := e.access, closed := cl } : Event n) ∈
      closeLog c L := by
  unfold closeLog
  by_cases hc : (c.pos e.warp).status = Status.waiting ∧ e.access.kind ≠ AccessKind.copyLoad
  · refine ⟨true, List.mem_map.2 ⟨e, h, ?_⟩⟩
    split
    · rfl
    · contradiction
  · refine ⟨e.closed, List.mem_map.2 ⟨e, h, ?_⟩⟩
    split
    · contradiction
    · rfl

/-- induction on the traces of the warp model -/
theorem trace_ind {start : Grid gx gy gz n}
    (P : GridConfig gx gy gz n → (BlockId gx gy gz → List (Event n)) → Prop)
    (h0 : P (GridConfig.start start) (fun _ => []))
    (hs : ∀ sched wc lg k w b,
      traceGrid arith kernel sched (GridConfig.start start) (fun _ => []) = some (wc, lg) →
      P wc lg → stepWarp arith kernel w (wc.view k) = some b →
      P (wc.setBlock k b.release) (fun j =>
        if j = k then
          (if b.atBarrier then closeLog b (lg k ++ warpEvents arith kernel w (wc.view k))
           else lg k ++ warpEvents arith kernel w (wc.view k))
        else lg j)) :
    ∀ sched c log,
      traceGrid arith kernel sched (GridConfig.start start) (fun _ => []) = some (c, log) →
      P c log := by
  intro sched
  induction sched using rev_ind with
  | h0 =>
    intro c log h
    simp only [traceGrid, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact h0
  | hs s x ih =>
    obtain ⟨k, w⟩ := x
    intro c log h
    obtain ⟨wc, lg, b, h1, hb, _⟩ := trace_snoc h
    have h2 := trace_ext h1 hb
    rw [h] at h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact hs s wc lg k w b h1 (ih wc lg h1) hb

theorem warpEvents_pos {c : Config n} {w : Fin n} {e : Event n}
    (h : e ∈ warpEvents arith kernel w c) : e.warp = w ∧ e.closed = false := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := (mem_warpEvents _ _ _ _ _).1 h
  exact ⟨rfl, rfl⟩

/-- facts on the log of a trace: an event of a copy load is never closed (and is a load); an
event on the destination of an open copy is closed, or is an event of the lane of the copy -/
theorem write_align_eq {I : Instr} {s s' : State} {x x' : Fin 32} {a a' : Access}
    (h : a ∈ I.accesses arith s x) (h' : a' ∈ I.accesses arith s' x') (hw : a.write = true)
    (hw' : a'.write = true) : a.align = a'.align := by
  cases I <;>
    first
    | (simp [Instr.accesses] at h; done)
    | (simp only [Instr.accesses, List.mem_singleton] at h h'
       subst h; subst h'; rfl)
    | (simp only [Instr.accesses, List.mem_cons, List.not_mem_nil,
        or_false] at h h'
       rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;>
         first
         | rfl
         | (simp [State.load, copySource, Access.write] at hw; done)
         | (simp [State.load, copySource, Access.write] at hw'; done))
    | (simp only [Instr.accesses, ldmatrixAccesses, List.mem_flatMap, List.mem_map] at h
       obtain ⟨_, _, _, _, rfl⟩ := h
       simp [State.load, Access.write] at hw; done)
    | (simp only [Instr.accesses, List.mem_map] at h h'
       obtain ⟨_, _, rfl⟩ := h
       obtain ⟨_, _, rfl⟩ := h'
       rfl)

def TraceOK (wc : GridConfig gx gy gz n) (log : BlockId gx gy gz → List (Event n)) : Prop :=
  (∀ k e, e ∈ log k → e.access.kind = AccessKind.copyLoad → e.closed = false ∧ e.access.write = false) ∧
  (∀ k v x c, AOpen ((wc.view k).block.async v x) c → ∀ e, e ∈ log k →
    e.access.range.overlap (Range.shared c.1.dst 16) →
    e.closed = true ∨ (e.warp = v ∧ e.lane = x))

/-- a copy opens only in a `cp.async` of its lane, and the step has the store event of the copy -/
theorem stepWarp_open {c b : Config n} {w v : Fin n} {x : Fin 32} {cp : AsyncCopy × Nat}
    (hb : stepWarp arith kernel w c = some b) (h1 : ¬ AOpen (c.block.async v x) cp)
    (h2 : AOpen (b.block.async v x) cp) :
    v = w ∧ (⟨w, x, cp.1.issue, false⟩ : Event n) ∈
      warpEvents arith kernel w c ∧
      ∃ instr, kernel[(c.pos w).pc]? = some instr ∧ (issuesCopy instr.core) = true := by
  by_cases hrun : (c.pos w).status = Status.running
  · obtain ⟨instr, ctl, p, hins, hctl, hp, rfl⟩ := stepWarp_cases hrun hb
    by_cases hv : v = w
    · subst hv
      refine ⟨rfl, ?_⟩
      have ha : (c.setWarp v p (step arith instr (c.block.view v))).block.async v x =
          (step arith instr (c.block.view v)).async x := by
        simp [Config.setWarp, Block.update]
      rw [ha] at h2
      unfold step at h2
      rw [async_step] at h2

      by_cases hl : instr.lanes (c.block.view v).warp (fun _ => true) x = true
      · simp only [hl, ↓reduceIte] at h2
        obtain ⟨dst, src, sz, hcore, hcp⟩ := asyncNext_open h1 h2
        refine ⟨(mem_warpEvents _ _ _ _ _).2 ⟨hrun, instr, hins, x, hl, _, ?_, rfl⟩,instr, hins, by rw [hcore]; rfl⟩
        rw [hcore, hcp]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · simp only [hl] at h2
        exact absurd h2 h1
    · exfalso
      apply h1
      have : (c.setWarp w p (step arith instr (c.block.view w))).block.async v = c.block.async v := by
        simp [Config.setWarp, Block.update, hv]

      rw [this] at h2
      exact h2
  · rw [stepWarp_not_running _ _ _ _ hrun] at hb
    cases hb
    exact absurd h2 h1

theorem view_setBlock_async (c : GridConfig gx gy gz n) (k : BlockId gx gy gz) (b : Config n)
    (j : BlockId gx gy gz) :
    ((c.setBlock k b).view j).block.async =
      if j = k then b.block.async else (c.view j).block.async := by
  by_cases hj : j = k <;> simp [GridConfig.setBlock, GridConfig.view, Grid.update, Grid.view, hj]

theorem traceOK_of_raceFree {start : Grid gx gy gz n} (hrf : gridRaceFree arith kernel start) :
    ∀ sched c log,
      traceGrid arith kernel sched (GridConfig.start start) (fun _ => []) = some (c, log) →
      TraceOK c log := by
  apply trace_ind
  · exact ⟨fun _ _ he => (by cases he), fun _ _ _ _ _ _ he => (by cases he)⟩
  · intro sched wc lg k w b h1 ih hb
    obtain ⟨hr1, _⟩ := hrf sched wc lg h1 k w b hb
    obtain ⟨ia, ib⟩ := ih
    have ha : ∀ e, e ∈ lg k ++ warpEvents arith kernel w (wc.view k) → e.access.kind = AccessKind.copyLoad →
        e.closed = false ∧ e.access.write = false := by
      intro e he hc
      rcases List.mem_append.1 he with he | he
      · exact ia k e he hc
      · refine ⟨(warpEvents_pos he).2, ?_⟩
        unfold Access.write; rw [hc]

    have hbb : ∀ v x c, AOpen (b.block.async v x) c → ∀ e,
        e ∈ lg k ++ warpEvents arith kernel w (wc.view k) →
        e.access.range.overlap (Range.shared c.1.dst 16) →
        e.closed = true ∨ (e.warp = v ∧ e.lane = x) := by
      intro v x c hopen e he hov
      by_cases hbefore : AOpen ((wc.view k).block.async v x) c
      · rcases List.mem_append.1 he with he | he
        · exact ib k v x c hbefore e he hov
        · exact absurd (Or.inr (Or.inr ⟨e, v, x, c.2, c.1, he, hbefore, hopen, hov⟩)) hr1
      · obtain ⟨rfl, hg, instr, hins, hcp⟩ := stepWarp_open hb hbefore hopen
        rcases List.mem_append.1 he with he | he
        · have hcf : e.conflict
              (⟨v, x, c.1.issue, false⟩ : Event n) :=
            ⟨hov, Or.inr rfl⟩
          have hord : e.ordered
              (⟨v, x, c.1.issue, false⟩ : Event n) :=
            Classical.byContradiction fun hno => hr1 (Or.inl ⟨e, _, he, hg, hcf, hno⟩)
          rcases hord with ⟨h1, h2, _⟩ | h
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inl h
        · by_cases hl : e.lane = x
          · exact Or.inr ⟨(warpEvents_pos he).1, hl⟩
          · refine (hr1 (Or.inr (Or.inl ⟨e, _, he, hg, hl, ⟨hov, Or.inr rfl⟩, fun hs => ?_⟩))).elim
            cases hs.2.1

    refine ⟨fun j e he hc => ?_, fun j v x c hopen e he hov => ?_⟩
    · by_cases hj : j = k
      · subst hj
        simp only [↓reduceIte] at he
        cases hab : b.atBarrier
        · rw [hab] at he
          simp only [Bool.false_eq_true, ↓reduceIte] at he
          exact ha e he hc
        · rw [hab] at he
          simp only [↓reduceIte] at he
          obtain ⟨e0, he0, _, _, hacc, hor⟩ := closeLog_mem2 he
          rcases hor with heq | ⟨_, hcopy⟩
          · rw [heq]
            rw [heq] at hc
            exact ha _ he0 hc
          · rw [hacc] at hc
            exact absurd hc hcopy
      · simp only [hj, ↓reduceIte] at he
        exact ia j e he hc
    · have hasync := view_setBlock_async wc k b.release j
      rw [hasync] at hopen
      by_cases hj : j = k
      · subst hj
        simp only [↓reduceIte] at hopen he
        rw [release_block] at hopen
        cases hab : b.atBarrier
        · rw [hab] at he
          simp only [Bool.false_eq_true, ↓reduceIte] at he
          exact hbb v x c hopen e he hov
        · rw [hab] at he
          simp only [↓reduceIte] at he
          obtain ⟨e0, he0, hw, hl, hacc, hor⟩ := closeLog_mem2 he
          rcases hor with heq | ⟨hcl, _⟩
          · rw [heq]
            rw [heq] at hov
            exact hbb v x c hopen _ he0 hov
          · exact Or.inl hcl
      · simp only [hj, ↓reduceIte] at hopen he
        exact ib j v x c hopen e he hov

/-! ### Copies in catch-up runs -/

/-- a copy closes in a step of a catch-up run only if the step has the store event of the copy -/
theorem StepOK.close {log : BlockId gx gy gz → List (Event n)} {y : PStep gx gy gz n}
    {h h1 : GLC gx gy gz n} (hok : StepOK arith kernel log y h h1) {k : BlockId gx gy gz}
    {v : Fin n} {x : Fin 32} {c : AsyncCopy × Nat} (h1o : AOpen (h.grid.async k v x) c)
    (h2o : ¬ AOpen (h1.grid.async k v x) c) :
    y.k = k ∧ y.w = v ∧ y.dom k v x ∧ c.1.complete ∈ y.ev x := by
  by_cases hd : y.dom k v x
  · have fr := hok.frame (k := k) (w := v) (l := x)
    obtain ⟨F, hf, hj, hrun, ⟨instr, hi, hcoll⟩, hcall, hdat, _⟩ := hok
    obtain ⟨hk, hv, hx⟩ := hd
    subst hk; subst hv
    refine ⟨rfl, rfl, ⟨rfl, rfl, hx⟩, ?_⟩
    have hev := (hdat instr hi x ⟨rfl, rfl, hx⟩).1
    have key : ∀ (S : State) (act : Fin 32 → Bool),
        (∀ z, act z = true → act z = true) →
        h1.grid.async y.k y.w x = (stepActive arith act instr (gget h.grid y.k y.w)).async x →
        instr.lanes (gget h.grid y.k y.w).warp act x = goL instr (h.grid.warp y.k y.w x) →
        c.1.complete ∈ y.ev x := by
      intro S act _ hasync hl
      rw [hasync, async_step, hl] at h2o
      by_cases hgo : goL instr (h.grid.warp y.k y.w x) = true
      · simp only [hgo, ↓reduceIte] at h2o
        obtain ⟨m, hcore, hdone, _⟩ := asyncNext_close (c := c.1) (id := c.2) (x := x) (s := gget h.grid y.k y.w) h1o h2o
        rw [hev]
        unfold evAt
        simp only [hgo, ↓reduceIte]
        rw [hcore]
        show _ ∈ (Instr.cp_async_wait_group m).accesses arith (gget h.grid y.k y.w) x
        rw [Instr.accesses]
        exact List.mem_map.2 ⟨c.1, hdone, rfl⟩
      · simp only [hgo] at h2o
        exact absurd h1o h2o
    cases hcy : y.coll
    · have hnc : instr.core.collective = false := by rw [← hcoll]; exact hcy
      have hxl : x = y.l := by
        rcases hx with hx | hx
        · exact hx
        · rw [hcy] at hx; cases hx
      subst hxl
      have hraw := rawStep_single arith kernel h y.k y.w y.l instr (hrun y.l (dom_self y)).1 hi hnc
      rw [hf.1] at hraw
      obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.1 hraw.symm
      refine key (gget h.grid y.k y.w) (fun z => decide (z = y.l)) (fun _ hz => hz) ?_ ?_
      · rw [← hp]
        show (gput h.grid y.k y.w _).async y.k y.w y.l = _
        rw [gput_async]
        simp
      · rw [lanes_eq]
        simp
        rfl
    · have hcl : instr.core.collective = true := by rw [← hcoll]; exact hcy
      have hraw := rawStep_coll arith kernel h y.k y.w y.l instr (hrun y.l (dom_self y)).1 hi hcl
        (hcall hcy)
      rw [hf.1] at hraw
      obtain ⟨_, _, hp⟩ := Option.map_eq_some_iff.1 hraw.symm
      refine key (gget h.grid y.k y.w) (fun _ => true) (fun _ hz => hz) ?_ ?_
      · rw [← hp]
        show (gput h.grid y.k y.w _).async y.k y.w x = _
        rw [gput_async]
        simp
        rfl
      · rw [lanes_eq]
        simp
        rfl
  · exact absurd ((hok.frame hd).2.2 ▸ h1o) h2o

theorem Catch.close {log : BlockId gx gy gz → List (Event n)} {cs : List (PStep gx gy gz n)}
    {h t : GLC gx gy gz n} (hc : Catch arith kernel log cs h t) {k : BlockId gx gy gz} {v : Fin n}
    {x : Fin 32} {c : AsyncCopy × Nat} (h1 : AOpen (h.grid.async k v x) c) :
    AOpen (t.grid.async k v x) c ∨
      ∃ y, y ∈ cs ∧ y.k = k ∧ y.w = v ∧ y.dom k v x ∧
        c.1.complete ∈ y.ev x := by
  induction hc with
  | nil h => exact Or.inl h1
  | @cons y cs h hm t hok _ ih =>
    by_cases h2 : AOpen (hm.grid.async k v x) c
    · rcases ih h2 with r | ⟨y', hy', r⟩
      · exact Or.inl r
      · exact Or.inr ⟨y', by simp [hy'], r⟩
    · exact Or.inr ⟨y, by simp, hok.close h1 h2⟩

/-! ### The invariant -/

/-- conditions on the steps of the catch-up run -/
structure PendOK (log : BlockId gx gy gz → List (Event n)) (cs : List (PStep gx gy gz n))
    (H : Hist gx gy gz n) : Prop where
  /-- the accesses of the steps are events of the log that are not closed -/
  ev : ∀ y, y ∈ cs → ∀ x, y.dom y.k y.w x → ∀ acc, acc ∈ y.ev x →
    ({ warp := y.w, lane := x, access := acc, closed := false } : Event n) ∈ log y.k
  /-- no write to bytes that a `cp.async` of the lane has read (in a step that is done) -/
  exec : ∀ y, y ∈ cs → ∀ x, y.dom y.k y.w x → ∀ acc, acc ∈ y.ev x → ∀ a0,
    H.all y.k y.w x a0 → a0.kind = AccessKind.copyLoad → a0.range.overlap acc.range → acc.write = true → False
  /-- no write to bytes that a `cp.async` of the lane has read (in a step of the run) -/
  pair : cs.Pairwise (fun y1 y2 => ∀ x, y1.dom y2.k y2.w x → y2.dom y2.k y2.w x →
    ∀ a1, a1 ∈ y1.ev x → a1.kind = AccessKind.copyLoad → ∀ a2, a2 ∈ y2.ev x → a1.range.overlap a2.range →
      a2.write = true → False)
  /-- no access to the destination of a copy of the lane that is open before and after the step -/
  own : ∀ y, y ∈ cs → ∀ x, y.dom y.k y.w x → ∀ acc, acc ∈ y.ev x → ∀ c,
    AOpen (y.asB x) c → AOpen (y.asA x) c → ¬ acc.range.overlap (Range.shared c.1.dst 16)

  /-- a conflict between accesses of two steps of different lanes of a block: the steps are not
  `cp.async` and the accesses have the same alignment -/
  kind : cs.Pairwise (fun y1 y2 => ∀ x1 x2 a1 a2, y1.dom y1.k y1.w x1 → y2.dom y2.k y2.w x2 →
    a1 ∈ y1.ev x1 → a2 ∈ y2.ev x2 → y1.k = y2.k → ¬ (y1.w = y2.w ∧ x1 = x2) →
    a1.range.overlap a2.range → (a1.write = true ∨ a2.write = true) →
    cpyOf (y1.ev x1) = false ∧ cpyOf (y2.ev x2) = false ∧ a1.align = a2.align ∧ a1.data = a2.data)
  /-- a conflict between an open access and an access of a step of a different lane: the steps
  are not `cp.async` and the accesses have the same alignment -/
  kindH : ∀ y, y ∈ cs → ∀ x acc, y.dom y.k y.w x → acc ∈ y.ev x → ∀ w' x' a0 c0,
    H.cur y.k w' x' a0 c0 → ¬ (w' = y.w ∧ x' = x) → a0.range.overlap acc.range →
    (a0.write = true ∨ acc.write = true) →
    c0 = false ∧ cpyOf (y.ev x) = false ∧ a0.align = acc.align ∧ a0.data = acc.data

/-- the accesses of the history are events of the log -/
def HistOK (log : BlockId gx gy gz → List (Event n)) (H : Hist gx gy gz n) : Prop :=
  (∀ k w x acc, H.all k w x acc →
    ∃ cl, ({ warp := w, lane := x, access := acc, closed := cl } : Event n) ∈ log k) ∧
  (∀ k w x acc c, H.cur k w x acc c →
    ({ warp := w, lane := x, access := acc, closed := false } : Event n) ∈ log k)

theorem PendOK.anti {log : BlockId gx gy gz → List (Event n)} {cs : List (PStep gx gy gz n)}
    {H H' : Hist gx gy gz n} (hP : PendOK log cs H)
    (h : ∀ k w x a, H'.all k w x a → H.all k w x a)
    (h2 : ∀ k w x a c, H'.cur k w x a c → H.cur k w x a c) : PendOK log cs H' :=
  ⟨hP.ev, fun y hy x hx acc hacc a0 ha0 => hP.exec y hy x hx acc hacc a0 (h _ _ _ _ ha0),
    hP.pair, hP.own, hP.kind,

    fun y hy x acc hd hacc w' x' a0 c0 hc =>
      hP.kindH y hy x acc hd hacc w' x' a0 c0 (h2 _ _ _ _ _ hc)⟩

theorem PendOK.mono {log log' : BlockId gx gy gz → List (Event n)}
    {cs : List (PStep gx gy gz n)} {H : Hist gx gy gz n} (hP : PendOK log cs H)
    (hm : ∀ y, y ∈ cs → ∀ e, e ∈ log y.k → e ∈ log' y.k) : PendOK log' cs H :=
  ⟨fun y hy x hx acc hacc => hm y hy _ (hP.ev y hy x hx acc hacc), hP.exec, hP.pair, hP.own,
    hP.kind, hP.kindH⟩

theorem HistOK.anti {log : BlockId gx gy gz → List (Event n)} {H H' : Hist gx gy gz n}
    (hH : HistOK log H) (h1 : ∀ k w x a, H'.all k w x a → H.all k w x a)
    (h2 : ∀ k w x a c, H'.cur k w x a c → H.cur k w x a c) : HistOK log H' :=
  ⟨fun k w x a ha => hH.1 k w x a (h1 _ _ _ _ ha),
    fun k w x a c ha => hH.2 k w x a c (h2 _ _ _ _ _ ha)⟩

theorem HistOK.mono {log log' : BlockId gx gy gz → List (Event n)} {H : Hist gx gy gz n}
    (hH : HistOK log H) (hm : ∀ j e, e ∈ log j → e ∈ log' j) : HistOK log' H :=
  ⟨fun k w x a ha => by obtain ⟨cl, h⟩ := hH.1 k w x a ha; exact ⟨cl, hm _ _ h⟩,
    fun k w x a c ha => hm _ _ (hH.2 k w x a c ha)⟩

theorem next_nil_all {H : Hist gx gy gz n} {k : BlockId gx gy gz} {w : Fin n}
    {ev : Fin 32 → List Access} {b : LaneConfig n} (hev : ∀ x, ev x = []) :
    ∀ k' w' x a, (H.next k w ev b).all k' w' x a → H.all k' w' x a := by
  intro k' w' x a h
  rcases h with h | ⟨_, _, h⟩
  · exact h
  · rw [hev x] at h; cases h

theorem next_nil_cur {H : Hist gx gy gz n} {k : BlockId gx gy gz} {w : Fin n}
    {ev : Fin 32 → List Access} {b : LaneConfig n} (hev : ∀ x, ev x = []) :
    ∀ k' w' x a c, (H.next k w ev b).cur k' w' x a c →
      H.cur k' w' x a c ∧
        (k' = k → ¬ (b.atBarrier = true ∧ (b.pos w' x).status = Status.waiting)) := by
  intro k' w' x a c h
  rcases h with ⟨hk, h⟩ | ⟨_, hb, h | ⟨_, h, _⟩⟩
  · exact ⟨h, fun e => absurd e hk⟩
  · exact ⟨h, fun _ => hb⟩
  · rw [hev x] at h; cases h

theorem next_nil_cur' {H : Hist gx gy gz n} {k : BlockId gx gy gz} {w : Fin n}
    {ev : Fin 32 → List Access} {b : LaneConfig n} (hev : ∀ x, ev x = []) :
    ∀ k' w' x a c, (H.next k w ev b).cur k' w' x a c → H.cur k' w' x a c :=
  fun k' w' x a c h => (next_nil_cur hev k' w' x a c h).1

theorem laneRF_nil {lc : GLC gx gy gz n} {H : Hist gx gy gz n} {k : BlockId gx gy gz} {w : Fin n}
    {ev : Fin 32 → List Access} {b : LaneConfig n} (hev : ∀ x, ev x = []) : LaneRF lc H k w ev b := by
  constructor <;> (intro x acc h; rw [hev x] at h; cases h)

/-- the invariant of the lane configurations of a lane run with history `H` -/
def Inv2 (arith : Arith) (kernel : List Instr) (start : Grid gx gy gz n) (lc : GLC gx gy gz n)
    (H : Hist gx gy gz n) : Prop :=
  (∀ j, (lc.view j).atBarrier = false) ∧
  ∃ sched wc log cs t,
    traceGrid arith kernel sched (GridConfig.start start) (fun _ => []) = some (wc, log) ∧
    Catch arith kernel log cs lc t ∧ Tgt kernel t wc ∧ PendOK log cs H ∧ HistOK log H ∧
    ValOK cs

theorem inv2_start (start : Grid gx gy gz n) :
    Inv2 arith kernel start (GridLaneConfig.start start) Hist.empty :=
  ⟨nb_start start, [], GridConfig.start start, fun _ => [], [], GridLaneConfig.start start, rfl,
    Catch.nil _, tgt_start start,
    ⟨fun _ h => (by cases h), fun _ h => (by cases h), List.Pairwise.nil, fun _ h => (by cases h),
      List.Pairwise.nil,
      fun _ h => (by cases h)⟩,
    ⟨fun _ _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩, valOK_nil⟩

/-! ### The accesses of a step of the lane model -/

theorem laneEv_idle {c : LaneConfig n} {w : Fin n} {l : Fin 32}
    (h : (c.pos w l).status ≠ Status.running) (x : Fin 32) : laneEv arith kernel c w l x = [] := by
  unfold laneEv
  cases hs : (c.pos w l).status
  · exact absurd hs h
  · rfl
  · rfl

theorem laneEv_single {c : LaneConfig n} {w : Fin n} {l : Fin 32} {instr : Instr}
    (hrun : (c.pos w l).status = Status.running) (hins : kernel[(c.pos w l).pc]? = some instr)
    (hnc : instr.core.collective = false) (x : Fin 32) :
    laneEv arith kernel c w l x =
      if x = l ∧ goL instr (c.block.warp w l) = true then instr.core.accesses arith (c.block.view w) l
      else [] := by
  unfold laneEv
  simp only [hrun, hins, hnc, lanes_all]
  by_cases hx : x = l
  · subst hx
    by_cases hg : goL instr (c.block.warp w x) = true <;> simp [hg, Block.view]
  · simp [hx]

theorem laneEv_coll {c : LaneConfig n} {w : Fin n} {l : Fin 32} {instr : Instr}
    (hrun : (c.pos w l).status = Status.running) (hins : kernel[(c.pos w l).pc]? = some instr)
    (hcl : instr.core.collective = true) (x : Fin 32) :
    laneEv arith kernel c w l x =
      if c.together w (c.pos w l).pc = true ∧ goL instr (c.block.warp w x) = true then
        instr.core.accesses arith (c.block.view w) x
      else [] := by
  unfold laneEv
  simp only [hrun, hins, hcl, lanes_all]
  by_cases hg : goL instr (c.block.warp w x) = true <;>
    by_cases ht : c.together w (c.pos w l).pc = true <;> simp [hg, ht, Block.view]

theorem ctl_accesses {I : Instr} (h : isCtl I = true) (s : State) (x : Fin 32) :
    I.accesses arith s x = [] := by
  cases I <;> first | rfl | (simp [isCtl] at h; done)

/-- the accesses of the lanes of a step of a catch-up run (empty for the other lanes) -/
def evF (y : PStep gx gy gz n) : Fin 32 → List Access :=
  fun x => if x = y.l ∨ y.coll = true then y.ev x else []

theorem mem_evF {y : PStep gx gy gz n} {x : Fin 32} {acc : Access} :
    acc ∈ evF y x ↔ y.dom y.k y.w x ∧ acc ∈ y.ev x := by
  unfold evF PStep.dom
  by_cases h : x = y.l ∨ y.coll = true <;> simp [h]

theorem glc_setBlock_async (c : GLC gx gy gz n) (k : BlockId gx gy gz) (b : LaneConfig n) :
    (c.setBlock k b).grid.async k = b.block.async := by
  simp [GridLaneConfig.setBlock, Grid.update]

theorem glc_setBlock_pos (c : GLC gx gy gz n) (k : BlockId gx gy gz) (b : LaneConfig n) :
    (c.setBlock k b).pos k = b.pos := by
  simp [GridLaneConfig.setBlock]

theorem raw_to_step2 {c c1 : GLC gx gy gz n} {k : BlockId gx gy gz} {w : Fin n} {l : Fin 32}
    (h : rawStep arith kernel k w l c = some c1)
    (hr : (c1.pos k w l).status = Status.running) :
    ∃ b, stepLane arith kernel w l (c.view k) = some b ∧ b.atBarrier = false ∧
      c.setBlock k b.release = c1 ∧ c.setBlock k b = c1 := by
  unfold rawStep at h
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  have hbf : b.atBarrier = false := by
    apply latBarrier_running (w := w) (l := l)
    rw [glc_setBlock_pos] at hr
    exact hr
  exact ⟨b, hb, hbf, by rw [lrelease_not hbf], rfl⟩

theorem evF_dom {y : PStep gx gy gz n} {x : Fin 32} (h : y.dom y.k y.w x) : evF y x = y.ev x := by
  unfold evF
  simp [h.2.2]

end Model
