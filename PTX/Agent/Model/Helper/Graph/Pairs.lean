import Agent.Model.Helper.Graph.Read

/-!
The graph side of the proofs about the execution graphs (`GraphRaceFree`, `GraphOutput`):
`graph_final`. If an
invariant `I` of the lane runs gives for each lane step the conditions `LaneRF`, then each run with
views is a real lane run.

The proof goes along the records of the run with views. Together with the configuration of the
run with views (`vc`) it keeps a real lane configuration (`lc`). The two are equal but for
memory (`SameCtl`). The invariant `GInv` says: the conflicting pairs of the events before step `p`
are causally ordered or are writes of equal values (two writes that are not async), and the real
memory has at each byte the value of the last write event before step `p`. Then each read of
step `p` sees the real memory, thus step `p` of the run with views is a step of the real lane run.

Copies: the start state can have open copies of different lanes with the same destination. A
lane that made a copy to `d` in the run (`MadeD`) is different: while its copy, or the wait store
of its copy, is open, no open copy of a different lane overlaps `d` (`DestOK.jg`, `DestOK.wg`).
-/

namespace Model

variable {gx gy gz n : Nat} {arith : Arith} {kernel : List Instr} {start : Grid gx gy gz n}
  {R : List (Record gx gy gz n)}
  {rf : Loc gx gy gz → Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop}
  {co : Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop}

/-- the facts about the records and the graph that do not change along the run -/
structure Ctx (arith : Arith) (kernel : List Instr) (start : Grid gx gy gz n)
    (R : List (Record gx gy gz n))
    (rf : Loc gx gy gz → Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop)
    (co : Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop) : Prop where
  step : ∀ r, r ∈ R → stepLane arith kernel r.step.warp r.step.lane r.before = some r.after
  mono : ∀ (i j : Nat) (ri rj : Record gx gy gz n), R[i]? = some ri → R[j]? = some rj → i ≤ j →
    ri.step.block = rj.step.block → ri.bars ≤ rj.bars
  cons : (graph arith kernel start R rf co).consistent
  comp : (graph arith kernel start R rf co).complete
  ord : rfOrder rf

/-- equal but for memory -/
def SameCtl (lc vc : GLC gx gy gz n) : Prop :=
  lc.pos = vc.pos ∧ lc.grid.warp = vc.grid.warp ∧ lc.grid.async = vc.grid.async ∧
    lc.grid.params = vc.grid.params

/-- two events touch one location and one of them writes -/
def Conf (e f : GEvent gx gy gz n) : Prop :=
  ∃ b0, e.touches b0 ∧ f.touches b0 ∧ (e.access.write = true ∨ f.access.write = true)

/-- two write events that are not async, with the same locations and the same values -/
def EqW (e f : GEvent gx gy gz n) : Prop :=
  e.async = false ∧ f.async = false ∧ e.access.write = true ∧ f.access.write = true ∧
  e.record.step.block = f.record.step.block ∧ e.access.range = f.access.range ∧
  ∀ b0, e.touches b0 → e.value b0 = f.value b0

theorem touches_congr {e f : GEvent gx gy gz n}
    (hb : e.record.step.block = f.record.step.block) (hr : e.access.range = f.access.range)
    (b0 : Loc gx gy gz) : e.touches b0 ↔ f.touches b0 := by
  cases b0 <;> simp [GEvent.touches, hb, hr]

theorem EqW.symm {e f : GEvent gx gy gz n} (h : EqW e f) : EqW f e := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h2, h1, h4, h3, h5.symm, h6.symm,
    fun b0 ht => (h7 b0 ((touches_congr h5 h6 b0).2 ht)).symm⟩

/-- the conflicting pairs of the events before step `p` are causally ordered, or are two writes of
equal values -/
def PairsOK (arith : Arith) (kernel : List Instr) (start : Grid gx gy gz n) (R : List (Record gx gy gz n))
    (rf : Loc gx gy gz → Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop)
    (co : Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop) (p : Nat) : Prop :=
  ∀ e f, e ∈ graphEvents arith kernel R → f ∈ graphEvents arith kernel R → e.index < p → f.index < p →
    e ≠ f → Conf e f →
    (graph arith kernel start R rf co).causal (some e) (some f) ∨
      (graph arith kernel start R rf co).causal (some f) (some e) ∨ EqW e f

/-- the real memory at `b0`: the start value, or the value of the last write event before `p` -/
def MemOK (arith : Arith) (kernel : List Instr) (R : List (Record gx gy gz n)) (start : Grid gx gy gz n) (p : Nat)
    (lc : GLC gx gy gz n) (b0 : Loc gx gy gz) : Prop :=
  (lc.grid.value b0 = start.value b0 ∧
    ∀ L, L ∈ graphEvents arith kernel R → L.index < p → L.async = false → L.access.write = true →
      ¬ L.touches b0) ∨
  (∃ L, L ∈ graphEvents arith kernel R ∧ L.index < p ∧ L.async = false ∧ L.access.write = true ∧
    L.touches b0 ∧ lc.grid.value b0 = L.value b0 ∧
    ∀ L', L' ∈ graphEvents arith kernel R → L'.index < p → L'.async = false → L'.access.write = true →
      L'.touches b0 → L'.index ≤ L.index ∧ (L'.index = L.index → L'.slot ≤ L.slot))

/-- the copy `c` of the async event `e`: open since `e`, or closed by a wait event before `p` -/
def CopyOK (arith : Arith) (kernel : List Instr) (R : List (Record gx gy gz n)) (p : Nat) (vc : GLC gx gy gz n)
    (e : GEvent gx gy gz n) (c : AsyncCopy × Nat) : Prop :=
  (AOpen (vc.grid.async e.record.step.block e.record.step.warp e.lane) c ∧
    ∀ g, g ∈ graphEvents arith kernel R → e.sameThread g → e.index < g.index → g.index < p →
      AOpen (g.record.after.block.async g.record.step.warp g.lane) c) ∨
  (∃ g, g ∈ graphEvents arith kernel R ∧ g.index < p ∧ e.index < g.index ∧ e.sameThread g ∧
    g.async = false ∧ g.access = c.1.complete ∧
    c.2 < (g.record.after.block.async g.record.step.warp g.lane).completed)

/-- a barrier release before step `p` closed the event `e` -/
def Closed (R : List (Record gx gy gz n)) (p : Nat) (e : GEvent gx gy gz n) : Prop :=
  ∃ i r, R[i]? = some r ∧ i < p ∧ r.step.block = e.record.step.block ∧
    r.after.atBarrier = true ∧ e.record.bars ≤ r.bars ∧
    (r.after.pos e.record.step.warp e.lane).status = Status.waiting

/-- a `cp.async` of the lane `x` of warp `v` of block `k` before step `p` made a copy with
destination `d` -/
def MadeD (arith : Arith) (kernel : List Instr) (R : List (Record gx gy gz n)) (p : Nat) (k : BlockId gx gy gz)
    (v : Fin n) (x : Fin 32) (d : BitVec 32) : Prop :=
  ∃ e, e ∈ graphEvents arith kernel R ∧ e.index < p ∧ e.record.step.block = k ∧
    e.record.step.warp = v ∧ e.lane = x ∧ e.async = true ∧
    ∃ cp : AsyncCopy, cp.dst = d ∧ e.access = cp.issue

/-- no open copy of a different lane of block `k` has a destination that overlaps the 16 bytes
at `d` -/
def Free (vc : GLC gx gy gz n) (k : BlockId gx gy gz) (v0 : Fin n) (x0 : Fin 32)
    (d : BitVec 32) : Prop :=
  ∀ v x c2, ¬ (v = v0 ∧ x = x0) → AOpen (vc.grid.async k v x) c2 →
    ¬ (Range.shared d 16).overlap (Range.shared c2.1.dst 16)

def CopiesOK (arith : Arith) (kernel : List Instr) (R : List (Record gx gy gz n)) (p : Nat)
    (vc : GLC gx gy gz n) : Prop :=
  ∀ e, e ∈ graphEvents arith kernel R → e.index < p → e.async = true → ∀ c : AsyncCopy × Nat, e.copy = c.2 →
    AOpen (e.record.after.block.async e.record.step.warp e.lane) c →
    CopyOK arith kernel R p vc e c

structure DestOK (arith : Arith) (kernel : List Instr) (R : List (Record gx gy gz n)) (p : Nat)
    (vc : GLC gx gy gz n) (H : Hist gx gy gz n) : Prop where
  /-- a lane that made a copy to `d` and has an open copy to `d`: no open copy of a different
  lane overlaps -/
  jg : ∀ k v x d, MadeD arith kernel R p k v x d → ∀ c, AOpen (vc.grid.async k v x) c → c.1.dst = d →
    Free vc k v x d
  /-- a lane that made a copy to `d` and has an open wait store to `d`: no open copy of a
  different lane overlaps -/
  wg : ∀ k v x d, MadeD arith kernel R p k v x d →
    ∀ (cp : AsyncCopy), cp.dst = d → H.cur k v x cp.complete false → Free vc k v x d

/-- the invariant before step `p` -/
structure GInv (arith : Arith) (kernel : List Instr) (start : Grid gx gy gz n)
    (R : List (Record gx gy gz n))
    (rf : Loc gx gy gz → Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop)
    (co : Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop)
    (I : GLC gx gy gz n → Hist gx gy gz n → Prop) (p : Nat) (vc : GLC gx gy gz n)
    (bars : BlockId gx gy gz → Nat) (lc : GLC gx gy gz n) (H : Hist gx gy gz n) : Prop where
  ctl : SameCtl lc vc
  inv : I lc H
  reach : ∃ sched, runGridLanes arith kernel sched (GridLaneConfig.start start) = some lc
  hall : ∀ e, e ∈ graphEvents arith kernel R → e.index < p →
    H.all e.record.step.block e.record.step.warp e.lane e.access
  hopen : ∀ e, e ∈ graphEvents arith kernel R → e.index < p →
    Closed R p e ∨ H.cur e.record.step.block e.record.step.warp e.lane e.access e.async

  hbars : ∀ e, e ∈ graphEvents arith kernel R → e.index < p → e.record.bars ≤ bars e.record.step.block
  hrb : ∀ i r, R[i]? = some r → i < p → r.after.atBarrier = true → r.bars < bars r.step.block
  hdone : ∀ i r, R[i]? = some r → i < p → ∀ w l, (r.after.pos w l).status = Status.done →
    (vc.pos r.step.block w l).status = Status.done
  pairs : PairsOK arith kernel start R rf co p
  mem : ∀ b0, MemOK arith kernel R start p lc b0
  cop : CopiesOK arith kernel R p vc
  dest : DestOK arith kernel R p vc H

/-! ### Lanes that are done -/

theorem stepLane_done {c c' : LaneConfig n} {w : Fin n} {l : Fin 32}
    (h : stepLane arith kernel w l c = some c') (v : Fin n) (x : Fin 32)
    (hd : (c.pos v x).status = Status.done) : (c'.pos v x).status = Status.done := by
  cases hli : laneInstr kernel c w l with
  | none => rw [stepLane_none hli h]; exact hd
  | some instr =>
    cases hcl : instr.core.collective with
    | true =>
      cases htog : c.together w (c.pos w l).pc with
      | false => rw [stepLane_apart hli hcl htog h]; exact hd
      | true =>
        rw [stepLane_together hli hcl htog h]
        simp only [LaneConfig.setWarp]
        by_cases hv : v = w
        · subst hv
          have := (together_all c v _ htog x).1
          rw [hd] at this
          cases this
        · simp only [hv, ↓reduceIte]
          exact hd
    | false =>
      obtain ⟨p, _, rfl⟩ := stepLane_single hli hcl h
      simp only [LaneConfig.setLane]
      by_cases hv : v = w ∧ x = l
      · obtain ⟨rfl, rfl⟩ := hv
        have := (laneInstr_some hli).1
        rw [hd] at this
        cases this
      · simp only [hv, ↓reduceIte]
        exact hd

theorem lrelease_done {c : LaneConfig n} {v : Fin n} {x : Fin 32}
    (hd : (c.pos v x).status = Status.done) : (c.release.pos v x).status = Status.done := by
  have hne : ¬ (c.pos v x).status = Status.waiting := by rw [hd]; simp
  unfold LaneConfig.release
  split
  · simp only [hne, ↓reduceIte]
    exact hd
  · exact hd

/-- the mark of a `cp.async` step is the mark `async` of its events -/
theorem evAt_cpy {r : Record gx gy gz n} {e : GEvent gx gy gz n} (h : EvAt arith kernel r e) :
    cpyOf (laneEv arith kernel r.before r.step.warp r.step.lane e.lane) = e.async := by
  obtain ⟨_, instr, hli, hgo, hx, hacc, has⟩ := h
  obtain ⟨hrun, hk⟩ := laneInstr_some hli
  have hl : laneEv arith kernel r.before r.step.warp r.step.lane e.lane =
      instr.core.accesses arith (r.before.block.view r.step.warp) e.lane := by
    unfold laneEv
    rw [hrun]
    simp only
    rw [hk]
    simp only [lanes_all]
    have hgo' : goL instr ((r.before.block.view r.step.warp).warp e.lane) = true := hgo
    have hcond : (if instr.core.collective = true then
        r.before.together r.step.warp (r.before.pos r.step.warp r.step.lane).pc = true
        else e.lane = r.step.lane) := hx
    rw [ite_eq_left ⟨hgo', hcond⟩]
  rw [hl, cpyOf_accesses, has]

/-! ### Events of one record -/

theorem ev_rec {e : GEvent gx gy gz n} (he : e ∈ graphEvents arith kernel R) {p : Nat}
    {rec : Record gx gy gz n} (hp : e.index = p) (hrec : R[p]? = some rec) :
    e.record = rec ∧ EvAt arith kernel rec e := by
  obtain ⟨h1, h2⟩ := mem_graphEvents.1 he
  rw [hp, hrec] at h1
  have h3 : rec = e.record := Option.some.inj h1
  rw [h3]
  exact ⟨rfl, h2⟩

theorem ev_lt {e : GEvent gx gy gz n} (he : e ∈ graphEvents arith kernel R) : e.index < R.length := by
  obtain ⟨h1, _⟩ := mem_graphEvents.1 he
  rcases Nat.lt_or_ge e.index R.length with h | h
  · exact h
  · rw [List.getElem?_eq_none h] at h1
    cases h1

theorem ev_eq {r : Record gx gy gz n} {e f : GEvent gx gy gz n} (he : EvAt arith kernel r e)
    (hf : EvAt arith kernel r f) (hi : e.index = f.index) (hl : e.lane = f.lane)
    (hs : e.slot = f.slot) : e = f := by
  obtain ⟨he1, i1, hi1, _, _, ha1, hc1⟩ := he
  obtain ⟨hf1, i2, hi2, _, _, ha2, hc2⟩ := hf
  rw [hi1] at hi2
  cases hi2
  rw [hl, hs, ha2] at ha1
  exact gevent_ext hi hl hs (he1.trans hf1.symm) (Option.some.inj ha1).symm

theorem Conf.symm {e f : GEvent gx gy gz n} (h : Conf e f) : Conf f e := by
  obtain ⟨b0, t1, t2, hw⟩ := h
  exact ⟨b0, t2, t1, hw.symm⟩

/-! ### Pairs of events -/

/-- two conflicting events of one step are ordered -/
theorem pair_same (hx : Ctx arith kernel start R rf co) {e f : GEvent gx gy gz n}
    (he : e ∈ graphEvents arith kernel R) (hf : f ∈ graphEvents arith kernel R) (hi : e.index = f.index)
    (hne : e ≠ f) (hc : Conf e f) :
    (graph arith kernel start R rf co).causal (some e) (some f) ∨
      (graph arith kernel start R rf co).causal (some f) (some e) := by
  obtain ⟨hre, hee⟩ := mem_graphEvents.1 he
  obtain ⟨hrf', hef⟩ := mem_graphEvents.1 hf
  have hrec : f.record = e.record := by
    rw [hi, hrf'] at hre
    exact Option.some.inj hre
  rw [hrec] at hef
  have hstep := hx.step e.record (List.mem_of_getElem? hre)
  obtain ⟨b0, t1, t2, hw⟩ := hc
  obtain ⟨_, i1, hi1, _, hx1, ha1, hc1⟩ := id hee
  obtain ⟨_, i2, hi2, _, hx2, ha2, hc2⟩ := id hef
  rw [hi1] at hi2
  cases hi2
  by_cases hcl : i1.core.collective = true
  · exfalso
    have w1 := (coll_access hcl (List.mem_of_getElem? ha1)).1
    have w2 := (coll_access hcl (List.mem_of_getElem? ha2)).1
    rcases hw with h | h
    · rw [w1] at h; cases h
    · rw [w2] at h; cases h
  · simp only [hcl] at hx1 hx2
    have hlane : e.lane = f.lane := hx1.trans hx2.symm
    have hst : e.sameThread f := ⟨by rw [hrec], by rw [hrec], hlane⟩
    by_cases has : e.async = true
    · have has2 : f.async = true := by rw [hc2, ← hc1]; exact has
      obtain ⟨_, c1, _, _, k1⟩ := async_event hstep hee has
      obtain ⟨_, c2, _, _, k2⟩ := async_event hstep hef has2
      exfalso
      rcases k1 with ⟨s1, _, _, n1⟩ | ⟨s1, a1⟩
      · rcases k2 with ⟨s2, _, _, _⟩ | ⟨_, a2⟩
        · exact hne (ev_eq hee hef hi hlane (s1.trans s2.symm))
        · cases b0 with
          | shared k a => exact n1 a t1.2
          | global a =>
            have t2' : f.access.range.hasGlobal a := t2
            rw [a2] at t2'
            exact t2'
      · rcases k2 with ⟨_, _, _, n2⟩ | ⟨s2, _⟩
        · cases b0 with
          | shared k a => exact n2 a t2.2
          | global a =>
            have t1' : e.access.range.hasGlobal a := t1
            rw [a1] at t1'
            exact t1'
        · exact hne (ev_eq hee hef hi hlane (s1.trans s2.symm))
    · have has1 : e.async = false := by simpa using has
      have has2 : f.async = false := by rw [hc2, ← hc1]; exact has1
      have hsl : e.slot ≠ f.slot := fun h => hne (ev_eq hee hef hi hlane h)
      rcases Nat.lt_or_gt_of_ne hsl with h | h
      · left
        exact Execution.causal.po (g_po.2 ⟨he, hf, hst, Or.inl ⟨has1, Or.inr ⟨hi, h⟩⟩⟩)
      · right
        exact Execution.causal.po (g_po.2 ⟨hf, he, ⟨hst.1.symm, hst.2.1.symm, hst.2.2.symm⟩,
          Or.inl ⟨has2, Or.inr ⟨hi.symm, h⟩⟩⟩)

/-- an event that is not async, and a later event of the same block -/
theorem pair_sync {p : Nat} {bars : BlockId gx gy gz → Nat} {H : Hist gx gy gz n}
    {lc : GLC gx gy gz n} {s : LaneStep gx gy gz n} {b' : LaneConfig n}
    {ev : Fin 32 → List Access}
    (hopen : ∀ e, e ∈ graphEvents arith kernel R → e.index < p →
      Closed R p e ∨ H.cur e.record.step.block e.record.step.warp e.lane e.access e.async)

    (hrb : ∀ i r, R[i]? = some r → i < p → r.after.atBarrier = true → r.bars < bars r.step.block)
    (hRF : LaneRF lc H s.block s.warp ev b')
    {e f : GEvent gx gy gz n} (he : e ∈ graphEvents arith kernel R) (hf : f ∈ graphEvents arith kernel R)
    (hep : e.index < p) (hfp : f.index = p) (hfs : f.record.step = s)
    (hfb : f.record.bars = bars s.block) (hfa : f.access ∈ ev f.lane)
    (hfc : cpyOf (ev f.lane) = f.async)

    (hblk : e.record.step.block = s.block) (has : e.async = false)
    (hov : e.access.range.overlap f.access.range)
    (hw : e.access.write = true ∨ f.access.write = true) :
    (graph arith kernel start R rf co).causal (some e) (some f) ∨
      (EqW e f ∧ e.access.align = f.access.align ∧
        ¬ (e.record.step.warp = s.warp ∧ e.lane = f.lane) ∧
        H.cur s.block e.record.step.warp e.lane e.access false) := by
  rcases hopen e he hep with ⟨i, r, hr, hip, hrblk, hat, hle, hwait⟩ | hcur
  · left
    refine Execution.causal.sync (g_sync.2 ⟨he, hf, by rw [hblk, hfs], has, r,
      List.mem_of_getElem? hr, hrblk, hat, hle, ?_, hwait⟩)
    have := hrb i r hr hip hat
    rw [hrblk, hblk] at this
    rw [hfb]
    exact this
  · by_cases hsame : e.record.step.warp = s.warp ∧ e.lane = f.lane
    · left
      exact Execution.causal.po (g_po.2 ⟨he, hf, ⟨by rw [hblk, hfs], by rw [hsame.1, hfs],
        hsame.2⟩, Or.inl ⟨has, Or.inl (by omega)⟩⟩)
    · right
      rw [hblk] at hcur
      obtain ⟨w1, w2, hrng, _, hcx, hal, hd⟩ :=
        hRF.epoch f.lane f.access hfa _ _ _ _ hcur hsame hov hw
      have hfas : f.async = false := by rw [← hfc]; exact hcx
      have hb2 : e.record.step.block = f.record.step.block := by rw [hblk, hfs]
      refine ⟨⟨has, hfas, w1, w2, hb2, hrng, fun b0 ht => ?_⟩, hal, hsame,
        by rw [has] at hcur; exact hcur⟩
      unfold GEvent.value
      rw [hrng, hd]

/-- an event before step `p` and a conflicting event of step `p` -/
theorem pair_new (hx : Ctx arith kernel start R rf co)
    {I : GLC gx gy gz n → Hist gx gy gz n → Prop} {p : Nat} {vc lc : GLC gx gy gz n}
    {bars : BlockId gx gy gz → Nat} {H : Hist gx gy gz n}
    (hinv : GInv arith kernel start R rf co I p vc bars lc H)
    {s : LaneStep gx gy gz n} {b b' : LaneConfig n}
    (hb : stepLane arith kernel s.warp s.lane (vc.see s) = some b)
    (hrec : R[p]? = some ⟨s, vc.see s, b, bars s.block⟩)
    (hb' : stepLane arith kernel s.warp s.lane (lc.view s.block) = some b')
    {ev : Fin 32 → List Access} (hRF : LaneRF lc H s.block s.warp ev b')
    {e f : GEvent gx gy gz n} (he : e ∈ graphEvents arith kernel R) (hf : f ∈ graphEvents arith kernel R)
    (hep : e.index < p) (hfp : f.index = p) (hc : Conf e f)
    (hfa : f.access ∈ ev f.lane) (hfc : cpyOf (ev f.lane) = f.async) :

    (graph arith kernel start R rf co).causal (some e) (some f) ∨ EqW e f := by
  obtain ⟨hfr, hfe⟩ := ev_rec hf hfp hrec

  have hfs : f.record.step = s := by rw [hfr]
  have hfb : f.record.bars = bars s.block := by rw [hfr]
  obtain ⟨b0, t1, t2, hw⟩ := hc
  have hov := overlap_of_touch t1 t2
  have hblk : e.record.step.block = s.block := by
    refine Classical.byContradiction fun hblk => ?_
    cases b0 with
    | shared k a => exact hblk (t1.1.trans (t2.1.symm.trans (congrArg LaneStep.block hfs)))
    | global a =>
      exact hRF.blocks f.lane f.access hfa _ _ _ _ hblk (hinv.hall e he hep) ⟨a, t1, t2⟩ hw
  by_cases has0 : e.async = false
  · rcases pair_sync hinv.hopen hinv.hrb hRF he hf hep hfp hfs hfb hfa hfc hblk has0 hov hw
      with h | h
    · exact Or.inl h
    · exact Or.inr h.1
  have has : e.async = true := by simpa using has0
  left
  obtain ⟨hre, hee⟩ := mem_graphEvents.1 he
  obtain ⟨hel, c, hcopy, hinit, k1⟩ := async_event (hx.step _ (List.mem_of_getElem? hre)) hee has
  rw [← hel] at hinit
  rcases k1 with ⟨_, hcp, hwf, _⟩ | ⟨_, hacc⟩
  · exfalso
    have hall := hinv.hall e he hep
    rw [hblk] at hall
    have hfw : f.access.write = true := by
      rcases hw with h | h
      · rw [hwf] at h; cases h
      · exact h
    exact hRF.copy f.lane f.access hfa _ _ _ hall hcp hov hfw
  · have hmade : MadeD arith kernel R p s.block e.record.step.warp e.lane c.1.dst :=
      ⟨e, he, hep, hblk, rfl, rfl, has, c.1, rfl, hacc⟩
    have hovc : f.access.range.overlap (Range.shared c.1.dst 16) := by
      rw [hacc] at hov
      rcases hov with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
      · exact Or.inl ⟨a, h2, h1⟩
      · exact Or.inr ⟨a, h2, h1⟩
    rcases hinv.cop e he hep has c hcopy hinit with ⟨ho, _⟩ | ⟨g, hg, hgp, hlt, hst, hga, hgacc, hgn⟩
    · rw [hblk] at ho
      have hlo : AOpen ((lc.view s.block).block.async e.record.step.warp e.lane) c := by
        show AOpen (lc.grid.async s.block _ _) c
        rw [hinv.ctl.2.2.1]
        exact ho
      by_cases hob : AOpen (b'.block.async e.record.step.warp e.lane) c
      · -- the event `f` is a wait store of a different lane: its copy does not overlap
        exfalso
        obtain ⟨hfw, hfal, hnt⟩ := hRF.open_ f.lane f.access hfa _ _ c hlo hob hovc
        obtain ⟨hfl, c2, hf2, ho2⟩ := wait_acc (evAt_laneEv hfe) hfw hfal
        refine hinv.dest.jg s.block _ _ c.1.dst hmade c ho rfl s.warp s.lane c2
          (fun h => hnt ⟨h.1.symm, by rw [hfl]; exact h.2.symm⟩) ho2 ?_
        rw [hf2] at hovc
        exact ovl_symm hovc
      · obtain ⟨hv, hl, instr, m, hli, hgo, hcore, _, hlt⟩ := stepLane_close hb' hlo hob
        have hposv : (lc.view s.block).pos = (vc.see s).pos := congrFun hinv.ctl.1 s.block
        have hwarpv : (lc.view s.block).block.warp = (vc.see s).block.warp :=
          congrFun hinv.ctl.2.1 s.block
        have hasyv : (lc.view s.block).block.async = (vc.see s).block.async :=
          congrFun hinv.ctl.2.2.1 s.block
        have hli2 : laneInstr kernel (vc.see s) s.warp s.lane = some instr := by
          rw [← laneInstr_congr hposv]
          exact hli
        have hgo2 : goL instr ((vc.see s).block.warp s.warp s.lane) = true := by
          rw [← hwarpv]
          exact hgo
        have hfl : f.lane = s.lane := by
          obtain ⟨_, i2, hi2, _, hx2, _, _⟩ := hfe
          have hi2' : laneInstr kernel (vc.see s) s.warp s.lane = some i2 := hi2
          rw [hli2] at hi2'
          cases hi2'
          have hnc : instr.core.collective = false := by rw [hcore]; rfl
          simpa [hnc] using hx2
        have hb1 := stepLane_wait hb' hli hgo hcore
        have hb2 := stepLane_wait hb hli2 hgo2 hcore

        refine Execution.causal.po (g_po.2 ⟨he, hf, ⟨by rw [hblk, hfs], by rw [hv, hfs],
          by rw [hl, hfl]⟩, Or.inr ⟨has, by omega, ?_⟩⟩)
        unfold GEvent.joined
        rw [hcopy, hfr, hfl]
        show c.2 < (b.block.async s.warp s.lane).completed
        rw [hb2, ← hasyv, ← hb1]
        exact hlt
    · have h1 : (graph arith kernel start R rf co).causal (some e) (some g) :=
        Execution.causal.po (g_po.2 ⟨he, hg, hst, Or.inr ⟨has, hlt, by
          unfold GEvent.joined; rw [hcopy]; exact hgn⟩⟩)

      have hgb : g.record.step.block = s.block := hst.1.symm.trans hblk
      have hgov : g.access.range.overlap f.access.range := by
        rw [hgacc]
        rw [hacc] at hov
        exact hov
      have hgw : g.access.write = true := by rw [hgacc]; rfl
      rcases pair_sync hinv.hopen hinv.hrb hRF hg hf hgp hfp hfs hfb hfa hfc hgb hga hgov
        (Or.inl hgw) with h2 | ⟨h2, hal, hnt, hcur⟩
      · exact Execution.causal.trans h1 h2
      · -- the event `f` is a wait store of a different lane: its copy does not overlap
        exfalso
        have hfal : f.access.align = 1 := by rw [← hal, hgacc]; rfl
        obtain ⟨hfl, c2, hf2, ho2⟩ := wait_acc (evAt_laneEv hfe) h2.2.2.2.1 hfal
        rw [← hst.2.1, ← hst.2.2] at hcur hnt
        rw [hgacc] at hcur
        refine hinv.dest.wg s.block _ _ c.1.dst hmade c.1 rfl hcur s.warp s.lane c2
          (fun h => hnt ⟨h.1.symm, by rw [hfl]; exact h.2.symm⟩) ho2 ?_
        rw [hgacc, hf2] at hgov
        exact hgov

/-- the pairs of the events before step `p + 1` -/
theorem pairs_next (hx : Ctx arith kernel start R rf co)
    {I : GLC gx gy gz n → Hist gx gy gz n → Prop} {p : Nat} {vc lc : GLC gx gy gz n}
    {bars : BlockId gx gy gz → Nat} {H : Hist gx gy gz n}
    (hinv : GInv arith kernel start R rf co I p vc bars lc H)
    {s : LaneStep gx gy gz n} {b b' : LaneConfig n}
    (hb : stepLane arith kernel s.warp s.lane (vc.see s) = some b)
    (hrec : R[p]? = some ⟨s, vc.see s, b, bars s.block⟩)
    (hb' : stepLane arith kernel s.warp s.lane (lc.view s.block) = some b')
    (hRF : LaneRF lc H s.block s.warp (laneEv arith kernel (vc.see s) s.warp s.lane) b') :

    PairsOK arith kernel start R rf co (p + 1) := by
  intro e f he hf hep hfp hne hc
  by_cases h1 : e.index < p
  · by_cases h2 : f.index < p
    · exact hinv.pairs e f he hf h1 h2 hne hc
    · rcases pair_new hx hinv hb hrec hb' hRF he hf h1 (by omega) hc
        (evAt_laneEv (ev_rec hf (show f.index = p by omega) hrec).2)
        (evAt_cpy (ev_rec hf (show f.index = p by omega) hrec).2) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · by_cases h2 : f.index < p
    · rcases pair_new hx hinv hb hrec hb' hRF hf he h2 (by omega) hc.symm
        (evAt_laneEv (ev_rec he (show e.index = p by omega) hrec).2)
        (evAt_cpy (ev_rec he (show e.index = p by omega) hrec).2) with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h.symm)
    · rcases pair_same hx he hf (by omega) hne hc with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

/-! ### The reads of step `p` see the real memory -/

theorem read_real (hx : Ctx arith kernel start R rf co)
    {I : GLC gx gy gz n → Hist gx gy gz n → Prop} {p : Nat} {vc lc : GLC gx gy gz n}
    {bars : BlockId gx gy gz → Nat} {H : Hist gx gy gz n}
    (hinv : GInv arith kernel start R rf co I p vc bars lc H)
    {s : LaneStep gx gy gz n} {b : LaneConfig n}
    (hb : stepLane arith kernel s.warp s.lane (vc.see s) = some b)
    (hrec : R[p]? = some ⟨s, vc.see s, b, bars s.block⟩)
    {r : GEvent gx gy gz n} (hr : r ∈ graphEvents arith kernel R) (hrp : r.index = p)
    (hrw : r.access.write = false) {b0 : Loc gx gy gz} (ht : r.touches b0)
    (hpr : ∀ L, L ∈ graphEvents arith kernel R → L.index < p → L.access.write = true → L.touches b0 →
      (graph arith kernel start R rf co).causal (some L) (some r)) :
    r.value b0 = lc.grid.value b0 := by
  have hreads : (graph arith kernel start R rf co).reads (some r) b0 := g_reads.2 ⟨hr, hrw, ht⟩
  obtain ⟨w, hrfw⟩ := hx.comp (some r) b0 hreads
  obtain ⟨hww, _, _, hval0⟩ := hx.cons.source b0 w (some r) hrfw
  have hvr : (graph arith kernel start R rf co).value (some r) b0 = r.value b0 := rfl

  rw [hvr] at hval0
  -- a write event `L` before `p`: no write that is `co`-before `L` is the source of `r`
  have key : ∀ L, L ∈ graphEvents arith kernel R → L.index < p → L.access.write = true → L.touches b0 →
      ∀ w', (graph arith kernel start R rf co).co w' (some L) → ¬ (graph arith kernel start R rf co).rf b0 w' (some r) := by
    intro L hL hLp hLw hLt w' hco
    have hcz : (graph arith kernel start R rf co).causal (some L) (some r) := hpr L hL hLp hLw hLt
    exact hx.cons.causalityWrite b0 (some L) (some r) hcz (g_writes.2 ⟨hL, hLw, hLt⟩) hreads w' hco
  cases w with
  | none =>
    have hval' : r.value b0 = start.value b0 := hval0.symm
    rcases hinv.mem b0 with ⟨hm, _⟩ | ⟨L, hL, hLp, _, hLw, hLt, _, _⟩
    · rw [hval', hm]
    · exfalso
      have hco : (graph arith kernel start R rf co).co none (some L) :=
        hx.cons.coherence b0 none (some L) trivial (g_writes.2 ⟨hL, hLw, hLt⟩) (g_po_none hL)
      exact key L hL hLp hLw hLt none hco hrfw
  | some w =>
    obtain ⟨hw, hwW, hwt⟩ := g_writes.1 hww
    have hval' : r.value b0 = w.value b0 := hval0.symm

    have hwp : w.index < p := by
      have := hx.ord b0 w r hrfw
      omega
    have key2 : ∀ L, L ∈ graphEvents arith kernel R → L.index < p → L.access.write = true →
        L.touches b0 → (graph arith kernel start R rf co).causal (some w) (some L) → False := by
      intro L hL hLp hLw hLt hc
      exact key L hL hLp hLw hLt (some w)
        (hx.cons.coherence b0 _ _ hww (g_writes.2 ⟨hL, hLw, hLt⟩) hc) hrfw
    by_cases hwa : w.async = true
    · exfalso
      obtain ⟨hrw', hew⟩ := mem_graphEvents.1 hw
      obtain ⟨hel, c, hcopy, hinit, k1⟩ := async_event (hx.step _ (List.mem_of_getElem? hrw')) hew hwa
      rw [← hel] at hinit
      rcases hinv.cop w hw hwp hwa c hcopy hinit with ⟨ho, hbetween⟩ | ⟨g, hg, hgp, hlt, hst, _, hgacc, hgn⟩
      · have hcz : (graph arith kernel start R rf co).causal (some w) (some r) := hpr w hw hwp hwW hwt
        obtain ⟨g, hg, hbef, hy⟩ := causal_async_first hcz w rfl hwa
        have hgle : g.index ≤ p := by
          rcases hy with h | h
          · cases h
            omega
          · have := causal_index hx.mono h
            omega
        obtain ⟨⟨hs1, hs2, hs3⟩, hb2⟩ := hbef
        rcases hb2 with ⟨h, _⟩ | ⟨_, hlt, hj⟩
        · rw [hwa] at h
          cases h
        · have hjn : ¬ AOpen (g.record.after.block.async g.record.step.warp g.lane) c := by
            intro ho
            unfold GEvent.joined at hj
            rw [hcopy] at hj
            exact Nat.not_le_of_lt hj (List.mem_zipIdx_iff_le_and_getElem?_sub.mp ho).1
          by_cases hgp : g.index < p
          · exact hjn (hbetween g hg ⟨hs1, hs2, hs3⟩ hlt hgp)
          · have hgi : g.index = p := by omega
            obtain ⟨hgr, _⟩ := ev_rec hg hgi hrec
            have hs1' : w.record.step.block = s.block := by rw [hs1, hgr]
            have hs2' : w.record.step.warp = s.warp := by rw [hs2, hgr]
            rw [hgr] at hjn
            have hjn' : ¬ AOpen (b.block.async s.warp g.lane) c := hjn
            have hov : AOpen ((vc.see s).block.async s.warp g.lane) c := by
              rw [hs1', hs2', hs3] at ho
              exact ho
            obtain ⟨_, _, instr, m, hli, _, hcore, _⟩ := stepLane_close hb hov hjn'
            obtain ⟨_, hre⟩ := ev_rec hr hrp hrec
            obtain ⟨_, i2, hi2, _, _, ha2, _⟩ := hre
            have hi2' : laneInstr kernel (vc.see s) s.warp s.lane = some i2 := hi2
            rw [hli] at hi2'
            cases hi2'
            have hm := List.mem_of_getElem? ha2
            rw [hcore, Instr.accesses] at hm
            obtain ⟨c0, _, hc0⟩ := List.mem_map.1 hm
            rw [← hc0] at hrw
            cases hrw
      · rcases k1 with ⟨_, _, hwf, _⟩ | ⟨_, hacc⟩
        · rw [hwf] at hwW
          cases hwW
        · have hgt : g.touches b0 := by
            cases b0 with
            | shared k a =>
              have h2 : w.access.range.hasShared a := hwt.2
              rw [hacc] at h2
              exact ⟨hst.1.symm.trans hwt.1, by rw [hgacc]; exact h2⟩
            | global a =>
              have h2 : w.access.range.hasGlobal a := hwt
              rw [hacc] at h2
              exact h2.elim
          exact key2 g hg hgp (by rw [hgacc]; rfl) hgt
            (Execution.causal.po (g_po.2 ⟨hw, hg, hst, Or.inr ⟨hwa, hlt, by
              unfold GEvent.joined; rw [hcopy]; exact hgn⟩⟩))
    · have hwa' : w.async = false := by simpa using hwa
      rcases hinv.mem b0 with ⟨_, hno⟩ | ⟨L, hL, hLp, hLa, hLw, hLt, hm, hmax⟩
      · exact (hno w hw hwp hwa' hwW hwt).elim
      · obtain ⟨hle, hslot⟩ := hmax w hw hwp hwa' hwW hwt
        by_cases hlt : w.index < L.index
        · have hne : w ≠ L := fun h => by rw [h] at hlt; omega
          rcases hinv.pairs w L hw hL hwp hLp hne ⟨b0, hwt, hLt, Or.inl hwW⟩ with h | h | h
          · exact (key2 L hL hLp hLw hLt h).elim
          · have := causal_index hx.mono h
            omega
          · rw [hval', hm]
            exact h.2.2.2.2.2.2 b0 hwt
        · have hi : w.index = L.index := by omega
          rcases same_slot (start := start) (rf := rf) (co := co) hw hL hwW hwa' hi (hslot hi) with rfl | h
          · rw [hval', hm]
          · exact (key2 L hL hLp hLw hLt h).elim

end Model
