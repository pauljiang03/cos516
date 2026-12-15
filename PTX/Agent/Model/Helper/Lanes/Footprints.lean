import Agent.Model.Helper.Lanes.Split

/-! Abstract part of the proof of `LanesAgree`: footprints of lane steps (`Foot`, `LFoot`), commutation of
two steps with disjoint footprints (`comm`), and catch-up runs (`PStep`, `StepOK`, `Catch`). -/

namespace Model

variable {gx gy gz n : Nat}

abbrev GLC (gx gy gz n : Nat) := GridLaneConfig gx gy gz n

theorem glc_ext' {a b : GLC gx gy gz n} (hp : a.grid.params = b.grid.params)
    (hl : ∀ k w l, a.pos k w l = b.pos k w l ∧ a.grid.warp k w l = b.grid.warp k w l ∧
      a.grid.async k w l = b.grid.async k w l)
    (hs : ∀ k x, a.grid.shared k x = b.grid.shared k x)
    (hg : ∀ x, a.grid.global x = b.grid.global x) : a = b := by
  apply glc_ext
  · apply grid_ext
    · funext k w l; exact (hl k w l).2.1
    · funext k w l; exact (hl k w l).2.2
    · funext k x; exact hs k x
    · funext x; exact hg x
    · exact hp
  · funext k w l; exact (hl k w l).1

/-- footprint of a step: the lanes it uses (position, registers, async state) and the bytes it
reads and writes -/
structure Foot (gx gy gz n : Nat) where
  L : BlockId gx gy gz → Fin n → Fin 32 → Prop
  Rs : BlockId gx gy gz → BitVec 32 → Prop
  Ws : BlockId gx gy gz → BitVec 32 → Prop
  Rg : BitVec 64 → Prop
  Wg : BitVec 64 → Prop

/-- `h'` is equal to `h` on the lanes and on the read bytes of the footprint -/
def Agree (F : Foot gx gy gz n) (h h' : GLC gx gy gz n) : Prop :=
  h'.grid.params = h.grid.params ∧
  (∀ k w l, F.L k w l → h'.pos k w l = h.pos k w l ∧ h'.grid.warp k w l = h.grid.warp k w l ∧
    h'.grid.async k w l = h.grid.async k w l) ∧
  (∀ k a, F.Rs k a → h'.grid.shared k a = h.grid.shared k a) ∧
  (∀ a, F.Rg a → h'.grid.global a = h.grid.global a)

/-- `h1'` is `h'` where the lanes and the written bytes of the footprint come from `h1` -/
def Patch (F : Foot gx gy gz n) (h1 h' h1' : GLC gx gy gz n) : Prop :=
  h1'.grid.params = h'.grid.params ∧
  (∀ k w l,
    (F.L k w l → h1'.pos k w l = h1.pos k w l ∧ h1'.grid.warp k w l = h1.grid.warp k w l ∧
      h1'.grid.async k w l = h1.grid.async k w l) ∧
    (¬ F.L k w l → h1'.pos k w l = h'.pos k w l ∧ h1'.grid.warp k w l = h'.grid.warp k w l ∧
      h1'.grid.async k w l = h'.grid.async k w l)) ∧
  (∀ k a, (F.Ws k a → h1'.grid.shared k a = h1.grid.shared k a) ∧
    (¬ F.Ws k a → h1'.grid.shared k a = h'.grid.shared k a)) ∧
  (∀ a, (F.Wg a → h1'.grid.global a = h1.grid.global a) ∧
    (¬ F.Wg a → h1'.grid.global a = h'.grid.global a))

/-- the step `st` from `h` gives `h1`, and on each configuration that agrees with `h` on the
footprint the step writes the same values on the footprint and changes nothing else -/
def LFoot (st : GLC gx gy gz n → Option (GLC gx gy gz n)) (F : Foot gx gy gz n)
    (h h1 : GLC gx gy gz n) : Prop :=
  st h = some h1 ∧ ∀ h', Agree F h h' → ∃ h1', st h' = some h1' ∧ Patch F h1 h' h1'

theorem Agree.refl (F : Foot gx gy gz n) (h : GLC gx gy gz n) : Agree F h h :=
  ⟨rfl, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem Agree.trans {F : Foot gx gy gz n} {h h' h'' : GLC gx gy gz n} (h1 : Agree F h h')
    (h2 : Agree F h' h'') : Agree F h h'' := by
  obtain ⟨a1, a2, a3, a4⟩ := h1
  obtain ⟨b1, b2, b3, b4⟩ := h2
  refine ⟨b1.trans a1, fun k w l hl => ?_, fun k a ha => (b3 k a ha).trans (a3 k a ha),
    fun a ha => (b4 a ha).trans (a4 a ha)⟩
  obtain ⟨x1, x2, x3⟩ := a2 k w l hl
  obtain ⟨y1, y2, y3⟩ := b2 k w l hl
  exact ⟨y1.trans x1, y2.trans x2, y3.trans x3⟩

theorem Agree.symm {F : Foot gx gy gz n} {h h' : GLC gx gy gz n} (h1 : Agree F h h') :
    Agree F h' h := by
  obtain ⟨a1, a2, a3, a4⟩ := h1
  refine ⟨a1.symm, fun k w l hl => ?_, fun k a ha => (a3 k a ha).symm, fun a ha => (a4 a ha).symm⟩
  obtain ⟨x1, x2, x3⟩ := a2 k w l hl
  exact ⟨x1.symm, x2.symm, x3.symm⟩

theorem LFoot.patch_self {st : GLC gx gy gz n → Option (GLC gx gy gz n)} {F : Foot gx gy gz n}
    {h h1 : GLC gx gy gz n} (hf : LFoot st F h h1) : Patch F h1 h h1 := by
  obtain ⟨h1', hs, hp⟩ := hf.2 h (Agree.refl F h)
  rw [hf.1] at hs
  cases hs
  exact hp

/-- a step with footprint `F` can move to a configuration that agrees on `F` -/
theorem LFoot.transfer {st : GLC gx gy gz n → Option (GLC gx gy gz n)} {F : Foot gx gy gz n}
    {h h1 h' : GLC gx gy gz n} (hf : LFoot st F h h1) (ha : Agree F h h') :
    ∃ h1', LFoot st F h' h1' ∧ Patch F h1 h' h1' := by
  obtain ⟨h1', hs, hp⟩ := hf.2 h' ha
  refine ⟨h1', ⟨hs, fun h'' ha'' => ?_⟩, hp⟩
  obtain ⟨x, hx, px⟩ := hf.2 h'' (ha.trans ha'')
  refine ⟨x, hx, px.1, fun k w l => ⟨fun hl => ?_, (px.2.1 k w l).2⟩,
    fun k a => ⟨fun hw => ?_, (px.2.2.1 k a).2⟩, fun a => ⟨fun hw => ?_, (px.2.2.2 a).2⟩⟩
  · obtain ⟨p1, p2, p3⟩ := (px.2.1 k w l).1 hl
    obtain ⟨q1, q2, q3⟩ := (hp.2.1 k w l).1 hl
    exact ⟨p1.trans q1.symm, p2.trans q2.symm, p3.trans q3.symm⟩
  · exact ((px.2.2.1 k a).1 hw).trans ((hp.2.2.1 k a).1 hw).symm
  · exact ((px.2.2.2 a).1 hw).trans ((hp.2.2.2 a).1 hw).symm

/-- two footprints do not conflict: no common lane, no byte that one step writes and the other
step reads, and a byte that the two steps write gets the same value from the two steps (`hb` is
the configuration after the first step, `hby` the configuration after the two steps) -/
def Disj (Fb Fy : Foot gx gy gz n) (hb hby : GLC gx gy gz n) : Prop :=
  (∀ k w l, Fb.L k w l → ¬ Fy.L k w l) ∧
  (∀ k a, Fb.Ws k a → ¬ Fy.Rs k a ∧ (Fy.Ws k a → hb.grid.shared k a = hby.grid.shared k a)) ∧
  (∀ k a, Fy.Ws k a → ¬ Fb.Rs k a) ∧
  (∀ a, Fb.Wg a → ¬ Fy.Rg a ∧ (Fy.Wg a → hb.grid.global a = hby.grid.global a)) ∧
  (∀ a, Fy.Wg a → ¬ Fb.Rg a)

/-- two steps with footprints that do not conflict commute -/
theorem comm {stb sty : GLC gx gy gz n → Option (GLC gx gy gz n)} {Fb Fy : Foot gx gy gz n}
    {h hb hby : GLC gx gy gz n} (hB : LFoot stb Fb h hb) (hY : LFoot sty Fy hb hby)
    (hd : Disj Fb Fy hb hby) :
    ∃ hy, LFoot sty Fy h hy ∧ LFoot stb Fb hy hby ∧ Patch Fy hby h hy := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := hd
  have PB := hB.patch_self
  have PYs := hY.patch_self
  have ag1 : Agree Fy hb h := by
    refine ⟨PB.1.symm, fun k w l hl => ?_, fun k a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨p1, p2, p3⟩ := (PB.2.1 k w l).2 (fun hbl => d1 k w l hbl hl)
      exact ⟨p1.symm, p2.symm, p3.symm⟩
    · exact ((PB.2.2.1 k a).2 (fun hw => (d2 k a hw).1 ha)).symm
    · exact ((PB.2.2.2 a).2 (fun hw => (d4 a hw).1 ha)).symm
  obtain ⟨hy, hYh, PY⟩ := hY.transfer ag1
  have ag2 : Agree Fb h hy := by
    refine ⟨PY.1, fun k w l hl => (PY.2.1 k w l).2 (fun hyl => d1 k w l hl hyl),
      fun k a ha => (PY.2.2.1 k a).2 (fun hw => d3 k a hw ha),
      fun a ha => (PY.2.2.2 a).2 (fun hw => d5 a hw ha)⟩
  obtain ⟨X, hBX, PX⟩ := hB.transfer ag2
  have hX : X = hby := by
    apply glc_ext'
    · rw [PX.1, PY.1, PYs.1, PB.1]
    · intro k w l
      by_cases hbl : Fb.L k w l
      · obtain ⟨p1, p2, p3⟩ := (PX.2.1 k w l).1 hbl
        obtain ⟨q1, q2, q3⟩ := (PYs.2.1 k w l).2 (d1 k w l hbl)
        exact ⟨p1.trans q1.symm, p2.trans q2.symm, p3.trans q3.symm⟩
      · obtain ⟨p1, p2, p3⟩ := (PX.2.1 k w l).2 hbl
        by_cases hyl : Fy.L k w l
        · obtain ⟨q1, q2, q3⟩ := (PY.2.1 k w l).1 hyl
          exact ⟨p1.trans q1, p2.trans q2, p3.trans q3⟩
        · obtain ⟨q1, q2, q3⟩ := (PY.2.1 k w l).2 hyl
          obtain ⟨r1, r2, r3⟩ := (PYs.2.1 k w l).2 hyl
          obtain ⟨s1, s2, s3⟩ := (PB.2.1 k w l).2 hbl
          exact ⟨p1.trans (q1.trans (s1.symm.trans r1.symm)),
            p2.trans (q2.trans (s2.symm.trans r2.symm)),
            p3.trans (q3.trans (s3.symm.trans r3.symm))⟩
    · intro k a
      by_cases hbw : Fb.Ws k a
      · rw [(PX.2.2.1 k a).1 hbw]
        by_cases hyw : Fy.Ws k a
        · exact (d2 k a hbw).2 hyw
        · exact ((PYs.2.2.1 k a).2 hyw).symm
      · rw [(PX.2.2.1 k a).2 hbw]
        by_cases hyw : Fy.Ws k a
        · exact (PY.2.2.1 k a).1 hyw
        · rw [(PY.2.2.1 k a).2 hyw, (PYs.2.2.1 k a).2 hyw, (PB.2.2.1 k a).2 hbw]
    · intro a
      by_cases hbw : Fb.Wg a
      · rw [(PX.2.2.2 a).1 hbw]
        by_cases hyw : Fy.Wg a
        · exact (d4 a hbw).2 hyw
        · exact ((PYs.2.2.2 a).2 hyw).symm
      · rw [(PX.2.2.2 a).2 hbw]
        by_cases hyw : Fy.Wg a
        · exact (PY.2.2.2 a).1 hyw
        · rw [(PY.2.2.2 a).2 hyw, (PYs.2.2.2 a).2 hyw, (PB.2.2.2 a).2 hbw]
  subst hX
  exact ⟨hy, hYh, hBX, PY⟩

/-! ### Catch-up runs -/

/-- one step of the lane model on the grid, without the barrier -/
def rawStep (arith : Arith) (kernel : List Instr) (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32)
    (h : GLC gx gy gz n) : Option (GLC gx gy gz n) :=
  (stepLane arith kernel w l (h.view k)).map fun b => h.setBlock k b

/-- a step that is not complete: lane `l` of warp `w` of block `k`; `coll` is true if the step is
the step of a collective instruction (then it is the step of all lanes of the warp) -/
structure PStep (gx gy gz n : Nat) where
  k : BlockId gx gy gz
  w : Fin n
  l : Fin 32
  coll : Bool
  /-- the accesses of each lane of the step -/
  ev : Fin 32 → List Access
  /-- the async state of each lane of the step before the step -/
  asB : Fin 32 → AsyncState
  /-- the async state of each lane of the step after the step -/
  asA : Fin 32 → AsyncState
  /-- the bytes of the shared memory of the block that the step writes -/
  wS : BitVec 32 → Prop
  /-- the values that the step writes to the shared memory -/
  vS : BitVec 32 → BitVec 8
  /-- the bytes of the global memory that the step writes -/
  wG : BitVec 64 → Prop
  /-- the values that the step writes to the global memory -/
  vG : BitVec 64 → BitVec 8

/-- the lanes of a step -/
def PStep.dom (y : PStep gx gy gz n) (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32) : Prop :=
  k = y.k ∧ w = y.w ∧ (l = y.l ∨ y.coll = true)

/-- each byte of the footprint is in an event of the log that is not closed -/
def Justified (log : BlockId gx gy gz → List (Event n)) (y : PStep gx gy gz n)
    (F : Foot gx gy gz n) : Prop :=
  (∀ k w l, F.L k w l ↔ y.dom k w l) ∧
  (∀ k a, F.Rs k a → k = y.k ∧ ∃ e, e ∈ log y.k ∧ e.closed = false ∧ y.dom y.k e.warp e.lane ∧
    e.access.write = false ∧ e.access.range.hasShared a) ∧
  (∀ k a, F.Ws k a → k = y.k ∧ ∃ e, e ∈ log y.k ∧ e.closed = false ∧ y.dom y.k e.warp e.lane ∧
    e.access.write = true ∧ e.access.range.hasShared a) ∧
  (∀ a, F.Rg a → ∃ e, e ∈ log y.k ∧ e.closed = false ∧ y.dom y.k e.warp e.lane ∧
    e.access.write = false ∧ e.access.range.hasGlobal a) ∧
  (∀ a, F.Wg a → ∃ e, e ∈ log y.k ∧ e.closed = false ∧ y.dom y.k e.warp e.lane ∧
    e.access.write = true ∧ e.access.range.hasGlobal a)

/-- two events of the log that are not closed, of different lanes, conflict only if the two are
writes; the events of different blocks do not conflict -/
def LogOK (log : BlockId gx gy gz → List (Event n)) : Prop :=
  (∀ k e f, e ∈ log k → f ∈ log k → e.closed = false → f.closed = false →
    ¬ (e.warp = f.warp ∧ e.lane = f.lane) → e.conflict f →
    e.access.write = true ∧ f.access.write = true ∧ e.access.range = f.access.range) ∧
  (∀ j k e f, j ≠ k → e ∈ log j → f ∈ log k → e.access.range.isGlobal = true → ¬ e.conflict f)

theorem isGlobal_of_hasGlobal {r : Range} {a : BitVec 64} (h : r.hasGlobal a) :
    r.isGlobal = true := by
  cases r with
  | shared _ _ => exact absurd h (by simp [Range.hasGlobal])
  | global _ _ => rfl

/-- the steps `b` and `y` have no lane in common -/
def DomDisj (b y : PStep gx gy gz n) : Prop := ∀ k w l, ¬ (b.dom k w l ∧ y.dom k w l)

theorem DomDisj.symm {b y : PStep gx gy gz n} (h : DomDisj b y) : DomDisj y b :=
  fun k w l hh => h k w l ⟨hh.2, hh.1⟩

theorem disj_of_justified {log : BlockId gx gy gz → List (Event n)} (hlog : LogOK log)
    {b y : PStep gx gy gz n} {Fb Fy : Foot gx gy gz n} (hb : Justified log b Fb)
    (hy : Justified log y Fy) (hdom : DomDisj b y) {cb cby : GLC gx gy gz n}
    (hvs : ∀ k a, Fb.Ws k a → Fy.Ws k a → cb.grid.shared k a = cby.grid.shared k a)
    (hvg : ∀ a, Fb.Wg a → Fy.Wg a → cb.grid.global a = cby.grid.global a) :
    Disj Fb Fy cb cby := by
  obtain ⟨bL, bRs, bWs, bRg, bWg⟩ := hb
  obtain ⟨yL, yRs, yWs, yRg, yWg⟩ := hy
  have hne : ∀ (e f : Event n), b.k = y.k → b.dom b.k e.warp e.lane → y.dom y.k f.warp f.lane →
      ¬ (e.warp = f.warp ∧ e.lane = f.lane) := by
    intro e f hk he hf hh
    apply hdom b.k e.warp e.lane
    refine ⟨he, ?_⟩
    rw [hh.1, hh.2, hk]
    exact hf
  -- conflicts between events of the two steps, one of them a read
  have key : ∀ (e f : Event n), e ∈ log b.k → f ∈ log y.k → e.closed = false → f.closed = false →
      b.dom b.k e.warp e.lane → y.dom y.k f.warp f.lane →
      (e.access.write = true ∧ f.access.write = false ∨
        e.access.write = false ∧ f.access.write = true) →
      ((∃ a, e.access.range.hasShared a ∧ f.access.range.hasShared a) ∧ b.k = y.k ∨
        (∃ a, e.access.range.hasGlobal a ∧ f.access.range.hasGlobal a)) → False := by
    intro e f he hf hec hfc hed hfd hw hov
    have hw' : e.access.write = true ∨ f.access.write = true := by
      rcases hw with h | h
      · exact Or.inl h.1
      · exact Or.inr h.2
    by_cases hk : b.k = y.k
    · have hcf : e.conflict f := by
        refine ⟨?_, hw'⟩
        rcases hov with ⟨h1, _⟩ | h1
        · exact Or.inl h1
        · exact Or.inr h1
      rw [← hk] at hf
      obtain ⟨w1, w2, _⟩ := hlog.1 b.k e f he hf hec hfc (hne e f hk hed hfd) hcf
      rcases hw with h | h
      · rw [h.2] at w2; cases w2
      · rw [h.1] at w1; cases w1
    · rcases hov with ⟨_, h1⟩ | ⟨a, h1, h2⟩
      · exact hk h1
      · exact hlog.2 b.k y.k e f hk he hf (isGlobal_of_hasGlobal h1) ⟨Or.inr ⟨a, h1, h2⟩, hw'⟩
  refine ⟨fun k w l h1 h2 => hdom k w l ⟨(bL k w l).1 h1, (yL k w l).1 h2⟩, ?_, ?_, ?_, ?_⟩
  · intro k a hw
    obtain ⟨hk, e, he, hec, hed, hew, hea⟩ := bWs k a hw
    refine ⟨?_, hvs k a hw⟩
    intro hr
    obtain ⟨hk', f, hf, hfc, hfd, hfw, hfa⟩ := yRs k a hr
    exact key e f he hf hec hfc hed hfd (Or.inl ⟨hew, hfw⟩)
      (Or.inl ⟨⟨a, hea, hfa⟩, hk.symm.trans hk'⟩)
  · intro k a hw hr
    obtain ⟨hk', f, hf, hfc, hfd, hfw, hfa⟩ := yWs k a hw
    obtain ⟨hk, e, he, hec, hed, hew, hea⟩ := bRs k a hr
    exact key e f he hf hec hfc hed hfd (Or.inr ⟨hew, hfw⟩)
      (Or.inl ⟨⟨a, hea, hfa⟩, hk.symm.trans hk'⟩)
  · intro a hw
    obtain ⟨e, he, hec, hed, hew, hea⟩ := bWg a hw
    refine ⟨?_, hvg a hw⟩
    intro hr
    obtain ⟨f, hf, hfc, hfd, hfw, hfa⟩ := yRg a hr
    exact key e f he hf hec hfc hed hfd (Or.inl ⟨hew, hfw⟩) (Or.inr ⟨a, hea, hfa⟩)
  · intro a hw hr
    obtain ⟨f, hf, hfc, hfd, hfw, hfa⟩ := yWg a hw
    obtain ⟨e, he, hec, hed, hew, hea⟩ := bRg a hr
    exact key e f he hf hec hfc hed hfd (Or.inr ⟨hew, hfw⟩) (Or.inr ⟨a, hea, hfa⟩)

/-- the accesses of lane `x` of warp `w` of block `k` in a step at the instruction `instr` -/
def evAt (arith : Arith) (instr : Instr) (g : Grid gx gy gz n) (k : BlockId gx gy gz) (w : Fin n)
    (x : Fin 32) : List Access :=
  if goL instr (g.warp k w x) = true then instr.core.accesses arith ((g.view k).view w) x else []

/-- the two grids have the same bytes in the ranges of the accesses of the list that are not
writes (shared memory of block `k`, global memory) -/
def ReadsEq (ev : List Access) (g g' : Grid gx gy gz n) (k : BlockId gx gy gz) : Prop :=
  ∀ acc, acc ∈ ev → acc.write = false →
    (∀ a, acc.range.hasShared a → g'.shared k a = g.shared k a) ∧
    (∀ a, acc.range.hasGlobal a → g'.global a = g.global a)

theorem evAt_congr (arith : Arith) (instr : Instr) (g g' : Grid gx gy gz n) (k : BlockId gx gy gz)
    (w : Fin n) (x : Fin 32) (hc : instr.core.collective = true → g'.warp k w = g.warp k w)
    (hw : g'.warp k w x = g.warp k w x) (ha : g'.async k w x = g.async k w x)
    (hr : ReadsEq (evAt arith instr g k w x) g g' k) :
    evAt arith instr g' k w x = evAt arith instr g k w x := by
  unfold evAt at hr ⊢
  rw [hw]
  split
  · next hgo =>
    rw [ite_eq_left hgo] at hr
    exact (accesses_congr arith instr.core x ((g.view k).view w) ((g'.view k).view w) hw.symm
      ha.symm (fun h => (hc h).symm)
      (fun a ⟨acc, hacc, hwr, hr'⟩ => ((hr acc hacc hwr).1 a hr').symm)
      (fun a ⟨acc, hacc, hwr, hr'⟩ => ((hr acc hacc hwr).2 a hr').symm)).symm
  · rfl

/-- the data of the step `y` (accesses, async states) are the data of the step from `h` to `h1` -/
def DataOK (arith : Arith) (kernel : List Instr) (y : PStep gx gy gz n) (h h1 : GLC gx gy gz n) :
    Prop :=
  ∀ instr, kernel[(h.pos y.k y.w y.l).pc]? = some instr → ∀ x, y.dom y.k y.w x →
    y.ev x = evAt arith instr h.grid y.k y.w x ∧ y.asB x = h.grid.async y.k y.w x ∧
    y.asA x = h1.grid.async y.k y.w x

theorem DataOK.congr {arith : Arith} {kernel : List Instr} {y : PStep gx gy gz n}
    {h h1 h' h1' : GLC gx gy gz n} (hd : DataOK arith kernel y h h1)
    (hc : ∃ instr, kernel[(h.pos y.k y.w y.l).pc]? = some instr ∧ y.coll = instr.core.collective)
    (hpos : h'.pos y.k y.w y.l = h.pos y.k y.w y.l)
    (hB : ∀ x, y.dom y.k y.w x → h'.grid.warp y.k y.w x = h.grid.warp y.k y.w x ∧
      h'.grid.async y.k y.w x = h.grid.async y.k y.w x)
    (hR : ∀ x, y.dom y.k y.w x → ReadsEq (y.ev x) h.grid h'.grid y.k)
    (hA : ∀ x, y.dom y.k y.w x → h1'.grid.async y.k y.w x = h1.grid.async y.k y.w x) :
    DataOK arith kernel y h' h1' := by
  intro instr hi x hx
  rw [hpos] at hi
  obtain ⟨e1, e2, e3⟩ := hd instr hi x hx
  refine ⟨?_, e2.trans (hB x hx).2.symm, e3.trans (hA x hx).symm⟩
  rw [e1]
  symm
  apply evAt_congr
  · intro hcl
    obtain ⟨instr', hi', hcoll⟩ := hc
    rw [hi] at hi'
    cases hi'
    funext x'
    exact (hB x' ⟨rfl, rfl, Or.inr (hcoll.trans hcl)⟩).1
  · exact (hB x hx).1
  · exact (hB x hx).2
  · rw [← e1]
    exact hR x hx

/-- the conditions on one step of a catch-up run -/
def StepOK (arith : Arith) (kernel : List Instr) (log : BlockId gx gy gz → List (Event n))
    (y : PStep gx gy gz n) (h h1 : GLC gx gy gz n) : Prop :=
  ∃ F : Foot gx gy gz n,
    LFoot (rawStep arith kernel y.k y.w y.l) F h h1 ∧
    Justified log y F ∧
    (∀ x, y.dom y.k y.w x →
      (h.pos y.k y.w x).status = Status.running ∧ (h1.pos y.k y.w x).status = Status.running) ∧
    (∃ instr, kernel[(h.pos y.k y.w y.l).pc]? = some instr ∧ y.coll = instr.core.collective) ∧
    (y.coll = true → ∀ x, h.pos y.k y.w x = h.pos y.k y.w y.l) ∧
    DataOK arith kernel y h h1 ∧
    (∀ x, y.dom y.k y.w x → ∀ acc, acc ∈ y.ev x → acc.write = false →
      (∀ a, acc.range.hasShared a → F.Rs y.k a) ∧ (∀ a, acc.range.hasGlobal a → F.Rg a)) ∧
    ((∀ a, F.Ws y.k a ↔ y.wS a) ∧ (∀ a, F.Ws y.k a → h1.grid.shared y.k a = y.vS a) ∧
      (∀ a, F.Wg a ↔ y.wG a) ∧ (∀ a, F.Wg a → h1.grid.global a = y.vG a))

/-- a run of steps of lanes that are behind: each step is a real step, the lane runs after the
step, and the accesses of the step are events of the log that are not closed -/
inductive Catch (arith : Arith) (kernel : List Instr) (log : BlockId gx gy gz → List (Event n)) :
    List (PStep gx gy gz n) → GLC gx gy gz n → GLC gx gy gz n → Prop
  | nil (h : GLC gx gy gz n) : Catch arith kernel log [] h h
  | cons {y : PStep gx gy gz n} {cs : List (PStep gx gy gz n)} {h h1 t : GLC gx gy gz n}
      (hok : StepOK arith kernel log y h h1) (hrest : Catch arith kernel log cs h1 t) :
      Catch arith kernel log (y :: cs) h t

variable {arith : Arith} {kernel : List Instr} {log : BlockId gx gy gz → List (Event n)}

theorem dom_self (y : PStep gx gy gz n) : y.dom y.k y.w y.l := ⟨rfl, rfl, Or.inl rfl⟩

/-- the positions and registers of a lane that is not in the step do not change -/
theorem StepOK.frame {y : PStep gx gy gz n} {h h1 : GLC gx gy gz n}
    (hok : StepOK arith kernel log y h h1) {k : BlockId gx gy gz} {w : Fin n} {l : Fin 32}
    (hd : ¬ y.dom k w l) :
    h1.pos k w l = h.pos k w l ∧ h1.grid.warp k w l = h.grid.warp k w l ∧
      h1.grid.async k w l = h.grid.async k w l := by
  obtain ⟨F, hf, hj, _⟩ := hok
  exact (hf.patch_self.2.1 k w l).2 (fun hl => hd ((hj.1 k w l).1 hl))

theorem StepOK.params {y : PStep gx gy gz n} {h h1 : GLC gx gy gz n}
    (hok : StepOK arith kernel log y h h1) : h1.grid.params = h.grid.params := by
  obtain ⟨F, hf, _⟩ := hok
  exact hf.patch_self.1

/-- two steps write the same values to the bytes that the two steps write -/
def ValC (b y : PStep gx gy gz n) : Prop :=
  (b.k = y.k → ∀ a, b.wS a → y.wS a → b.vS a = y.vS a) ∧
  (∀ a, b.wG a → y.wG a → b.vG a = y.vG a)

theorem ValC.symm {b y : PStep gx gy gz n} (h : ValC b y) : ValC y b :=
  ⟨fun hk a h1 h2 => (h.1 hk.symm a h2 h1).symm, fun a h1 h2 => (h.2 a h2 h1).symm⟩

/-- each two steps of the list with no common lane write the same values to common bytes -/
def ValOK (cs : List (PStep gx gy gz n)) : Prop :=
  ∀ b, b ∈ cs → ∀ y, y ∈ cs → DomDisj b y → ValC b y

/-- two adjacent steps of a catch-up run with no common lane commute -/
theorem StepOK.swap (hlog : LogOK log) {b y : PStep gx gy gz n} {h hb hby : GLC gx gy gz n}
    (hB : StepOK arith kernel log b h hb) (hY : StepOK arith kernel log y hb hby)
    (hdom : DomDisj b y) (hval : ValC b y) :
    ∃ hy, StepOK arith kernel log y h hy ∧ StepOK arith kernel log b hy hby := by
  have frB := fun (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32) (hd : ¬ b.dom k w l) =>
    hB.frame hd
  have frY := fun (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32) (hd : ¬ y.dom k w l) =>
    hY.frame hd
  obtain ⟨Fb, fB, jB, rB, iB, cB, dB, eB, vB⟩ := hB
  obtain ⟨Fy, fY, jY, rY, iY, cY, dY, eY, vY⟩ := hY
  have hvs : ∀ k a, Fb.Ws k a → Fy.Ws k a → hb.grid.shared k a = hby.grid.shared k a := by
    intro k a h1 h2
    have hk1 : k = b.k := (jB.2.2.1 k a h1).1
    have hk2 : k = y.k := (jY.2.2.1 k a h2).1
    have hbk : b.k = y.k := hk1.symm.trans hk2
    subst hk1
    have h2' : Fy.Ws y.k a := by rw [← hbk]; exact h2
    have e1 := vB.2.1 a h1
    have e2 := vY.2.1 a h2'
    rw [e1, hbk, e2]
    exact hval.1 hbk a ((vB.1 a).1 h1) ((vY.1 a).1 h2')
  have hvg : ∀ a, Fb.Wg a → Fy.Wg a → hb.grid.global a = hby.grid.global a := by
    intro a h1 h2
    rw [vB.2.2.2 a h1, vY.2.2.2 a h2]
    exact hval.2 a ((vB.2.2.1 a).1 h1) ((vY.2.2.1 a).1 h2)
  have PYs := fY.patch_self
  have PB := fB.patch_self
  have hdisj := disj_of_justified hlog jB jY hdom hvs hvg
  obtain ⟨hy, fY', fB', PY⟩ := comm fB fY hdisj
  have ynb : ∀ x, y.dom y.k y.w x → ¬ b.dom y.k y.w x := fun x hx hbx => hdom _ _ _ ⟨hbx, hx⟩
  have bny : ∀ x, b.dom b.k b.w x → ¬ y.dom b.k b.w x := fun x hx hyx => hdom _ _ _ ⟨hx, hyx⟩
  have hyh : ∀ x, b.dom b.k b.w x → hy.pos b.k b.w x = h.pos b.k b.w x := fun x hx =>
    ((PY.2.1 b.k b.w x).2 (fun hl => bny x hx ((jY.1 _ _ _).1 hl))).1
  refine ⟨hy, ⟨Fy, fY', jY, ?_, ?_, ?_, ?_, eY, ?_⟩, ⟨Fb, fB', jB, ?_, ?_, ?_, ?_, eB, ?_⟩⟩
  · intro x hx
    refine ⟨?_, ?_⟩
    · rw [← (frB _ _ _ (ynb x hx)).1]; exact (rY x hx).1
    · rw [((PY.2.1 y.k y.w x).1 ((jY.1 _ _ _).2 hx)).1]; exact (rY x hx).2
  · rw [← (frB _ _ _ (ynb y.l (dom_self y))).1]; exact iY
  · intro hc x
    rw [← (frB _ _ _ (ynb x ⟨rfl, rfl, Or.inr hc⟩)).1, ← (frB _ _ _ (ynb y.l (dom_self y))).1]
    exact cY hc x
  · refine dY.congr iY (frB _ _ _ (ynb y.l (dom_self y))).1.symm (fun x hx => ?_)
      (fun x hx acc hacc hwr => ?_) (fun x hx => ?_)
    · obtain ⟨_, q2, q3⟩ := frB _ _ _ (ynb x hx)
      exact ⟨q2.symm, q3.symm⟩
    · obtain ⟨es, eg⟩ := eY x hx acc hacc hwr
      exact ⟨fun a ha => ((PB.2.2.1 y.k a).2 (fun hw => (hdisj.2.1 y.k a hw).1 (es a ha))).symm,
        fun a ha => ((PB.2.2.2 a).2 (fun hw => (hdisj.2.2.2.1 a hw).1 (eg a ha))).symm⟩
    · exact ((PY.2.1 y.k y.w x).1 ((jY.1 _ _ _).2 hx)).2.2
  · exact ⟨vY.1, fun a hw => ((PY.2.2.1 y.k a).1 hw).trans (vY.2.1 a hw), vY.2.2.1,
      fun a hw => ((PY.2.2.2 a).1 hw).trans (vY.2.2.2 a hw)⟩
  · intro x hx
    refine ⟨?_, ?_⟩
    · rw [hyh x hx]; exact (rB x hx).1
    · rw [(frY _ _ _ (bny x hx)).1]; exact (rB x hx).2
  · rw [hyh b.l (dom_self b)]; exact iB
  · intro hc x
    rw [hyh x ⟨rfl, rfl, Or.inr hc⟩, hyh b.l (dom_self b)]
    exact cB hc x
  · refine dB.congr iB (hyh b.l (dom_self b)) (fun x hx => ?_)
      (fun x hx acc hacc hwr => ?_) (fun x hx => ?_)
    · exact ((PY.2.1 b.k b.w x).2 (fun hl => bny x hx ((jY.1 _ _ _).1 hl))).2
    · obtain ⟨es, eg⟩ := eB x hx acc hacc hwr
      exact ⟨fun a ha => (PY.2.2.1 b.k a).2 (fun hw => hdisj.2.2.1 b.k a hw (es a ha)),
        fun a ha => (PY.2.2.2 a).2 (fun hw => hdisj.2.2.2.2 a hw (eg a ha))⟩
    · exact (frY _ _ _ (bny x hx)).2.2
  · refine ⟨vB.1, fun a hw => ?_, vB.2.2.1, fun a hw => ?_⟩
    · by_cases hyw : Fy.Ws b.k a
      · exact (hvs b.k a hw hyw).symm.trans (vB.2.1 a hw)
      · exact ((PYs.2.2.1 b.k a).2 hyw).trans (vB.2.1 a hw)
    · by_cases hyw : Fy.Wg a
      · exact (hvg a hw hyw).symm.trans (vB.2.2.2 a hw)
      · exact ((PYs.2.2.2 a).2 hyw).trans (vB.2.2.2 a hw)

/-- a step of a catch-up run can move to the front if it has no common lane with the steps
before it -/
theorem Catch.move (hlog : LogOK log) :
    ∀ (pre : List (PStep gx gy gz n)) (y : PStep gx gy gz n) (post : List (PStep gx gy gz n))
      (h t : GLC gx gy gz n),
      Catch arith kernel log (pre ++ y :: post) h t → (∀ b, b ∈ pre → DomDisj b y ∧ ValC b y) →
      Catch arith kernel log (y :: (pre ++ post)) h t := by
  intro pre
  induction pre with
  | nil => intro y post h t hc _; exact hc
  | cons b pre ih =>
    intro y post h t hc hd
    cases hc with
    | cons hok hrest =>
      have h2 := ih y post _ t hrest (fun b' hb' => hd b' (by simp [hb']))
      cases h2 with
      | cons hokY hrest2 =>
        obtain ⟨hy, sY, sB⟩ := StepOK.swap hlog hok hokY (hd b (by simp)).1 (hd b (by simp)).2
        exact Catch.cons sY (Catch.cons sB hrest2)

theorem Catch.append {cs cs' : List (PStep gx gy gz n)} {h m t : GLC gx gy gz n}
    (h1 : Catch arith kernel log cs h m) (h2 : Catch arith kernel log cs' m t) :
    Catch arith kernel log (cs ++ cs') h t := by
  induction h1 with
  | nil h => exact h2
  | cons hok _ ih => exact Catch.cons hok (ih h2)

theorem Catch.split : ∀ (pre : List (PStep gx gy gz n)) {rest : List (PStep gx gy gz n)}
    {h t : GLC gx gy gz n}, Catch arith kernel log (pre ++ rest) h t →
    ∃ m, Catch arith kernel log pre h m ∧ Catch arith kernel log rest m t := by
  intro pre
  induction pre with
  | nil => intro rest h t hc; exact ⟨h, Catch.nil h, hc⟩
  | cons b pre ih =>
    intro rest h t hc
    cases hc with
    | cons hok hrest =>
      obtain ⟨m, h1, h2⟩ := ih hrest
      exact ⟨m, Catch.cons hok h1, h2⟩

theorem Justified.mono {log' : BlockId gx gy gz → List (Event n)} {y : PStep gx gy gz n}
    {F : Foot gx gy gz n} (hm : ∀ e, e ∈ log y.k → e ∈ log' y.k) (hj : Justified log y F) :
    Justified log' y F := by
  obtain ⟨j1, j2, j3, j4, j5⟩ := hj
  refine ⟨j1, fun k a ha => ?_, fun k a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨hk, e, he, r⟩ := j2 k a ha; exact ⟨hk, e, hm e he, r⟩
  · obtain ⟨hk, e, he, r⟩ := j3 k a ha; exact ⟨hk, e, hm e he, r⟩
  · obtain ⟨e, he, r⟩ := j4 a ha; exact ⟨e, hm e he, r⟩
  · obtain ⟨e, he, r⟩ := j5 a ha; exact ⟨e, hm e he, r⟩

theorem StepOK.mono {log' : BlockId gx gy gz → List (Event n)} {y : PStep gx gy gz n}
    {h h1 : GLC gx gy gz n} (hm : ∀ e, e ∈ log y.k → e ∈ log' y.k)
    (hok : StepOK arith kernel log y h h1) : StepOK arith kernel log' y h h1 := by
  obtain ⟨F, a, b, c⟩ := hok
  exact ⟨F, a, b.mono hm, c⟩

theorem Catch.mono {log' : BlockId gx gy gz → List (Event n)} {cs : List (PStep gx gy gz n)}
    {h t : GLC gx gy gz n} (hc : Catch arith kernel log cs h t)
    (hm : ∀ y, y ∈ cs → ∀ e, e ∈ log y.k → e ∈ log' y.k) : Catch arith kernel log' cs h t := by
  induction hc with
  | nil h => exact Catch.nil h
  | cons hok _ ih =>
    exact Catch.cons (hok.mono (hm _ (by simp))) (ih (fun y hy => hm y (by simp [hy])))

/-- a lane that is in no step of the run keeps its position and registers -/
theorem Catch.absent {cs : List (PStep gx gy gz n)} {h t : GLC gx gy gz n}
    (hc : Catch arith kernel log cs h t) {k : BlockId gx gy gz} {w : Fin n} {l : Fin 32}
    (ha : ∀ b, b ∈ cs → ¬ b.dom k w l) :
    t.pos k w l = h.pos k w l ∧ t.grid.warp k w l = h.grid.warp k w l ∧
      t.grid.async k w l = h.grid.async k w l := by
  induction hc with
  | nil h => exact ⟨rfl, rfl, rfl⟩
  | cons hok _ ih =>
    obtain ⟨p1, p2, p3⟩ := ih (fun b hb => ha b (by simp [hb]))
    obtain ⟨q1, q2, q3⟩ := hok.frame (ha _ (by simp))
    exact ⟨p1.trans q1, p2.trans q2, p3.trans q3⟩

theorem Catch.params {cs : List (PStep gx gy gz n)} {h t : GLC gx gy gz n}
    (hc : Catch arith kernel log cs h t) : t.grid.params = h.grid.params := by
  induction hc with
  | nil h => rfl
  | cons hok _ ih => exact ih.trans hok.params

/-- a lane of a step of the run runs at the start of the run -/
theorem Catch.running_start {cs : List (PStep gx gy gz n)} {h t : GLC gx gy gz n}
    (hc : Catch arith kernel log cs h t) {k : BlockId gx gy gz} {w : Fin n} {l : Fin 32}
    {b : PStep gx gy gz n} (hb : b ∈ cs) (hd : b.dom k w l) :
    (h.pos k w l).status = Status.running := by
  induction hc with
  | nil h => cases hb
  | @cons y cs h h1 t hok _ ih =>
    by_cases hy : y.dom k w l
    · obtain ⟨F, _, _, hrun, _⟩ := hok
      obtain ⟨hk, hw, hl⟩ := hy
      subst hk; subst hw
      exact (hrun l ⟨rfl, rfl, hl⟩).1
    · rw [← (hok.frame hy).1]
      rcases List.mem_cons.1 hb with e | hb'
      · exact absurd (e ▸ hd) hy
      · exact ih hb'

/-- a lane of a step of the run runs at the end of the run -/
theorem Catch.running_end {cs : List (PStep gx gy gz n)} {h t : GLC gx gy gz n}
    (hc : Catch arith kernel log cs h t) {k : BlockId gx gy gz} {w : Fin n} {l : Fin 32}
    {b : PStep gx gy gz n} (hb : b ∈ cs) (hd : b.dom k w l) :
    (t.pos k w l).status = Status.running := by
  induction hc generalizing b with
  | nil h => cases hb
  | @cons y cs h h1 t hok hrest ih =>
    by_cases hex : ∃ b', b' ∈ cs ∧ b'.dom k w l
    · obtain ⟨b', hb', hd'⟩ := hex
      exact ih hb' hd'
    · have hab : ∀ b', b' ∈ cs → ¬ b'.dom k w l := fun b' hb' hd' => hex ⟨b', hb', hd'⟩
      rw [(hrest.absent hab).1]
      have hy : y.dom k w l := by
        rcases List.mem_cons.1 hb with e | hb'
        · exact e ▸ hd
        · exact absurd hd (hab b hb')
      obtain ⟨F, _, _, hrun, _⟩ := hok
      obtain ⟨hk, hw, hl⟩ := hy
      subst hk; subst hw
      exact (hrun l ⟨rfl, rfl, hl⟩).2

/-- the first step of the list that has the lane -/
theorem first_present (cs : List (PStep gx gy gz n)) (k : BlockId gx gy gz) (w : Fin n)
    (l : Fin 32) (h : ∃ b, b ∈ cs ∧ b.dom k w l) :
    ∃ pre y post, cs = pre ++ y :: post ∧ y.dom k w l ∧ ∀ b, b ∈ pre → ¬ b.dom k w l := by
  induction cs with
  | nil => obtain ⟨b, hb, _⟩ := h; cases hb
  | cons c cs ih =>
    by_cases hc : c.dom k w l
    · exact ⟨[], c, cs, rfl, hc, fun b hb => by cases hb⟩
    · obtain ⟨b, hb, hd⟩ := h
      have : ∃ b, b ∈ cs ∧ b.dom k w l := by
        rcases List.mem_cons.1 hb with e | hb'
        · exact absurd (e ▸ hd) hc
        · exact ⟨b, hb', hd⟩
      obtain ⟨pre, y, post, e, hy, hpre⟩ := ih this
      refine ⟨c :: pre, y, post, by simp [e], hy, fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with e | hb'
      · exact e ▸ hc
      · exact hpre b hb'

/-- new positions for the lanes of `Z` -/
noncomputable def repos (Z : BlockId gx gy gz → Fin n → Fin 32 → Prop)
    (q : BlockId gx gy gz → Fin n → Fin 32 → Pos) (h : GLC gx gy gz n) : GLC gx gy gz n :=
  open Classical in
  { grid := h.grid, pos := fun k w l => if Z k w l then q k w l else h.pos k w l }

theorem repos_in {Z : BlockId gx gy gz → Fin n → Fin 32 → Prop}
    {q : BlockId gx gy gz → Fin n → Fin 32 → Pos} {h : GLC gx gy gz n} {k : BlockId gx gy gz}
    {w : Fin n} {l : Fin 32} (hz : Z k w l) : (repos Z q h).pos k w l = q k w l := by
  simp [repos, hz]

theorem repos_out {Z : BlockId gx gy gz → Fin n → Fin 32 → Prop}
    {q : BlockId gx gy gz → Fin n → Fin 32 → Pos} {h : GLC gx gy gz n} {k : BlockId gx gy gz}
    {w : Fin n} {l : Fin 32} (hz : ¬ Z k w l) : (repos Z q h).pos k w l = h.pos k w l := by
  simp [repos, hz]

/-- a step does not see the positions of lanes that are not in the step -/
theorem StepOK.repos {y : PStep gx gy gz n} {h h1 : GLC gx gy gz n}
    (hok : StepOK arith kernel log y h h1) (Z : BlockId gx gy gz → Fin n → Fin 32 → Prop)
    (q : BlockId gx gy gz → Fin n → Fin 32 → Pos) (hz : ∀ k w l, y.dom k w l → ¬ Z k w l) :
    StepOK arith kernel log y (repos Z q h) (repos Z q h1) := by
  have fr := fun (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32) (hd : ¬ y.dom k w l) =>
    hok.frame hd
  obtain ⟨F, hf, hj, hrun, hins, hcoll, hdat, hrd, hval⟩ := hok
  have hps := hf.patch_self
  have ag : Agree F h (Model.repos Z q h) := by
    refine ⟨rfl, fun k w l hl => ⟨?_, rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ => rfl⟩
    exact repos_out (hz k w l ((hj.1 k w l).1 hl))
  obtain ⟨h1', hf', hp⟩ := hf.transfer ag
  have e : h1' = Model.repos Z q h1 := by
    apply glc_ext'
    · rw [hp.1]; exact hps.1.symm
    · intro k w l
      by_cases hl : F.L k w l
      · obtain ⟨p1, p2, p3⟩ := (hp.2.1 k w l).1 hl
        exact ⟨p1.trans (repos_out (hz k w l ((hj.1 k w l).1 hl))).symm, p2, p3⟩
      · obtain ⟨p1, p2, p3⟩ := (hp.2.1 k w l).2 hl
        obtain ⟨q1, q2, q3⟩ := (hps.2.1 k w l).2 hl
        refine ⟨?_, p2.trans q2.symm, p3.trans q3.symm⟩
        rw [p1]
        by_cases hzz : Z k w l
        · rw [repos_in hzz, repos_in hzz]
        · rw [repos_out hzz, repos_out hzz, q1]
    · intro k a
      by_cases hw : F.Ws k a
      · exact (hp.2.2.1 k a).1 hw
      · rw [(hp.2.2.1 k a).2 hw]; exact ((hps.2.2.1 k a).2 hw).symm
    · intro a
      by_cases hw : F.Wg a
      · exact (hp.2.2.2 a).1 hw
      · rw [(hp.2.2.2 a).2 hw]; exact ((hps.2.2.2 a).2 hw).symm
  subst e
  have hpos : ∀ x, y.dom y.k y.w x → (Model.repos Z q h).pos y.k y.w x = h.pos y.k y.w x :=
    fun x hx => repos_out (hz _ _ _ hx)
  have hpos1 : ∀ x, y.dom y.k y.w x → (Model.repos Z q h1).pos y.k y.w x = h1.pos y.k y.w x :=
    fun x hx => repos_out (hz _ _ _ hx)
  refine ⟨F, hf', hj, fun x hx => ?_, ?_, fun hc x => ?_, ?_, hrd, hval⟩
  · rw [hpos x hx, hpos1 x hx]; exact hrun x hx
  · rw [hpos y.l (dom_self y)]; exact hins
  · rw [hpos x ⟨rfl, rfl, Or.inr hc⟩, hpos y.l (dom_self y)]; exact hcoll hc x
  · exact hdat.congr hins (hpos y.l (dom_self y)) (fun _ _ => ⟨rfl, rfl⟩)
      (fun _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)

theorem Catch.repos {cs : List (PStep gx gy gz n)} {h t : GLC gx gy gz n}
    (hc : Catch arith kernel log cs h t) (Z : BlockId gx gy gz → Fin n → Fin 32 → Prop)
    (q : BlockId gx gy gz → Fin n → Fin 32 → Pos)
    (hz : ∀ b, b ∈ cs → ∀ k w l, b.dom k w l → ¬ Z k w l) :
    Catch arith kernel log cs (Model.repos Z q h) (Model.repos Z q t) := by
  induction hc with
  | nil h => exact Catch.nil _
  | cons hok _ ih =>
    exact Catch.cons (hok.repos Z q (hz _ (by simp))) (ih (fun b hb => hz b (by simp [hb])))

/-- if all lanes of a warp are at a collective instruction, and one lane of the warp is in no step
of the run, then no step of the run is a step of the warp -/
theorem Catch.no_warp {cs : List (PStep gx gy gz n)} {h t : GLC gx gy gz n}
    (hc : Catch arith kernel log cs h t) {k : BlockId gx gy gz} {w : Fin n} {a : Fin 32}
    (ha : ∀ b, b ∈ cs → ¬ b.dom k w a) (hall : ∀ x, h.pos k w x = h.pos k w a) {instr : Instr}
    (hins : kernel[(h.pos k w a).pc]? = some instr) (hcl : instr.core.collective = true) :
    ∀ b, b ∈ cs → ¬ (b.k = k ∧ b.w = w) := by
  induction hc with
  | nil h => intro b hb; cases hb
  | @cons y cs h h1 t hok hrest ih =>
    have hy : ¬ (y.k = k ∧ y.w = w) := by
      rintro ⟨hk, hw⟩
      obtain ⟨F, _, _, _, ⟨instr', hi', hc'⟩, _⟩ := hok
      subst hk; subst hw
      rw [hall y.l, hins] at hi'
      cases hi'
      exact ha y (by simp) ⟨rfl, rfl, Or.inr (hc'.trans hcl)⟩
    have hnd : ∀ x, ¬ y.dom k w x := fun x hd => hy ⟨hd.1.symm, hd.2.1.symm⟩
    intro b hb
    rcases List.mem_cons.1 hb with e | hb'
    · exact e ▸ hy
    · refine ih (fun b hb => ha b (by simp [hb])) (fun x => ?_) ?_ b hb'
      · rw [(hok.frame (hnd x)).1, (hok.frame (hnd a)).1]; exact hall x
      · rw [(hok.frame (hnd a)).1]; exact hins

end Model
