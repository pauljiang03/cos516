import Agent.Model.Helper.Graph.History

/-!
The lane side of the proof of `GraphRaceFree`: an invariant `Inv2` of the lane configurations of a
lane run (the invariant `Inv` of the proof of `LanesAgree`, with the history of the accesses of the
run), and the theorem `step_inv2`: each step of a lane run keeps the invariant and has no race with
the steps before it (`LaneRF`).
-/

namespace Model

variable {gx gy gz n : Nat} {arith : Arith} {kernel : List Instr}

/-! ### The step at the front of a catch-up run -/

/-- the step `y` at the front of a catch-up run: the conditions on the run stay true when the
step is done, and the step has no race with the history -/
theorem front_rf {log : BlockId gx gy gz → List (Event n)} {wc : GridConfig gx gy gz n}
    (hlog : LogOK log) (htr : TraceOK wc log) {pre post : List (PStep gx gy gz n)}
    {y : PStep gx gy gz n} {lc t h1 : GLC gx gy gz n} {H : Hist gx gy gz n}
    (hc : Catch arith kernel log (pre ++ y :: post) lc t) (hgt : t.grid = wc.grid)
    (hpre : ∀ b, b ∈ pre → DomDisj b y) (hok : StepOK arith kernel log y lc h1)

    (hP : PendOK log (pre ++ y :: post) H) (hH : HistOK log H)
    {b : LaneConfig n} :

    PendOK log (pre ++ post) (H.next y.k y.w (evF y) b) ∧
    HistOK log (H.next y.k y.w (evF y) b) ∧
    (∀ x acc, acc ∈ evF y x →
      (∀ j w' x' a0, j ≠ y.k → H.all j w' x' a0 →
        (∃ a, a0.range.hasGlobal a ∧ acc.range.hasGlobal a) →
        (a0.write = true ∨ acc.write = true) → False) ∧
      (∀ w' x' a0 c0, H.cur y.k w' x' a0 c0 → ¬ (w' = y.w ∧ x' = x) →
        a0.range.overlap acc.range → (a0.write = true ∨ acc.write = true) →
        a0.write = true ∧ acc.write = true ∧ a0.range = acc.range ∧
        c0 = false ∧ cpyOf (evF y x) = false ∧ a0.align = acc.align ∧
        a0.data = acc.data) ∧

      (∀ w' x' a0, H.all y.k w' x' a0 → a0.kind = AccessKind.copyLoad → a0.range.overlap acc.range →
        acc.write = true → False) ∧
      (∀ v x' c, AOpen (lc.grid.async y.k v x') c →
        AOpen (h1.grid.async y.k v x') c → acc.range.overlap (Range.shared c.1.dst 16) →
        acc.write = true ∧ acc.align = 1 ∧ ¬ (v = y.w ∧ x' = x))) := by
  have hy_mem : y ∈ pre ++ y :: post := by simp
  have hsub : ∀ y', y' ∈ pre ++ post → y' ∈ pre ++ y :: post := by
    intro y' hy'
    rcases List.mem_append.1 hy' with h | h
    · exact List.mem_append.2 (Or.inl h)
    · exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ h))
  have E : ∀ x acc, acc ∈ evF y x →
      ({ warp := y.w, lane := x, access := acc, closed := false } : Event n) ∈ log y.k := by
    intro x acc hacc
    obtain ⟨hd, ha⟩ := mem_evF.1 hacc
    exact hP.ev y hy_mem x hd acc ha

  have hkindH : ∀ y', y' ∈ pre ++ post → ∀ x acc, y'.dom y'.k y'.w x → acc ∈ y'.ev x →
      ∀ w' x' a0 c0, (H.next y.k y.w (evF y) b).cur y'.k w' x' a0 c0 →
      ¬ (w' = y'.w ∧ x' = x) → a0.range.overlap acc.range →
      (a0.write = true ∨ acc.write = true) →
      c0 = false ∧ cpyOf (y'.ev x) = false ∧ a0.align = acc.align ∧ a0.data = acc.data := by
    intro y' hy' x acc hd hacc w' x' a0 c0 hcur hne hov hw
    have old := hP.kindH y' (hsub y' hy') x acc hd hacc w' x' a0 c0
    rcases hcur with ⟨_, h⟩ | ⟨hk, _, h | ⟨hw', ha0, hcp⟩⟩
    · exact old h hne hov hw
    · exact old h hne hov hw
    · obtain ⟨hd0, ha0'⟩ := mem_evF.1 ha0
      have hne' : ¬ (y.w = y'.w ∧ x' = x) := by rw [← hw']; exact hne
      rw [evF_dom hd0] at hcp
      rcases List.mem_append.1 hy' with hin | hin
      · have hrel := (List.pairwise_append.1 hP.kind).2.2 y' hin y (List.mem_cons_self ..)
        obtain ⟨c1, c2, hal⟩ := hrel x x' acc a0 hd hd0 hacc ha0' hk
          (fun h => hne' ⟨h.1.symm, h.2.symm⟩) (ovl_symm hov) hw.symm
        exact ⟨by rw [hcp]; exact c2, c1, hal.1.symm, hal.2.symm⟩
      · have hrel := (List.pairwise_cons.1 (List.pairwise_append.1 hP.kind).2.1).1 y' hin
        obtain ⟨c1, c2, hal⟩ := hrel x' x a0 acc hd0 hd ha0' hacc hk.symm hne' hov hw
        exact ⟨by rw [hcp]; exact c1, c2, hal⟩
  refine ⟨⟨fun y' hy' => hP.ev y' (hsub y' hy'), ?_, ?_, fun y' hy' => hP.own y' (hsub y' hy'),

    hP.kind.sublist
      (List.Sublist.append (List.Sublist.refl pre) (List.sublist_cons_self y post)),
    hkindH⟩, ⟨?_, ?_⟩, ?_⟩
  · intro y' hy' x hx acc hacc a0 ha0 hcp hov hw
    rcases ha0 with ha0 | ⟨hk, hw', ha0⟩
    · exact hP.exec y' (hsub y' hy') x hx acc hacc a0 ha0 hcp hov hw
    · obtain ⟨hd, ha⟩ := mem_evF.1 ha0
      rcases List.mem_append.1 hy' with hin | hin
      · apply hpre y' hin y.k y.w x
        refine ⟨?_, hd⟩
        rw [← hk, ← hw']
        exact hx
      · have hpp := (List.pairwise_cons.1 (List.pairwise_append.1 hP.pair).2.1).1 y' hin
        refine hpp x ?_ hx a0 ha hcp acc hacc hov hw
        rw [hk, hw']
        exact hd
  · exact hP.pair.sublist (List.Sublist.append (List.Sublist.refl pre) (List.sublist_cons_self y post))
  · intro k w x acc ha
    rcases ha with ha | ⟨rfl, rfl, ha⟩
    · exact hH.1 k w x acc ha
    · exact ⟨false, E x acc ha⟩
  · intro k w x acc c ha
    rcases ha with ⟨_, ha⟩ | ⟨rfl, _, ha | ⟨rfl, ha, _⟩⟩
    · exact hH.2 k w x acc c ha
    · exact hH.2 _ w x acc c ha
    · exact E x acc ha
  · intro x acc hacc
    have hf := E x acc hacc
    obtain ⟨hd, hacc'⟩ := mem_evF.1 hacc
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j w' x' a0 hj ha0 hov hw
      obtain ⟨cl, he0⟩ := hH.1 j w' x' a0 ha0
      obtain ⟨a, h1', h2'⟩ := hov
      exact hlog.2 j y.k _ _ hj he0 hf (isGlobal_of_hasGlobal h1') ⟨Or.inr ⟨a, h1', h2'⟩, hw⟩
    · intro w' x' a0 c0 ha0 hne hov hw
      obtain ⟨w1, w2, hr⟩ := hlog.1 y.k _ _ (hH.2 y.k w' x' a0 c0 ha0) hf rfl rfl hne ⟨hov, hw⟩
      have hr' : a0.range = acc.range := hr
      obtain ⟨hc0, hcx, hal⟩ := hP.kindH y hy_mem x acc hd hacc' w' x' a0 c0 ha0 hne hov hw
      exact ⟨w1, w2, hr',hc0, by rw [evF_dom hd]; exact hcx, hal⟩
    · intro w' x' a0 ha0 hcp hov hw
      by_cases hsame : w' = y.w ∧ x' = x
      · obtain ⟨rfl, rfl⟩ := hsame
        exact hP.exec y hy_mem x' hd acc hacc' a0 ha0 hcp hov hw
      · obtain ⟨cl, he0⟩ := hH.1 y.k w' x' a0 ha0
        obtain ⟨hcl, hnw⟩ := htr.1 y.k _ he0 hcp
        have hcl' : cl = false := hcl
        subst hcl'
        have h3 := (hlog.1 y.k _ _ he0 hf rfl rfl hsame ⟨hov, Or.inr hw⟩).1
        rw [hnw] at h3
        cases h3
    · intro v x' c hB hA hov
      by_cases hsame : v = y.w ∧ x' = x
      · obtain ⟨rfl, rfl⟩ := hsame
        obtain ⟨F, _, _, _, ⟨instr, hi, _⟩, _, hdat, _⟩ := hok
        obtain ⟨_, eB, eA⟩ := hdat instr hi x' hd
        exact (hP.own y hy_mem x' hd acc hacc' c (by rw [eB]; exact hB) (by rw [eA]; exact hA)
          hov).elim
      · rcases hc.close hB with hT | ⟨y', hy', hk', hw', hd', hst⟩
        · rw [hgt] at hT
          rcases htr.2 y.k v x' c hT _ hf hov with hcl | ⟨h1', h2'⟩
          · cases hcl
          · exact (hsame ⟨h1'.symm, h2'.symm⟩).elim
        · have hd'' : y'.dom y'.k y'.w x' := ⟨rfl, rfl, hd'.2.2⟩
          have hg := hP.ev y' hy' x' hd'' _ hst
          rw [hk', hw'] at hg
          have h3 : acc.write = true :=
            (hlog.1 y.k _ _ hg hf rfl rfl hsame ⟨ovl_symm hov, Or.inl rfl⟩).2.1
          refine ⟨h3, ?_, hsame⟩
          -- the step `y'` is a different step of the run
          have hne : y' ≠ y := by
            rintro rfl
            obtain ⟨F, _, _, _, ⟨instr, hi, _⟩, _, hdat, _⟩ := hok
            obtain ⟨_, eB, eA⟩ := hdat instr hi x' hd''
            exact (hP.own y' hy_mem x' hd'' _ hst c (by rw [eB, hw']; exact hB)
              (by rw [eA, hw']; exact hA)
              (Or.inl ⟨c.1.dst, ⟨0, by decide, by simp⟩, ⟨0, by decide, by simp⟩⟩)).elim
          have hsym : ∀ {y1 y2 : PStep gx gy gz n} {x1 x2 : Fin 32} {a1 a2 : Access},
              (∀ x1 x2 a1 a2, y1.dom y1.k y1.w x1 → y2.dom y2.k y2.w x2 →
                a1 ∈ y1.ev x1 → a2 ∈ y2.ev x2 → y1.k = y2.k → ¬ (y1.w = y2.w ∧ x1 = x2) →
                a1.range.overlap a2.range → (a1.write = true ∨ a2.write = true) →
                cpyOf (y1.ev x1) = false ∧ cpyOf (y2.ev x2) = false ∧ a1.align = a2.align ∧ a1.data = a2.data) →
              y1.dom y1.k y1.w x1 → y2.dom y2.k y2.w x2 → a1 ∈ y1.ev x1 → a2 ∈ y2.ev x2 →
              y1.k = y2.k → ¬ (y1.w = y2.w ∧ x1 = x2) → a1.range.overlap a2.range →
              a1.write = true → a1.align = a2.align :=
            fun hrel h1 h2 h3 h4 h5 h6 h7 h8 => (hrel _ _ _ _ h1 h2 h3 h4 h5 h6 h7 (Or.inl h8)).2.2.1
          have hneT : ¬ (y'.w = y.w ∧ x' = x) := by rw [hw']; exact hsame
          rcases List.mem_append.1 hy' with hin | hin
          · have hrel := (List.pairwise_append.1 hP.kind).2.2 y' hin y (List.mem_cons_self ..)
            have := hsym hrel hd'' hd hst hacc' hk' hneT (ovl_symm hov) rfl
            exact this.symm
          · rcases List.mem_cons.1 hin with heq | hin
            · exact (hne heq).elim
            · have hrel := (List.pairwise_cons.1 (List.pairwise_append.1 hP.kind).2.1).1 y' hin
              have := hsym hrel hd hd'' hacc' hst hk'.symm
                (fun h => hneT ⟨h.1.symm, h.2.symm⟩) hov h3
              exact this

/-- the step of a lane that is in a step of the catch-up run, with the conditions on the run and
on the races -/
theorem present2 {log : BlockId gx gy gz → List (Event n)} {wc : GridConfig gx gy gz n}
    (hlog : LogOK log) (htr : TraceOK wc log) {cs : List (PStep gx gy gz n)}
    {lc t : GLC gx gy gz n} {H : Hist gx gy gz n}
    (hnb : ∀ j, (lc.view j).atBarrier = false) (hc : Catch arith kernel log cs lc t)
    (hgt : t.grid = wc.grid) (hval : ValOK cs) (hP : PendOK log cs H) (hH : HistOK log H)
    (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32)
    (hrun : (lc.pos k w l).status = Status.running) (hpres : ∃ b, b ∈ cs ∧ b.dom k w l) :
    ∃ b cs', stepLane arith kernel w l (lc.view k) = some b ∧ b.atBarrier = false ∧
      Catch arith kernel log cs' (lc.setBlock k b.release) t ∧ (∀ z, z ∈ cs' → z ∈ cs) ∧
      PendOK log cs' (H.next k w (laneEv arith kernel (lc.view k) w l) b) ∧
      HistOK log (H.next k w (laneEv arith kernel (lc.view k) w l) b) ∧
      LaneRF lc H k w (laneEv arith kernel (lc.view k) w l) b := by
  obtain ⟨pre, y, post, rfl, hy, hpre⟩ := first_present cs k w l hpres
  have hsub : ∀ z, z ∈ pre ++ post → z ∈ pre ++ y :: post := by
    intro z hz
    rcases List.mem_append.1 hz with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have hvy : ∀ b, b ∈ pre → DomDisj b y → DomDisj b y ∧ ValC b y := fun b hb hd =>
    ⟨hd, hval b (List.mem_append_left _ hb) y
      (List.mem_append_right _ (List.mem_cons_self ..)) hd⟩
  obtain ⟨m, hc1, hc2⟩ := Catch.split pre hc
  obtain ⟨hk, hw, hl⟩ := hy
  subst hk; subst hw
  have hml := (hc1.absent hpre).1
  -- the result, from the step `y` at the front of the run
  have fin : ∀ (h1 : GLC gx gy gz n) (b : LaneConfig n),
      (∀ b', b' ∈ pre → DomDisj b' y) → StepOK arith kernel log y lc h1 →
      Catch arith kernel log (pre ++ post) h1 t →
      stepLane arith kernel y.w l (lc.view y.k) = some b → b.atBarrier = false →
      lc.setBlock y.k b.release = h1 → lc.setBlock y.k b = h1 →
      laneEv arith kernel (lc.view y.k) y.w l = evF y →
      ∃ b cs', stepLane arith kernel y.w l (lc.view y.k) = some b ∧ b.atBarrier = false ∧
        Catch arith kernel log cs' (lc.setBlock y.k b.release) t ∧
        (∀ z, z ∈ cs' → z ∈ pre ++ y :: post) ∧
        PendOK log cs' (H.next y.k y.w (laneEv arith kernel (lc.view y.k) y.w l) b) ∧
        HistOK log (H.next y.k y.w (laneEv arith kernel (lc.view y.k) y.w l) b) ∧
        LaneRF lc H y.k y.w (laneEv arith kernel (lc.view y.k) y.w l) b := by
    intro h1 b hdisj hok' hrest' hb hbf he he' hev
    have hasync : b.block.async = h1.grid.async y.k := by
      rw [← he', glc_setBlock_async]
    obtain ⟨p1, p2, p3⟩ := front_rf (b := b) hlog htr hc hgt hdisj hok' hP hH

    rw [hev]
    refine ⟨b, pre ++ post, hb, hbf, by rw [he]; exact hrest', hsub, p1, p2, ?_⟩
    constructor
    · intro x acc hacc; exact (p3 x acc hacc).1
    · intro x acc hacc; exact (p3 x acc hacc).2.1
    · intro x acc hacc; exact (p3 x acc hacc).2.2.1
    · intro x acc hacc v x' c hB hA
      refine (p3 x acc hacc).2.2.2 v x' c hB ?_
      rw [← hasync]
      exact hA
  cases hc2 with
  | cons hokm hrestm =>
    obtain ⟨_, _, _, _, ⟨instr, hi, hcoll⟩, hcall, _⟩ := hokm
    cases hcy : y.coll
    · -- the step of one lane
      have hly : l = y.l := by
        rcases hl with h | h
        · exact h
        · rw [hcy] at h; cases h
      subst hly
      have hnc : instr.core.collective = false := by rw [← hcoll]; exact hcy
      have hdisj : ∀ b, b ∈ pre → DomDisj b y := by
        rintro b hb k' w' l' ⟨hbd, hyd⟩
        obtain ⟨rfl, rfl, hl'⟩ := hyd
        rcases hl' with rfl | h
        · exact hpre b hb hbd
        · rw [hcy] at h; cases h
      have hins : kernel[(lc.pos y.k y.w y.l).pc]? = some instr := by rw [← hml]; exact hi
      have hmv := Catch.move hlog pre y post lc t hc (fun b hb => hvy b hb (hdisj b hb))
      cases hmv with
      | cons hok' hrest' =>
        have hok'' := hok'
        obtain ⟨_, hf, _, hrn, _, _, hdat, _⟩ := hok'
        obtain ⟨b, hb, hbf, he, he'⟩ := raw_to_step2 hf.1 (hrn y.l (dom_self y)).2
        refine fin _ b hdisj hok'' hrest' hb hbf he he' ?_
        funext x
        rw [laneEv_single (c := lc.view y.k) hrun hins hnc x]
        unfold evF
        by_cases hx : x = y.l
        · subst hx
          rw [(hdat instr hins y.l (dom_self y)).1]
          simp [evAt]
          rfl
        · simp [hx, hcy]
    · -- the step of a collective instruction
      have hcl : instr.core.collective = true := by rw [← hcoll]; exact hcy
      have hposl : lc.pos y.k y.w l = m.pos y.k y.w y.l := by rw [← hml]; exact hcall hcy l
      have hins : kernel[(lc.pos y.k y.w l).pc]? = some instr := by rw [hposl]; exact hi
      cases htog : (lc.view y.k).together y.w (lc.pos y.k y.w l).pc
      · have hst : stepLane arith kernel y.w l (lc.view y.k) = some (lc.view y.k) :=
          stepLane_coll (lc.view y.k) y.w l instr hrun hins hcl htog
        have hev : ∀ x, laneEv arith kernel (lc.view y.k) y.w l x = [] := by
          intro x
          rw [laneEv_coll (c := lc.view y.k) hrun hins hcl x]
          have : (lc.view y.k).together y.w ((lc.view y.k).pos y.w l).pc = false := htog
          simp [this]
        exact ⟨lc.view y.k, pre ++ y :: post, hst, hnb y.k, by rw [noop_step lc hnb]; exact hc,
          fun _ h => h, hP.anti (next_nil_all hev) (next_nil_cur' hev),
          hH.anti (next_nil_all hev) (next_nil_cur' hev), laneRF_nil hev⟩
      · have hall : ∀ x, lc.pos y.k y.w x = lc.pos y.k y.w l := by
          intro x
          obtain ⟨h1, h2⟩ := together_all _ _ _ htog x
          exact pos_ext h2 (h1.trans hrun.symm)
        have hnw := hc1.no_warp hpre hall hins hcl
        have hdisj : ∀ b, b ∈ pre → DomDisj b y := by
          rintro b hb k' w' l' ⟨hbd, hyd⟩
          exact hnw b hb ⟨hbd.1.symm.trans hyd.1, hbd.2.1.symm.trans hyd.2.1⟩
        have hmv := Catch.move hlog pre y post lc t hc (fun b hb => hvy b hb (hdisj b hb))
        cases hmv with
        | cons hok' hrest' =>
          have hok'' := hok'
          obtain ⟨_, hf, _, hrn, _, _, hdat, _⟩ := hok'
          obtain ⟨b, hb, hbf, he, he'⟩ := raw_to_step2 hf.1 (hrn y.l (dom_self y)).2
          have heq : stepLane arith kernel y.w y.l (lc.view y.k) =
              stepLane arith kernel y.w l (lc.view y.k) :=
            stepLane_coll_eq arith kernel y.w l y.l (lc.view y.k) instr (hall y.l) hins hcl
          refine fin _ b hdisj hok'' hrest' (by rw [← heq]; exact hb) hbf he he' ?_
          funext x
          rw [laneEv_coll (c := lc.view y.k) hrun hins hcl x]
          have hins' : kernel[(lc.pos y.k y.w y.l).pc]? = some instr := by rw [hall y.l]; exact hins
          unfold evF
          rw [(hdat instr hins' x ⟨rfl, rfl, Or.inr hcy⟩).1]
          have : (lc.view y.k).together y.w ((lc.view y.k).pos y.w l).pc = true := htog
          simp [evAt, hcy, this]
          rfl

/-- the conditions on the catch-up run stay true when the trace gets one more step of a warp, and
the run gets the steps of the lanes of the warp -/
theorem pend_ext {start : Grid gx gy gz n} (hrf : gridRaceFree arith kernel start)
    {sched : List (BlockId gx gy gz × Fin n)} {wc : GridConfig gx gy gz n}
    {log log' : BlockId gx gy gz → List (Event n)}
    (htr : traceGrid arith kernel sched (GridConfig.start start) (fun _ => []) = some (wc, log))
    {k : BlockId gx gy gz} {w : Fin n} {b0 : Config n}
    (hb0 : stepWarp arith kernel w (wc.view k) = some b0) {t : GLC gx gy gz n}
    (hgt : t.grid = wc.grid) {instr : Instr} (hrw : (wc.pos k w).status = Status.running)
    (hins : kernel[(wc.pos k w).pc]? = some instr)
    (hb0e : b0.block.async w = (step arith instr (gget wc.grid k w)).async)
    (hmono : ∀ j e, e ∈ log j → e ∈ log' j)
    (hnew : ∀ e, e ∈ warpEvents arith kernel w (wc.view k) → e ∈ log' k)
    {cs steps : List (PStep gx gy gz n)} {H : Hist gx gy gz n} (hP : PendOK log cs H)
    (hH : HistOK log H)
    (hsteps : ∀ y, y ∈ steps → ∃ x, y = wstep arith t k w instr instr.core.collective x)
    (hpw : steps.Pairwise (fun y1 y2 => ∀ x, ¬ (y1.dom k w x ∧ y2.dom k w x))) :
    PendOK log' (cs ++ steps) H ∧ HistOK log' H := by
  have hr1 := (hrf sched wc log htr k w b0 hb0).1
  have hT := traceOK_of_raceFree hrf sched wc log htr
  have newev : ∀ c x0 x acc, acc ∈ (wstep arith t k w instr c x0).ev x →
      ({ warp := w, lane := x, access := acc, closed := false } : Event n) ∈
        warpEvents arith kernel w (wc.view k) := by
    intro c x0 x acc hacc
    have hacc' : acc ∈ evAt arith instr t.grid k w x := hacc
    unfold evAt at hacc'
    rw [hgt] at hacc'
    by_cases hgo : goL instr (wc.grid.warp k w x) = true
    · simp only [hgo, ↓reduceIte] at hacc'
      exact (mem_warpEvents _ _ _ _ _).2 ⟨hrw, instr, hins, x, (lanes_all _ _ _).trans hgo, acc, hacc',rfl⟩
    · simp only [hgo] at hacc'
      cases hacc'
  have noconf : ∀ e f, e ∈ log k → f ∈ warpEvents arith kernel w (wc.view k) →
      e.access.kind = AccessKind.copyLoad → ¬ e.conflict f := by
    intro e f he hf hcp hcf
    have hord : e.ordered f :=
      Classical.byContradiction fun hno => hr1 (Or.inl ⟨e, f, he, hf, hcf, hno⟩)
    rcases hord with ⟨_, _, h⟩ | h
    · exact h hcp
    · rw [(hT.1 k e he hcp).1] at h; cases h
  have hins' : kernel[((wc.view k).pos w).pc]? = some instr := hins
  have cpf : (issuesCopy instr.core) = false → ∀ c x0 x,
      cpyOf ((wstep arith t k w instr c x0).ev x) = false := by
    intro hnc c x0 x
    show cpyOf (evAt arith instr t.grid k w x) = false
    unfold evAt
    split
    · rw [cpyOf_accesses]; exact hnc
    · rfl
  have accOf : ∀ c x0 x acc, acc ∈ (wstep arith t k w instr c x0).ev x →
      acc ∈ instr.core.accesses arith ((t.grid.view k).view w) x := by
    intro c x0 x acc hacc
    have hacc' : acc ∈ evAt arith instr t.grid k w x := hacc
    unfold evAt at hacc'
    split at hacc'
    · exact hacc'
    · cases hacc'
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hH.mono hmono⟩
  · intro y hy x hx acc hacc
    rcases List.mem_append.1 hy with hy | hy
    · exact hmono _ _ (hP.ev y hy x hx acc hacc)
    · obtain ⟨x0, rfl⟩ := hsteps y hy
      exact hnew _ (newev _ x0 x acc hacc)
  · intro y hy x hx acc hacc a0 ha0 hcp hov hw
    rcases List.mem_append.1 hy with hy | hy
    · exact hP.exec y hy x hx acc hacc a0 ha0 hcp hov hw
    · obtain ⟨x0, rfl⟩ := hsteps y hy
      obtain ⟨cl, he0⟩ := hH.1 k w x a0 ha0
      exact noconf _ _ he0 (newev _ x0 x acc hacc) hcp ⟨hov, Or.inr hw⟩
  · refine List.pairwise_append.2 ⟨hP.pair, ?_, ?_⟩
    · refine hpw.imp_of_mem ?_
      intro y1 y2 _ hy2 hno x h1 h2
      obtain ⟨x0, rfl⟩ := hsteps y2 hy2
      exact absurd ⟨h1, h2⟩ (hno x)
    · intro y1 hy1 y2 hy2 x h1 h2 a1 ha1 hcp a2 ha2 hov hw
      obtain ⟨x0, rfl⟩ := hsteps y2 hy2
      obtain ⟨hk1, hw1, hl1⟩ := h1
      have hk1' : k = y1.k := hk1
      have hw1' : w = y1.w := hw1
      have he1 := hP.ev y1 hy1 x ⟨rfl, rfl, hl1⟩ a1 ha1
      rw [← hk1', ← hw1'] at he1
      exact noconf _ _ he1 (newev _ x0 x a2 ha2) hcp ⟨hov, Or.inr hw⟩
  · intro y hy x hx acc hacc c hB hA hov
    rcases List.mem_append.1 hy with hy | hy
    · exact hP.own y hy x hx acc hacc c hB hA hov
    · obtain ⟨x0, rfl⟩ := hsteps y hy
      have hB' : AOpen (t.grid.async k w x) c := hB
      have hA' : AOpen ((step arith instr (gget t.grid k w)).async x) c := hA
      rw [hgt] at hB' hA'
      have hopA : AOpen (b0.block.async w x) c := by
        rw [hb0e]
        exact hA'
      exact hr1 (Or.inr (Or.inr ⟨_, w, x, c.2, c.1, newev _ x0 x acc hacc, hB', hopA, hov⟩))
  · -- kind
    refine List.pairwise_append.2 ⟨hP.kind, ?_, ?_⟩
    · refine hpw.imp_of_mem ?_
      intro y1 y2 hy1 hy2 _ x1 x2 a1 a2 hd1 hd2 ha1 ha2 _ hne hov hw
      obtain ⟨x01, rfl⟩ := hsteps y1 hy1
      obtain ⟨x02, rfl⟩ := hsteps y2 hy2
      have hx : x1 ≠ x2 := fun h => hne ⟨rfl, h⟩
      have e1 := newev _ x01 x1 a1 ha1
      have e2 := newev _ x02 x2 a2 ha2
      have hs : Event.sameValWrite
          (⟨w, x1, a1, false⟩ : Event n) ⟨w, x2, a2, false⟩ :=
        Classical.byContradiction fun hno =>
          hr1 (Or.inr (Or.inl ⟨_, _, e1, e2, hx, ⟨hov, hw⟩, hno⟩))
      have hnc := ((access_store_iff (accOf _ x01 x1 a1 ha1)).1 hs.1).1
      exact ⟨cpf hnc _ x01 x1, cpf hnc _ x02 x2,
        write_align_eq (accOf _ x01 x1 a1 ha1) (accOf _ x02 x2 a2 ha2) (store_write hs.1) (store_write hs.2.1), hs.2.2.2⟩
    · intro y1 hy1 y2 hy2 x1 x2 a1 a2 hd1 hd2 ha1 ha2 hk hne hov hw
      obtain ⟨x02, rfl⟩ := hsteps y2 hy2
      have hk' : y1.k = k := hk
      have he1 := hP.ev y1 hy1 x1 hd1 a1 ha1
      rw [hk'] at he1
      have e2 := newev _ x02 x2 a2 ha2
      have hord : (⟨y1.w, x1, a1, false⟩ : Event n).ordered ⟨w, x2, a2, false⟩ :=
        Classical.byContradiction fun hno => hr1 (Or.inl ⟨_, _, he1, e2, ⟨hov, hw⟩, hno⟩)
      rcases hord with ⟨h1, h2, _⟩ | h
      · exact (hne ⟨h1, h2⟩).elim
      · cases h
  · -- kindH
    intro y hy x acc hd hacc w' x' a0 c0 hcur hne hov hw
    rcases List.mem_append.1 hy with hy | hy
    · exact hP.kindH y hy x acc hd hacc w' x' a0 c0 hcur hne hov hw
    · obtain ⟨x0, rfl⟩ := hsteps y hy
      have he0 := hH.2 k w' x' a0 c0 hcur
      have e2 := newev _ x0 x acc hacc
      have hord : (⟨w', x', a0, false⟩ : Event n).ordered ⟨w, x, acc, false⟩ :=
        Classical.byContradiction fun hno => hr1 (Or.inl ⟨_, _, he0, e2, ⟨hov, hw⟩, hno⟩)
      rcases hord with ⟨h1, h2, _⟩ | h
      · exact (hne ⟨h1, h2⟩).elim
      · cases h

/-- at a barrier that opens, each lane is at the position of its warp -/
theorem ahead_last_pos {t : GLC gx gy gz n} {wc : GridConfig gx gy gz n} (hT : Tgt kernel t wc)
    (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32) (instr : Instr) (ctl : Control) (p : Pos)
    (hins : kernel[(wc.pos k w).pc]? = some instr)
    (hctl : instr.control (wc.grid.warp k w) = some ctl)
    (hp : ctlPos kernel (wc.pos k w).pc ctl = some p) (hpn : p.status ≠ Status.running)
    (hlast : ∀ l', l' ≠ l → t.pos k w l' ≠ wc.pos k w) (s : State)
    (hbar : ((wc.view k).setWarp w p s).atBarrier = true) (w' : Fin n) (x : Fin 32) :
    setPos1 t.pos k w l p k w' x = ((wc.view k).setWarp w p s).pos w' := by
  obtain ⟨st, hst, hpe⟩ := ctlPos_end hp hpn
  by_cases hw : w' = w
  · subst hw
    have e2 : ((wc.view k).setWarp w' p s).pos w' = p := by simp [Config.setWarp]
    rw [e2]
    by_cases hx : x = l
    · simp [setPos1, hx]
    · have e1 : setPos1 t.pos k w' l p k w' x = t.pos k w' x := by simp [setPos1, hx]
      rw [e1]
      rcases tgt_posw hT k w' instr ctl st hins hctl hst x with h1 | h1
      · exact absurd h1 (hlast x hx)
      · rw [h1, hpe]
  · have e1 : setPos1 t.pos k w l p k w' x = t.pos k w' x := by simp [setPos1, hw]
    have e2 : ((wc.view k).setWarp w p s).pos w' = wc.pos k w' := by
      simp [Config.setWarp, hw, GridConfig.view]
    rw [e1, e2]
    rcases hT.2 k w' with h | ⟨hrun, _⟩
    · exact h x
    · exfalso
      have hf : ((wc.view k).setWarp w p s).atBarrier = false :=
        atBarrier_running (w := w') (by rw [e2]; exact hrun)
      rw [hf] at hbar
      cases hbar

/-! ### One step of the lane model -/

private theorem HistOK.release {log : BlockId gx gy gz → List (Event n)}
    {H : Hist gx gy gz n} {k : BlockId gx gy gz} {w : Fin n}
    {ev : Fin 32 → List Access} {b : LaneConfig n} {b0 : Config n}
    (hH : HistOK log H) (hev : ∀ x, ev x = []) (hbb : b.atBarrier = true)
    (hbt : b0.atBarrier = true) (hpos : ∀ v x, b.pos v x = b0.pos v) (es : List (Event n)) :
    HistOK (fun j => if j = k then (if b0.atBarrier then closeLog b0 (log k ++ es)
      else log k ++ es) else log j) (H.next k w ev b) := by
  constructor
  · intro k' w' x a ha
    obtain ⟨cl, he⟩ := hH.1 k' w' x a (next_nil_all hev k' w' x a ha)
    by_cases hj : k' = k
    · subst hj
      simp only [↓reduceIte, hbt]
      exact mem_closeLog (List.mem_append_left _ he)
    · simp only [hj, ↓reduceIte]
      exact ⟨cl, he⟩
  · intro k' w' x a c ha
    obtain ⟨hcur, hkb⟩ := next_nil_cur hev k' w' x a c ha
    have he := hH.2 k' w' x a c hcur
    by_cases hj : k' = k
    · subst hj
      simp only [↓reduceIte, hbt]
      have hnw : ¬ (b.pos w' x).status = Status.waiting := fun h => hkb rfl ⟨hbb, h⟩
      have hnc : ¬ ((b0.pos w').status = Status.waiting ∧ a.kind ≠ AccessKind.copyLoad) :=
        fun h => hnw (by rw [hpos]; exact h.1)
      unfold closeLog
      refine List.mem_map.2 ⟨_, List.mem_append_left _ he, ?_⟩
      simp only [hnc, ↓reduceIte]
    · simp only [hj, ↓reduceIte]
      exact he

private theorem advance_running {start : Grid gx gy gz n} (hrf : gridRaceFree arith kernel start)
    {lc t : GLC gx gy gz n} {H : Hist gx gy gz n} {sched : List (BlockId gx gy gz × Fin n)}
    {wc : GridConfig gx gy gz n} {log : BlockId gx gy gz → List (Event n)}
    {cs : List (PStep gx gy gz n)} {b0 : Config n} {instr : Instr} {ctl : Control} {p : Pos}
    (hnb : ∀ j, (lc.view j).atBarrier = false)
    (htr : traceGrid arith kernel sched (GridConfig.start start) (fun _ => []) = some (wc, log))
    (hc : Catch arith kernel log cs lc t) (hT : Tgt kernel t wc)
    (hP : PendOK log cs H) (hH : HistOK log H) (hval : ValOK cs)
    (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32) (hrun : (lc.pos k w l).status = Status.running)
    (hrw : (wc.pos k w).status = Status.running)
    (hb0 : stepWarp arith kernel w (wc.view k) = some b0)
    (hins : kernel[(wc.pos k w).pc]? = some instr)
    (hctl : instr.control (wc.grid.warp k w) = some ctl)
    (hp : ctlPos kernel (wc.pos k w).pc ctl = some p)
    (hb0e : b0 = (wc.view k).setWarp w p (step arith instr (gget wc.grid k w)))
    (hpr : p.status = Status.running) :
    ∃ b, stepLane arith kernel w l (lc.view k) = some b ∧
      Inv2 arith kernel start (lc.setBlock k b.release)
        (H.next k w (laneEv arith kernel (lc.view k) w l) b) ∧
      LaneRF lc H k w (laneEv arith kernel (lc.view k) w l) b := by
  have htr' := trace_ext htr hb0
  have hbf : b0.atBarrier = false := by
    rw [hb0e]
    exact atBarrier_running (w := w) (by simp [Config.setWarp, hpr])
  generalize hlog'def : (fun j =>
    if j = k then
      (if b0.atBarrier then closeLog b0 (log k ++ warpEvents arith kernel w (wc.view k))
       else log k ++ warpEvents arith kernel w (wc.view k))
    else log j) = log' at htr'
  have hlk : log' k = log k ++ warpEvents arith kernel w (wc.view k) := by
    rw [← hlog'def]; simp [hbf]
  have hlj : ∀ j, j ≠ k → log' j = log j := by
    intro j hj; rw [← hlog'def]; simp [hj]
  have hmono : ∀ j e, e ∈ log j → e ∈ log' j := by
    intro j e he
    by_cases hj : j = k
    · subst hj; rw [hlk]; exact List.mem_append_left _ he
    · rw [hlj j hj]; exact he
  have hnew : ∀ e, e ∈ warpEvents arith kernel w (wc.view k) → e ∈ log' k :=
    fun e he => by rw [hlk]; exact List.mem_append_right _ he
  obtain ⟨steps, t', hC, hT', hpr', _, hsteps, hpw⟩ := ext0 (arith := arith) log' hT k w
    instr ctl p hrw hins hctl hp hpr (race2_of_step (hrf _ _ _ htr k w b0 hb0).1) hnew
  have hT2 : Tgt kernel t' (wc.setBlock k b0.release) := by
    rw [release_not hbf, hb0e, setBlock_setWarp]
    exact hT'
  have hlog' := logOK_of_raceFree hrf _ _ log' htr'
  have htok' := traceOK_of_raceFree hrf _ _ log' htr'
  have hcat := (hc.mono (fun y _ e he => hmono y.k e he)).append hC
  obtain ⟨hP1, hH1⟩ := pend_ext hrf htr hb0 hT.1 hrw hins
    (by rw [hb0e]; simp [Config.setWarp, Block.update]) hmono hnew hP hH hsteps hpw
  obtain ⟨hr1, hr2⟩ := hrf sched wc log htr k w b0 hb0
  have hval' : ValOK (cs ++ steps) :=
    valOK_ext hval hc hT.1 k w instr hrw hins
      (fun y hy => (hsteps y hy).elim fun x h => ⟨_, x, h⟩)
      (fun e f he hf hcf => Classical.byContradiction fun hno =>
        hr1 (Or.inl ⟨e, f, he, hf, hcf, hno⟩))
      (fun f g hf hg hne hcf => Classical.byContradiction fun hno =>
        hr1 (Or.inr (Or.inl ⟨f, g, hf, hg, hne, hcf, hno⟩)))
      (fun j e f hj he hf hg hcf => hr2 ⟨j, e, f, hj, he, hf, hg, hcf⟩)
  obtain ⟨b, cs', hb, hbf', hc', hsub, hP', hH', hRF⟩ :=
    present2 hlog' htok' hnb hcat hT2.1 hval' hP1 hH1 k w l hrun (by
      obtain ⟨y, hy, hd⟩ := hpr' l
      exact ⟨y, List.mem_append_right _ hy, hd⟩)
  exact ⟨b, hb, ⟨nb_setBlock k lc b hnb, sched ++ [(k, w)], _, log', cs', t', htr', hc',
    hT2, hP', hH', hval'.sub hsub⟩, hRF⟩

/-- each step of the lane model is possible, keeps the invariant, and has no race with the steps
of the history -/
theorem step_inv2 {start : Grid gx gy gz n} (hterm : gridTerminates arith kernel start)
    (hrf : gridRaceFree arith kernel start) {lc : GLC gx gy gz n} {H : Hist gx gy gz n}
    (hinv : Inv2 arith kernel start lc H) (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32) :
    ∃ b, stepLane arith kernel w l (lc.view k) = some b ∧
      Inv2 arith kernel start (lc.setBlock k b.release)
        (H.next k w (laneEv arith kernel (lc.view k) w l) b) ∧
      LaneRF lc H k w (laneEv arith kernel (lc.view k) w l) b := by
  obtain ⟨hnb, sched, wc, log, cs, t, htr, hc, hT, hP, hH, hval⟩ := hinv
  have hlog := logOK_of_raceFree hrf sched wc log htr
  have htok := traceOK_of_raceFree hrf sched wc log htr
  by_cases hrun : (lc.pos k w l).status = Status.running
  · by_cases hpres : ∃ b, b ∈ cs ∧ b.dom k w l
    · obtain ⟨b, cs', hb, hbf, hc', hsub, hP', hH', hRF⟩ :=
        present2 hlog htok hnb hc hT.1 hval hP hH k w l hrun hpres
      exact ⟨b, hb, ⟨nb_setBlock k lc b hnb, sched, wc, log, cs', t, htr, hc', hT, hP', hH',
        hval.sub hsub⟩, hRF⟩
    · have habs : ∀ b, b ∈ cs → ¬ b.dom k w l := fun b hb hd => hpres ⟨b, hb, hd⟩
      obtain ⟨ep, ew, _⟩ := hc.absent habs
      have htw : t.pos k w l = wc.pos k w := TgtW.running_lane (hT.2 k w) (by rw [ep]; exact hrun)
      have hrw : (wc.pos k w).status = Status.running := by rw [← htw, ep]; exact hrun
      obtain ⟨b0, hb0⟩ := no_none hterm (run_of_trace htr) k w
      obtain ⟨instr, ctl, p, hins, hctl, hp, hb0e⟩ := stepWarp_cases (c := wc.view k) hrw hb0
      have hb0e' : b0 = (wc.view k).setWarp w p (step arith instr (gget wc.grid k w)) := hb0e
      by_cases hpr : p.status = Status.running
      · -- the warp does its step, then the step of the lane is in the catch-up run
        exact advance_running hrf hnb htr hc hT hP hH hval k w l hrun hrw hb0 hins hctl hp hb0e' hpr
      · -- the lane arrives at `ret` or `bar.sync`
        have htr' := trace_ext htr hb0
        obtain ⟨hct, hrawlc⟩ := ahead_raw (arith := arith) k w l instr ctl p hrw hins hctl hp hpr
          lc (ep.symm.trans htw) (ew.symm.trans (by rw [hT.1]))
        have hrawlc' := hrawlc
        unfold rawStep at hrawlc
        obtain ⟨b, hb, hbe⟩ := Option.map_eq_some_iff.1 hrawlc
        have hinsl : kernel[((lc.view k).pos w l).pc]? = some instr := by
          show kernel[(lc.pos k w l).pc]? = some instr
          rw [← ep, htw]; exact hins
        have hev : ∀ x, laneEv arith kernel (lc.view k) w l x = [] := by
          intro x
          rw [laneEv_single (c := lc.view k) hrun hinsl (ctl_not_coll hct) x, ctl_accesses hct]
          simp
        have hba : b.atBarrier = (({ grid := lc.grid, pos := setPos1 lc.pos k w l p } :
            GLC gx gy gz n).view k).atBarrier := by
          apply latBarrier_congr
          rw [← hbe]
          exact (glc_setBlock_pos lc k b).symm
        have hstep : lc.setBlock k b.release =
            relK k { grid := lc.grid, pos := setPos1 lc.pos k w l p } := by
          rw [setBlock_release_eq, hbe]
        have hc1 : Catch arith kernel log cs { grid := lc.grid, pos := setPos1 lc.pos k w l p }
            { grid := t.grid, pos := setPos1 t.pos k w l p } := by
          rw [setPos1_repos, setPos1_repos]
          refine hc.repos _ _ (fun y hy k' w' l' hd hz => ?_)
          rw [hz.1, hz.2.1, hz.2.2] at hd
          exact habs y hy hd
        obtain ⟨hbar, hbarno⟩ := bar_eq hc k w l habs p
        have hPn := hP.anti (next_nil_all (H := H) (k := k) (w := w) (b := b) hev)
          (next_nil_cur' hev)
        refine ⟨b, hb, ?_, laneRF_nil hev⟩
        rw [hstep]
        refine ⟨by rw [← hstep]; exact nb_setBlock k lc b hnb, ?_⟩
        by_cases hex : ∃ l', l' ≠ l ∧ t.pos k w l' = wc.pos k w
        · have hT1 := ahead_more hT k w l instr ctl p hrw hins hctl hp hpr hex
          obtain ⟨l', hne, hl'⟩ := hex
          have ht1f : (({ grid := t.grid, pos := setPos1 t.pos k w l p } : GLC gx gy gz n).view
              k).atBarrier = false := by
            apply latBarrier_running (w := w) (l := l')
            show (setPos1 t.pos k w l p k w l').status = _
            simp [setPos1, hne, hl', hrw]
          rw [relK_not (hbar.trans ht1f)]
          exact ⟨sched, wc, log, cs, _, htr, hc1, hT1, hPn,
            hH.anti (next_nil_all hev) (next_nil_cur' hev), hval⟩
        · obtain ⟨hbar2, hT'⟩ := ahead_last (arith := arith) hT k w l instr ctl p hins hctl hp hpr
            hct (fun l' hne hl' => hex ⟨l', hne, hl'⟩)
          rw [← hb0e'] at hbar2 hT'
          cases hab : (({ grid := t.grid, pos := setPos1 t.pos k w l p } : GLC gx gy gz n).view
              k).atBarrier
          · -- the barrier does not open
            have hbf : b0.atBarrier = false := by rw [← hbar2]; exact hab
            rw [relK_not (hbar.trans hab)]
            rw [relK_not hab] at hT'
            have hmono : ∀ j e, e ∈ log j → e ∈ (fun j =>
                if j = k then
                  (if b0.atBarrier then closeLog b0 (log k ++ warpEvents arith kernel w (wc.view k))
                   else log k ++ warpEvents arith kernel w (wc.view k))
                else log j) j := by
              intro j e he
              by_cases hj : j = k
              · subst hj
                simp only [↓reduceIte, hbf, Bool.false_eq_true]
                exact List.mem_append_left _ he
              · simp only [hj, ↓reduceIte]
                exact he
            exact ⟨sched ++ [(k, w)], _, _, cs, _, htr', hc1.mono (fun y _ e he => hmono y.k e he),
              hT', hPn.mono (fun y _ e he => hmono y.k e he),
              (hH.anti (next_nil_all hev) (next_nil_cur' hev)).mono hmono, hval⟩
          · -- the barrier opens in the two models
            have hbt : b0.atBarrier = true := by rw [← hbar2]; exact hab
            have hbb : b.atBarrier = true := by rw [hba]; exact hbar.trans hab
            have hno := hbarno hab
            have hpk := pos_eq_nosteps hc k w l p hno
            have e1 : relK k { grid := lc.grid, pos := setPos1 lc.pos k w l p } =
                repos (fun k' _ _ => k' = k)
                  (fun _ w' l' => (({ grid := t.grid, pos := setPos1 t.pos k w l p } :
                    GLC gx gy gz n).view k).release.pos w' l')
                  { grid := lc.grid, pos := setPos1 lc.pos k w l p } := by
              rw [relK_repos, lrelease_pos_congr hpk]
            rw [e1]
            rw [relK_repos] at hT'
            have hlogne : ∀ y, y ∈ cs → ∀ e, e ∈ log y.k → e ∈ (fun j =>
                if j = k then
                  (if b0.atBarrier then closeLog b0 (log k ++ warpEvents arith kernel w (wc.view k))
                   else log k ++ warpEvents arith kernel w (wc.view k))
                else log j) y.k := by
              intro y hy e he
              have hj : y.k ≠ k := hno y hy
              simp only [hj, ↓reduceIte]
              exact he
            refine ⟨sched ++ [(k, w)], _, _, cs, _, htr', ?_, hT', hPn.mono hlogne, ?_, hval⟩
            · exact (hc1.repos _ _
                (fun y hy k' w' l' hd hz => hno y hy (hd.1.symm.trans hz))).mono hlogne
            · refine hH.release hev hbb hbt ?_ _
              intro w' x
              have hpos1 : b.pos = setPos1 lc.pos k w l p k := by
                have h1 := glc_setBlock_pos lc k b
                rw [hbe] at h1
                exact h1.symm
              have hpos3 := ahead_last_pos hT k w l instr ctl p hins hctl hp hpr
                (fun l' hne hl' => hex ⟨l', hne, hl'⟩) (step arith instr (gget wc.grid k w))
                (by rw [← hb0e']; exact hbt) w' x
              rw [← hb0e'] at hpos3
              rw [hpos1]
              exact (congrFun (congrFun hpk w') x).trans hpos3
  · -- the lane does not run: the step changes nothing
    have hst : stepLane arith kernel w l (lc.view k) = some (lc.view k) :=
      stepLane_idle (c := lc.view k) hrun
    have hev : ∀ x, laneEv arith kernel (lc.view k) w l x = [] :=
      fun x => laneEv_idle (c := lc.view k) hrun x
    refine ⟨lc.view k, hst, ?_, laneRF_nil hev⟩
    rw [noop_step lc hnb]
    exact ⟨hnb, sched, wc, log, cs, t, htr, hc, hT,
      hP.anti (next_nil_all hev) (next_nil_cur' hev),
      hH.anti (next_nil_all hev) (next_nil_cur' hev), hval⟩

end Model
