import Agent.Model.Helper.Lanes.EqualWrites

/-!
Proof of `LanesAgree`: if a kernel terminates and has no race in the warp model, then the lane
model terminates and has the same final global memories.

Invariant (`Inv`) of each lane configuration `lc` that the lane model reaches: there is a trace of
the warp model to a configuration `wc` with log `log`, and a catch-up run (`Catch`) from `lc` to a
lane configuration `t` that is the image of `wc` (`Tgt`).
-/

namespace Model

variable {gx gy gz n : Nat} {arith : Arith} {kernel : List Instr}

/-! ### From the warp model to the lane model -/

/-- the lanes that have not arrived do the `ret` or `bar.sync` step one after the other -/
theorem finish_warp {wc : GridConfig gx gy gz n} (k : BlockId gx gy gz) (w : Fin n)
    (instr : Instr) (ctl : Control) (p : Pos)
    (hrw : (wc.pos k w).status = Status.running)
    (hins : kernel[(wc.pos k w).pc]? = some instr)
    (hctl : instr.control (wc.grid.warp k w) = some ctl)
    (hp : ctlPos kernel (wc.pos k w).pc ctl = some p) (hpn : p.status ≠ Status.running) :
    ∀ (rem : List (Fin 32)) (t : GLC gx gy gz n), Tgt kernel t wc →
      (∀ x, t.pos k w x = wc.pos k w → x ∈ rem) →
      ∃ ls t', runGridLanes arith kernel ls t = some t' ∧
        Tgt kernel t' (wc.setBlock k
          ((wc.view k).setWarp w p (step arith instr (gget wc.grid k w))).release) := by
  intro rem
  induction rem with
  | nil =>
    intro t hT hrem
    obtain ⟨l, hl⟩ := TgtW.some_lane (hT.2 k w)
    exact absurd (hrem l hl) (by simp)
  | cons x rem ih =>
    intro t hT hrem
    by_cases hx : t.pos k w x = wc.pos k w
    · obtain ⟨hct, hraw⟩ := ahead_raw (arith := arith) k w x instr ctl p hrw hins hctl hp hpn t hx
        (by rw [hT.1])
      by_cases hex : ∃ l', l' ≠ x ∧ t.pos k w l' = wc.pos k w
      · have hT1 := ahead_more hT k w x instr ctl p hrw hins hctl hp hpn hex
        obtain ⟨l', hne, hl'⟩ := hex
        have hnb : (({ grid := t.grid, pos := setPos1 t.pos k w x p } : GLC gx gy gz n).view
            k).atBarrier = false := by
          apply latBarrier_running (w := w) (l := l')
          show (setPos1 t.pos k w x p k w l').status = _
          simp [setPos1, hne, hl', hrw]
        obtain ⟨ls, t', hr, hT'⟩ := ih _ hT1 (by
          intro y hy
          have hy' : setPos1 t.pos k w x p k w y = wc.pos k w := hy
          by_cases hyx : y = x
          · subst hyx
            simp only [setPos1, and_self, ↓reduceIte] at hy'
            rw [hy'] at hpn
            exact absurd hrw hpn
          · simp only [setPos1, hyx, and_false, ↓reduceIte] at hy'
            rcases List.mem_cons.1 (hrem y hy') with e | e
            · exact absurd e hyx
            · exact e)
        refine ⟨(k, w, x) :: ls, t', ?_, hT'⟩
        rw [run_cons_raw hraw, relK_not hnb]
        exact hr
      · obtain ⟨_, hT'⟩ := ahead_last (arith := arith) hT k w x instr ctl p hins hctl hp hpn hct
          (fun l' hne hl' => hex ⟨l', hne, hl'⟩)
        exact ⟨[(k, w, x)], _, by rw [run_cons_raw hraw]; rfl, hT'⟩
    · refine ih t hT (fun y hy => ?_)
      rcases List.mem_cons.1 (hrem y hy) with e | e
      · exact absurd (e ▸ hy) hx
      · exact e

/-- one step of the warp model is a run of the lane model -/
theorem simw {t : GLC gx gy gz n} {wc : GridConfig gx gy gz n} (hT : Tgt kernel t wc)
    (hwf : ∀ j, (wc.view j).atBarrier = false) (k : BlockId gx gy gz) (w : Fin n) {b : Config n}
    (hb : stepWarp arith kernel w (wc.view k) = some b) (hr2 : Race2 arith kernel w (wc.view k)) :
    ∃ ls t', runGridLanes arith kernel ls t = some t' ∧ Tgt kernel t' (wc.setBlock k b.release) := by
  by_cases hrw : (wc.pos k w).status = Status.running
  · obtain ⟨instr, ctl, p, hins, hctl, hp, rfl⟩ := stepWarp_cases (c := wc.view k) hrw hb
    by_cases hpr : p.status = Status.running
    · obtain ⟨steps, t', hC, hT', _, _⟩ := ext0 (arith := arith)
        (fun _ => warpEvents arith kernel w (wc.view k)) hT k w instr ctl p hrw hins hctl hp hpr hr2
        (fun e he => he)
      have hbf : ((wc.view k).setWarp w p (step arith instr ((wc.view k).block.view w))).atBarrier
          = false := atBarrier_running (w := w) (by simp [Config.setWarp, hpr])
      rw [release_not hbf, setBlock_setWarp]
      exact ⟨_, t', hC.run, hT'⟩
    · exact finish_warp k w instr ctl p hrw hins hctl hp hpr (List.finRange 32) t hT
        (fun x _ => List.mem_finRange x)
  · rw [stepWarp_not_running _ _ _ (wc.view k) hrw] at hb
    cases hb
    rw [release_not (hwf k), gc_setBlock_view]
    exact ⟨[], t, rfl, hT⟩

/-- a run of the warp model is a run of the lane model -/
theorem sim_run {start : Grid gx gy gz n} (hrf : gridRaceFree arith kernel start) : ∀ (ws : List (BlockId gx gy gz × Fin n)) (t : GLC gx gy gz n)
    (wc c' : GridConfig gx gy gz n), Tgt kernel t wc → (∀ j, (wc.view j).atBarrier = false) →
    ∀ {sched log}, traceGrid arith kernel sched (GridConfig.start start) (fun _ => []) = some (wc, log) →
    runGrid arith kernel ws wc = some c' →
    ∃ ls t', runGridLanes arith kernel ls t = some t' ∧ Tgt kernel t' c' := by
  intro ws
  induction ws with
  | nil =>
    intro t wc c' hT _ _ _ _ hr
    simp only [runGrid, Option.some.injEq] at hr
    subst hr
    exact ⟨[], t, rfl, hT⟩
  | cons x ws ih =>
    obtain ⟨k, w⟩ := x
    intro t wc c' hT hwf sched log htr hr
    simp only [runGrid] at hr
    cases hb : stepWarp arith kernel w (wc.view k) with
    | none => rw [hb] at hr; cases hr
    | some b =>
      rw [hb] at hr
      simp only [Option.bind_some] at hr
      obtain ⟨ls1, t1, h1, hT1⟩ := simw hT hwf k w hb
        (race2_of_step (hrf _ _ _ htr k w b hb).1)
      obtain ⟨ls2, t2, h2, hT2⟩ := ih t1 _ c' hT1 (wf_setBlock k wc b hwf) (trace_ext htr hb) hr
      exact ⟨ls1 ++ ls2, t2, by rw [runGridLanes_append, h1]; exact h2, hT2⟩

theorem tgt_done {t : GLC gx gy gz n} {wc : GridConfig gx gy gz n} (hT : Tgt kernel t wc)
    (hd : wc.done) : t.done := by
  intro k w l
  rw [TgtW.not_running (hT.2 k w) (by rw [hd k w]; simp) l]
  exact hd k w

theorem tgt_done' {t : GLC gx gy gz n} {wc : GridConfig gx gy gz n} (hT : Tgt kernel t wc)
    (hd : t.done) : wc.done := by
  intro k w
  obtain ⟨l, hl⟩ := TgtW.some_lane (hT.2 k w)
  rw [← hl]
  exact hd k w l

theorem tgt_start (g : Grid gx gy gz n) :
    Tgt kernel (GridLaneConfig.start g) (GridConfig.start g) :=
  ⟨rfl, fun _ _ => Or.inl (fun _ => rfl)⟩

/-! ### One step of the lane model keeps the invariant -/

theorem setPos1_repos (h : GLC gx gy gz n) (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32)
    (p : Pos) :
    ({ grid := h.grid, pos := setPos1 h.pos k w l p } : GLC gx gy gz n) =
      repos (fun k' w' l' => k' = k ∧ w' = w ∧ l' = l) (fun _ _ _ => p) h := by
  apply glc_ext
  · rfl
  · funext k' w' l'
    by_cases hz : k' = k ∧ w' = w ∧ l' = l
    · rw [repos_in hz]; simp [setPos1, hz]
    · rw [repos_out hz]; simp [setPos1, hz]

theorem relK_repos (k : BlockId gx gy gz) (c : GLC gx gy gz n) :
    relK k c = repos (fun k' _ _ => k' = k) (fun _ w' l' => (c.view k).release.pos w' l') c := by
  apply glc_ext
  · exact relK_grid k c
  · funext k' w' l'
    rw [relK_pos]
    by_cases hk : k' = k
    · rw [repos_in hk]; simp [hk]
    · rw [repos_out hk]; simp [hk]

theorem stepLane_idle {c : LaneConfig n} {w : Fin n} {l : Fin 32}
    (h : (c.pos w l).status ≠ Status.running) : stepLane arith kernel w l c = some c := by
  unfold stepLane
  cases hs : (c.pos w l).status
  · exact absurd hs h
  · rfl
  · rfl

theorem stepLane_coll (c : LaneConfig n) (w : Fin n) (l : Fin 32) (instr : Instr)
    (hrun : (c.pos w l).status = Status.running)
    (hins : kernel[(c.pos w l).pc]? = some instr) (hcl : instr.core.collective = true)
    (htog : c.together w (c.pos w l).pc = false) : stepLane arith kernel w l c = some c := by
  unfold stepLane
  simp only [hrun, hins]
  simp only [hcl, htog, ↓reduceIte, Bool.false_eq_true]

theorem noop_step (lc : GLC gx gy gz n) (hnb : ∀ j, (lc.view j).atBarrier = false)
    (k : BlockId gx gy gz) : lc.setBlock k (lc.view k).release = lc := by
  rw [lrelease_not (hnb k), glc_setBlock_view]

/-- the positions of block `k` at the two ends of a catch-up run with no step of block `k` -/
theorem pos_eq_nosteps {log : BlockId gx gy gz → List (Event n)} {cs : List (PStep gx gy gz n)}
    {lc t : GLC gx gy gz n} (hc : Catch arith kernel log cs lc t) (k : BlockId gx gy gz)
    (w : Fin n) (l : Fin 32) (p : Pos) (hno : ∀ b, b ∈ cs → b.k ≠ k) :
    (({ grid := lc.grid, pos := setPos1 lc.pos k w l p } : GLC gx gy gz n).view k).pos =
      (({ grid := t.grid, pos := setPos1 t.pos k w l p } : GLC gx gy gz n).view k).pos := by
  funext w' l'
  show setPos1 lc.pos k w l p k w' l' = setPos1 t.pos k w l p k w' l'
  unfold setPos1
  split
  · rfl
  · exact ((hc.absent (fun b hb hd => hno b hb hd.1.symm)).1).symm

/-- a lane that is in no step of the catch-up run gets a new position: the barrier of its block is
open at the start of the run if and only if it is open at the end -/
theorem bar_eq {log : BlockId gx gy gz → List (Event n)} {cs : List (PStep gx gy gz n)}
    {lc t : GLC gx gy gz n} (hc : Catch arith kernel log cs lc t) (k : BlockId gx gy gz)
    (w : Fin n) (l : Fin 32) (habs : ∀ b, b ∈ cs → ¬ b.dom k w l) (p : Pos) :
    ((({ grid := lc.grid, pos := setPos1 lc.pos k w l p } : GLC gx gy gz n).view k).atBarrier =
      (({ grid := t.grid, pos := setPos1 t.pos k w l p } : GLC gx gy gz n).view k).atBarrier) ∧
    ((({ grid := t.grid, pos := setPos1 t.pos k w l p } : GLC gx gy gz n).view k).atBarrier = true →
      ∀ b, b ∈ cs → b.k ≠ k) := by
  have hne : ∀ b, b ∈ cs → b.k = k → ¬ (k = k ∧ b.w = w ∧ b.l = l) := by
    intro b hb hk hh
    apply habs b hb
    rw [← hh.2.1, ← hh.2.2]
    exact ⟨hk.symm, rfl, Or.inl rfl⟩
  have key1 : ∀ b, b ∈ cs → b.k = k →
      (setPos1 lc.pos k w l p k b.w b.l).status = Status.running := by
    intro b hb hk
    unfold setPos1
    split
    · next h => exact absurd h (hne b hb hk)
    · exact hc.running_start hb ⟨hk.symm, rfl, Or.inl rfl⟩
  have key2 : ∀ b, b ∈ cs → b.k = k →
      (setPos1 t.pos k w l p k b.w b.l).status = Status.running := by
    intro b hb hk
    unfold setPos1
    split
    · next h => exact absurd h (hne b hb hk)
    · exact hc.running_end hb ⟨hk.symm, rfl, Or.inl rfl⟩
  have no1 : (({ grid := lc.grid, pos := setPos1 lc.pos k w l p } : GLC gx gy gz n).view
      k).atBarrier = true → ∀ b, b ∈ cs → b.k ≠ k := by
    intro hA b hb hk
    exact latBarrier_norun hA b.w b.l (key1 b hb hk)
  have no2 : (({ grid := t.grid, pos := setPos1 t.pos k w l p } : GLC gx gy gz n).view
      k).atBarrier = true → ∀ b, b ∈ cs → b.k ≠ k := by
    intro hA b hb hk
    exact latBarrier_norun hA b.w b.l (key2 b hb hk)
  refine ⟨?_, no2⟩
  cases hA : (({ grid := t.grid, pos := setPos1 t.pos k w l p } : GLC gx gy gz n).view
      k).atBarrier
  · cases hB : (({ grid := lc.grid, pos := setPos1 lc.pos k w l p } : GLC gx gy gz n).view
        k).atBarrier
    · rfl
    · rw [latBarrier_congr (pos_eq_nosteps hc k w l p (no1 hB)), hA] at hB
      cases hB
  · rw [latBarrier_congr (pos_eq_nosteps hc k w l p (no2 hA))]
    exact hA

/-- the step of a lane that is in a step of the catch-up run: the step moves to the front of the
run (or the step changes nothing, at a collective instruction where not all lanes have arrived) -/
theorem step_present {log : BlockId gx gy gz → List (Event n)} (hlog : LogOK log)
    {cs : List (PStep gx gy gz n)} {lc t : GLC gx gy gz n}
    (hnb : ∀ j, (lc.view j).atBarrier = false) (hc : Catch arith kernel log cs lc t)
    (hval : ValOK cs) (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32)
    (hrun : (lc.pos k w l).status = Status.running) (hpres : ∃ b, b ∈ cs ∧ b.dom k w l) :
    ∃ b cs', stepLane arith kernel w l (lc.view k) = some b ∧
      Catch arith kernel log cs' (lc.setBlock k b.release) t ∧ ∀ y, y ∈ cs' → y ∈ cs := by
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
      have hdisj : ∀ b, b ∈ pre → DomDisj b y := by
        rintro b hb k' w' l' ⟨hbd, hyd⟩
        obtain ⟨rfl, rfl, hl'⟩ := hyd
        rcases hl' with rfl | h
        · exact hpre b hb hbd
        · rw [hcy] at h; cases h
      have hmv := Catch.move hlog pre y post lc t hc (fun b hb => hvy b hb (hdisj b hb))
      cases hmv with
      | cons hok' hrest' =>
        obtain ⟨_, hf, _, hrn, _, _⟩ := hok'
        obtain ⟨b, hb, he⟩ := raw_to_step hf.1 (hrn y.l (dom_self y)).2
        exact ⟨b, pre ++ post, hb, by rw [he]; exact hrest', hsub⟩
    · -- the step of a collective instruction
      have hcl : instr.core.collective = true := by rw [← hcoll]; exact hcy
      have hposl : lc.pos y.k y.w l = m.pos y.k y.w y.l := by rw [← hml]; exact hcall hcy l
      have hins : kernel[(lc.pos y.k y.w l).pc]? = some instr := by rw [hposl]; exact hi
      cases htog : (lc.view y.k).together y.w (lc.pos y.k y.w l).pc
      · have hst : stepLane arith kernel y.w l (lc.view y.k) = some (lc.view y.k) :=
          stepLane_coll (lc.view y.k) y.w l instr hrun hins hcl htog
        exact ⟨lc.view y.k, pre ++ y :: post, hst, by rw [noop_step lc hnb]; exact hc,
          fun _ h => h⟩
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
          obtain ⟨_, hf, _, hrn, _, _⟩ := hok'
          obtain ⟨b, hb, he⟩ := raw_to_step hf.1 (hrn y.l (dom_self y)).2
          have heq : stepLane arith kernel y.w y.l (lc.view y.k) =
              stepLane arith kernel y.w l (lc.view y.k) :=
            stepLane_coll_eq arith kernel y.w l y.l (lc.view y.k) instr (hall y.l) hins hcl
          exact ⟨b, pre ++ post, by rw [← heq]; exact hb, by rw [he]; exact hrest', hsub⟩

/-- there is a trace of the warp model and a catch-up run from `lc` to the image of the last
configuration of the trace -/
def Rel (arith : Arith) (kernel : List Instr) (start : Grid gx gy gz n) (lc : GLC gx gy gz n) :
    Prop :=
  ∃ sched wc log cs t,
    traceGrid arith kernel sched (GridConfig.start start) (fun _ => []) = some (wc, log) ∧
    Catch arith kernel log cs lc t ∧ Tgt kernel t wc ∧ ValOK cs

/-- the invariant of the lane configurations -/
def Inv (arith : Arith) (kernel : List Instr) (start : Grid gx gy gz n) (lc : GLC gx gy gz n) :
    Prop :=
  (∀ j, (lc.view j).atBarrier = false) ∧ Rel arith kernel start lc

/-- each step of the lane model is possible and keeps the invariant -/
theorem step_inv {start : Grid gx gy gz n} (hterm : gridTerminates arith kernel start)
    (hrf : gridRaceFree arith kernel start) {lc : GLC gx gy gz n}
    (hinv : Inv arith kernel start lc) (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32) :
    ∃ b, stepLane arith kernel w l (lc.view k) = some b ∧
      Inv arith kernel start (lc.setBlock k b.release) := by
  obtain ⟨hnb, sched, wc, log, cs, t, htr, hc, hT, hval⟩ := hinv
  suffices h : ∃ b, stepLane arith kernel w l (lc.view k) = some b ∧
      Rel arith kernel start (lc.setBlock k b.release) by
    obtain ⟨b, hb, hr⟩ := h
    exact ⟨b, hb, nb_setBlock k lc b hnb, hr⟩
  have hlog := logOK_of_raceFree hrf sched wc log htr
  by_cases hrun : (lc.pos k w l).status = Status.running
  · by_cases hpres : ∃ b, b ∈ cs ∧ b.dom k w l
    · obtain ⟨b, cs', hb, hc', hsub⟩ := step_present hlog hnb hc hval k w l hrun hpres
      exact ⟨b, hb, sched, wc, log, cs', t, htr, hc', hT, hval.sub hsub⟩
    · have habs : ∀ b, b ∈ cs → ¬ b.dom k w l := fun b hb hd => hpres ⟨b, hb, hd⟩
      obtain ⟨ep, ew, _⟩ := hc.absent habs
      have htw : t.pos k w l = wc.pos k w := TgtW.running_lane (hT.2 k w) (by rw [ep]; exact hrun)
      have hrw : (wc.pos k w).status = Status.running := by rw [← htw, ep]; exact hrun
      obtain ⟨b0, hb0⟩ := no_none hterm (run_of_trace htr) k w
      obtain ⟨instr, ctl, p, hins, hctl, hp, hb0e⟩ := stepWarp_cases (c := wc.view k) hrw hb0
      have hb0e' : b0 = (wc.view k).setWarp w p (step arith instr (gget wc.grid k w)) := hb0e
      have htr' := trace_ext htr hb0
      by_cases hpr : p.status = Status.running
      · -- the warp does its step, then the step of the lane is in the catch-up run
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
        obtain ⟨steps, t', hC, hT', hpr', _, hst, _⟩ := ext0 (arith := arith) log' hT k w instr
          ctl p hrw hins hctl hp hpr (race2_of_step (hrf _ _ _ htr k w b0 hb0).1) (fun e he => by rw [hlk]; exact List.mem_append_right _ he)
        have hlog' := logOK_of_raceFree hrf _ _ log' htr'
        have hcat := (hc.mono (fun y _ e he => hmono y.k e he)).append hC
        obtain ⟨hr1, hr2⟩ := hrf sched wc log htr k w b0 hb0
        have hval' : ValOK (cs ++ steps) :=
          valOK_ext hval hc hT.1 k w instr hrw hins
            (fun y hy => (hst y hy).elim fun x h => ⟨_, x, h⟩)
            (fun e f he hf hcf => Classical.byContradiction fun hno =>
              hr1 (Or.inl ⟨e, f, he, hf, hcf, hno⟩))
            (fun f g hf hg hne hcf => Classical.byContradiction fun hno =>
              hr1 (Or.inr (Or.inl ⟨f, g, hf, hg, hne, hcf, hno⟩)))
            (fun j e f hj he hf hg hcf => hr2 ⟨j, e, f, hj, he, hf, hg, hcf⟩)
        obtain ⟨b, cs', hb, hc', hsub⟩ := step_present hlog' hnb hcat hval' k w l hrun (by
          obtain ⟨y, hy, hd⟩ := hpr' l
          exact ⟨y, List.mem_append_right _ hy, hd⟩)
        refine ⟨b, hb, sched ++ [(k, w)], _, log', cs', t', htr', hc', ?_, hval'.sub hsub⟩
        rw [release_not hbf, hb0e', setBlock_setWarp]
        exact hT'
      · -- the lane arrives at `ret` or `bar.sync`
        obtain ⟨hct, hrawlc⟩ := ahead_raw (arith := arith) k w l instr ctl p hrw hins hctl hp hpr
          lc (ep.symm.trans htw) (ew.symm.trans (by rw [hT.1]))
        unfold rawStep at hrawlc
        obtain ⟨b, hb, hbe⟩ := Option.map_eq_some_iff.1 hrawlc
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
        refine ⟨b, hb, ?_⟩
        rw [hstep]
        by_cases hex : ∃ l', l' ≠ l ∧ t.pos k w l' = wc.pos k w
        · have hT1 := ahead_more hT k w l instr ctl p hrw hins hctl hp hpr hex
          obtain ⟨l', hne, hl'⟩ := hex
          have ht1f : (({ grid := t.grid, pos := setPos1 t.pos k w l p } : GLC gx gy gz n).view
              k).atBarrier = false := by
            apply latBarrier_running (w := w) (l := l')
            show (setPos1 t.pos k w l p k w l').status = _
            simp [setPos1, hne, hl', hrw]
          rw [relK_not (hbar.trans ht1f)]
          exact ⟨sched, wc, log, cs, _, htr, hc1, hT1, hval⟩
        · obtain ⟨hbar2, hT'⟩ := ahead_last (arith := arith) hT k w l instr ctl p hins hctl hp hpr
            hct (fun l' hne hl' => hex ⟨l', hne, hl'⟩)
          rw [← hb0e'] at hbar2 hT'
          cases hab : (({ grid := t.grid, pos := setPos1 t.pos k w l p } : GLC gx gy gz n).view
              k).atBarrier
          · -- the barrier does not open
            have hbf : b0.atBarrier = false := by rw [← hbar2]; exact hab
            rw [relK_not (hbar.trans hab)]
            rw [relK_not hab] at hT'
            refine ⟨sched ++ [(k, w)], _, _, cs, _, htr', hc1.mono ?_, hT', hval⟩
            intro y _ e he
            by_cases hj : y.k = k
            · rw [hj] at he
              simp only [hj, ↓reduceIte, hbf, Bool.false_eq_true]
              exact List.mem_append_left _ he
            · simp only [hj, ↓reduceIte]
              exact he
          · -- the barrier opens in the two models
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
            refine ⟨sched ++ [(k, w)], _, _, cs, _, htr', ?_, hT', hval⟩
            refine (hc1.repos _ _ (fun y hy k' w' l' hd hz => hno y hy (hd.1.symm.trans hz))).mono ?_
            intro y hy e he
            have hj : y.k ≠ k := hno y hy
            simp only [hj, ↓reduceIte]
            exact he
  · -- the lane does not run: the step changes nothing
    have hst : stepLane arith kernel w l (lc.view k) = some (lc.view k) :=
      stepLane_idle (c := lc.view k) hrun
    exact ⟨lc.view k, hst, by
      rw [noop_step lc hnb]; exact ⟨sched, wc, log, cs, t, htr, hc, hT, hval⟩⟩

/-! ### The theorem -/

theorem inv_start (start : Grid gx gy gz n) :
    Inv arith kernel start (GridLaneConfig.start start) :=
  ⟨nb_start start, [], GridConfig.start start, fun _ => [], [], GridLaneConfig.start start, rfl,
    Catch.nil _, tgt_start start, valOK_nil⟩

/-- each schedule of the lane model is possible and keeps the invariant -/
theorem inv_run {start : Grid gx gy gz n} (hterm : gridTerminates arith kernel start)
    (hrf : gridRaceFree arith kernel start) :
    ∀ (ls : List (BlockId gx gy gz × Fin n × Fin 32)) (lc : GLC gx gy gz n),
      Inv arith kernel start lc →
      ∃ lc', runGridLanes arith kernel ls lc = some lc' ∧ Inv arith kernel start lc' := by
  intro ls
  induction ls with
  | nil => intro lc hinv; exact ⟨lc, rfl, hinv⟩
  | cons x ls ih =>
    obtain ⟨k, w, l⟩ := x
    intro lc hinv
    obtain ⟨b, hb, hinv'⟩ := step_inv hterm hrf hinv k w l
    obtain ⟨lc', hr, hi⟩ := ih _ hinv'
    exact ⟨lc', by simp only [runGridLanes, hb, Option.bind_some]; exact hr, hi⟩

/-- from a configuration with the invariant, the lane model can go to the end -/
theorem inv_finish {start : Grid gx gy gz n} (hterm : gridTerminates arith kernel start)
    (hrf : gridRaceFree arith kernel start) {lc : GLC gx gy gz n} (hinv : Inv arith kernel start lc) :
    ∃ more c, runGridLanes arith kernel more lc = some c ∧ c.done := by
  obtain ⟨_, sched, wc, log, cs, t, htr, hc, hT, _⟩ := hinv
  have hrun := run_of_trace htr
  obtain ⟨more, cw, hmore, hdone⟩ := hterm sched
  rw [runGrid_append, hrun] at hmore
  simp only [Option.bind_some] at hmore
  obtain ⟨ls, t', hls, hT'⟩ := sim_run hrf more t wc cw hT
    (wf_run sched _ wc (wf_start start) hrun) htr hmore
  exact ⟨_ ++ ls, t', by rw [runGridLanes_append, hc.run]; exact hls, tgt_done hT' hdone⟩

/-- a final configuration with the invariant has a final global memory of the warp model -/
theorem inv_done {start : Grid gx gy gz n} {lc : GLC gx gy gz n}
    (hinv : Inv arith kernel start lc) (hd : lc.done) :
    gridOutput arith kernel start lc.grid.global := by
  obtain ⟨_, sched, wc, log, cs, t, htr, hc, hT, _⟩ := hinv
  cases hc with
  | nil => exact ⟨wc.grid, ⟨sched, wc, run_of_trace htr, tgt_done' hT hd, rfl⟩, by rw [hT.1]⟩
  | cons hok _ =>
    obtain ⟨_, _, _, hrn, _, _⟩ := hok
    have h1 := (hrn _ (dom_self _)).1
    rw [hd] at h1
    cases h1

/-- if a kernel terminates and has no race in the warp model, the lane model terminates and has
the same final global memories -/
theorem lanesAgree : LanesAgree := by
  intro arith kernel gx gy gz n start hterm hrf
  refine ⟨?_, fun out => ⟨?_, ?_⟩⟩
  · intro sched
    obtain ⟨lc, hr, hinv⟩ := inv_run hterm hrf sched _ (inv_start start)
    obtain ⟨more, c, hm, hd⟩ := inv_finish hterm hrf hinv
    exact ⟨more, c, by rw [runGridLanes_append, hr]; exact hm, hd⟩
  · rintro ⟨sched, c, hr, hd, rfl⟩
    obtain ⟨lc, hr', hinv⟩ := inv_run hterm hrf sched _ (inv_start start)
    rw [hr] at hr'
    cases hr'
    exact inv_done hinv hd
  · rintro ⟨final, ⟨sched, c, hr, hd, rfl⟩, rfl⟩
    obtain ⟨ls, t', hls, hT'⟩ := sim_run hrf sched (GridLaneConfig.start start)
      (GridConfig.start start) c (tgt_start start) (wf_start start) (sched := []) (log := fun _ => []) rfl hr
    exact ⟨ls, t', hls, tgt_done hT' hd, by rw [hT'.1]⟩

end Model
