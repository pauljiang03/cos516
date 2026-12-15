import Agent.Model.Helper.Graph.Step
import Agent.Model.Helper.Lanes.Agreement

/-!
Steps of the lane model on two configurations that are different only in memory: the forms of a
step (`stepLane_none`, `stepLane_apart`, `stepLane_together`, `stepLane_single`), the async state
after a step, and the footprint of a step (`step_fp`).
-/

namespace Model

variable {gx gy gz n : Nat} {arith : Arith} {kernel : List Instr}

/-- the accesses of lane `x` in the step of lane `l` of warp `w` (empty if lane `x` does not
execute in this step) -/
def laneEv (arith : Arith) (kernel : List Instr) (c : LaneConfig n) (w : Fin n) (l : Fin 32) (x : Fin 32) :
    List Access :=
  match (c.pos w l).status with
  | Status.running =>
      match kernel[(c.pos w l).pc]? with
      | none => []
      | some instr =>
          if instr.lanes (c.block.view w).warp (fun _ => true) x = true ∧
              (if instr.core.collective then c.together w (c.pos w l).pc = true else x = l) then
            instr.core.accesses arith (c.block.view w) x
          else []
  | _ => []

/-- true if the accesses of a lane are the accesses of a `cp.async` -/
def cpyOf (l : List Access) : Bool := l.any fun a => a.async

/-- the accesses of the steps that are done: `all` has all of them; `cur` has those that no
barrier has closed, with the mark of a `cp.async` step -/
structure Hist (gx gy gz n : Nat) where
  all : BlockId gx gy gz → Fin n → Fin 32 → Access → Prop
  cur : BlockId gx gy gz → Fin n → Fin 32 → Access → Bool → Prop

def Hist.empty : Hist gx gy gz n where
  all := fun _ _ _ _ => False
  cur := fun _ _ _ _ _ => False

/-- the history after a step of warp `w` of block `k` with accesses `ev` and result `b` (before
the release of the barrier): if the barrier of block `k` opens, the accesses of the lanes that
wait are closed -/
def Hist.next (H : Hist gx gy gz n) (k : BlockId gx gy gz) (w : Fin n)
    (ev : Fin 32 → List Access) (b : LaneConfig n) : Hist gx gy gz n where
  all := fun k' w' x acc => H.all k' w' x acc ∨ (k' = k ∧ w' = w ∧ acc ∈ ev x)
  cur := fun k' w' x acc c =>
    (k' ≠ k ∧ H.cur k' w' x acc c) ∨
    (k' = k ∧ ¬ (b.atBarrier = true ∧ (b.pos w' x).status = Status.waiting) ∧
      (H.cur k' w' x acc c ∨ (w' = w ∧ acc ∈ ev x ∧ c = cpyOf (ev x))))

/-- the step of warp `w` of block `k` from `lc` with accesses `ev` and result `b` has no race with
the steps of the history -/
structure LaneRF (lc : GLC gx gy gz n) (H : Hist gx gy gz n) (k : BlockId gx gy gz) (w : Fin n)
    (ev : Fin 32 → List Access) (b : LaneConfig n) : Prop where
  /-- no conflict on global memory with an access of a different block -/
  blocks : ∀ x acc, acc ∈ ev x → ∀ j w' x' a0, j ≠ k → H.all j w' x' a0 →
    (∃ a, a0.range.hasGlobal a ∧ acc.range.hasGlobal a) →
    (a0.write = true ∨ acc.write = true) → False
  /-- a conflict with an open access of a different lane of the block: the two are writes to the
  same range with the same alignment, the two steps are not `cp.async`, and their data agree -/
  epoch : ∀ x acc, acc ∈ ev x → ∀ w' x' a0 c0, H.cur k w' x' a0 c0 → ¬ (w' = w ∧ x' = x) →
    a0.range.overlap acc.range → (a0.write = true ∨ acc.write = true) →
    a0.write = true ∧ acc.write = true ∧ a0.range = acc.range ∧
    c0 = false ∧ cpyOf (ev x) = false ∧ a0.align = acc.align ∧
    a0.data = acc.data
  /-- no write to bytes that a `cp.async` of the block has read -/
  copy : ∀ x acc, acc ∈ ev x → ∀ w' x' a0, H.all k w' x' a0 → a0.kind = AccessKind.copyLoad →
    a0.range.overlap acc.range → acc.write = true → False
  /-- an access to the destination of a copy that is open before and after the step is a store of
  a `cp.async.wait_group` of a different lane -/
  open_ : ∀ x acc, acc ∈ ev x → ∀ v x' (c : AsyncCopy × Nat),
    (lc.view k).block.copyOpen v x' c.2 c.1 → b.block.copyOpen v x' c.2 c.1 →
    acc.range.overlap (Range.shared c.1.dst 16) →
    acc.write = true ∧ acc.align = 1 ∧ ¬ (v = w ∧ x' = x)

def AOpen (a : AsyncState) (c : AsyncCopy × Nat) : Prop := c ∈ a.open

theorem asyncNext_open {I : Instr} {s : State} {x : Fin 32} {c : AsyncCopy × Nat}
    (h1 : ¬ AOpen (s.async x) c) (h2 : AOpen (asyncNext I s x) c) :
    ∃ dst src sz, I = .cp_async_cg_shared_global dst src sz ∧
      c = (startCopy dst src sz s x, (s.async x).issued) := by
  cases I <;> first | exact absurd h2 h1 | skip
  case cp_async_cg_shared_global =>
    unfold AOpen asyncNext at h2
    rw [open_add] at h2
    exact ⟨_, _, _, rfl, List.mem_singleton.mp ((List.mem_append.mp h2).resolve_left h1)⟩
  case cp_async_commit_group => simp [AOpen, asyncNext, open_commit] at h2; exact absurd h2 h1
  case cp_async_wait_group m =>
    apply False.elim
    apply h1
    unfold AOpen
    rw [open_wait _ m]
    exact List.mem_append_right _ h2

theorem cpyOf_accesses (arith : Arith) (I : Instr) (s : State) (x : Fin 32) :
    cpyOf (I.accesses arith s x) = issuesCopy I := by
  cases h : issuesCopy I
  · apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨a, ha, hc⟩ := List.any_eq_true.mp he
    exact Bool.noConfusion (hc.symm.trans ((access_async ha).trans h))
  · cases I <;> first | rfl | cases h

theorem write_align {I : Instr} {s : State} {x : Fin 32} {acc : Access}
    (h : acc ∈ I.accesses arith s x) (hw : acc.write = true) (ha : acc.align = 1) :
    ∃ m, I = .cp_async_wait_group m := by
  cases I <;> first | exact ⟨_, rfl⟩ | skip
  all_goals simp only [Instr.accesses, ldmatrixAccesses, List.mem_cons, List.not_mem_nil,
    List.mem_flatMap, List.mem_map, or_false] at h
  all_goals first
    | exact h.elim
    | (subst h; cases ha)
    | (rcases h with rfl | rfl <;> cases ha)
    | (obtain ⟨_, _, _, _, rfl⟩ := h; cases ha)

def laneInstr (kernel : List Instr) (c : LaneConfig n) (w : Fin n) (l : Fin 32) : Option Instr :=
  match (c.pos w l).status with
  | Status.running => kernel[(c.pos w l).pc]?
  | _ => none

theorem laneInstr_some {c : LaneConfig n} {w : Fin n} {l : Fin 32} {instr : Instr}
    (h : laneInstr kernel c w l = some instr) :
    (c.pos w l).status = Status.running ∧ kernel[(c.pos w l).pc]? = some instr := by
  unfold laneInstr at h
  split at h
  · rename_i hs
    exact ⟨hs, h⟩
  · cases h

theorem laneInstr_congr {c d : LaneConfig n} (hpos : c.pos = d.pos) (w : Fin n) (l : Fin 32) :
    laneInstr kernel c w l = laneInstr kernel d w l := by
  unfold laneInstr
  rw [hpos]

theorem together_congr {c d : LaneConfig n} (hpos : c.pos = d.pos) (w : Fin n) (pc : Nat) :
    c.together w pc = d.together w pc := by
  unfold LaneConfig.together
  rw [hpos]

theorem mem_laneEv {c : LaneConfig n} {w : Fin n} {l x : Fin 32} {acc : Access} :
    acc ∈ laneEv arith kernel c w l x ↔ ∃ instr, laneInstr kernel c w l = some instr ∧
      goL instr (c.block.warp w x) = true ∧
      (if instr.core.collective = true then c.together w (c.pos w l).pc = true else x = l) ∧
      acc ∈ instr.core.accesses arith (c.block.view w) x := by
  have hl : ∀ instr : Instr, instr.lanes (c.block.view w).warp (fun _ => true) x =
      goL instr (c.block.warp w x) := fun instr => lanes_all instr _ x
  cases hs : (c.pos w l).status with
  | running =>
    cases hk : kernel[(c.pos w l).pc]? with
    | none => simp [laneEv, laneInstr, hs, hk]
    | some instr =>
      simp only [laneEv, laneInstr, hs, hk, hl, Option.some.injEq]
      constructor
      · intro h
        by_cases hc : goL instr (c.block.warp w x) = true ∧
            (if instr.core.collective = true then c.together w (c.pos w l).pc = true else x = l)
        · rw [ite_eq_left hc] at h
          exact ⟨instr, rfl, hc.1, hc.2, h⟩
        · rw [ite_eq_right hc] at h
          cases h
      · rintro ⟨instr', rfl, h1, h2, h3⟩
        rw [ite_eq_left ⟨h1, h2⟩]
        exact h3
  | waiting => simp [laneEv, laneInstr, hs]
  | done => simp [laneEv, laneInstr, hs]

theorem laneEv_congr {c d : LaneConfig n} (hpos : c.pos = d.pos)
    (hwarp : c.block.warp = d.block.warp) (hasync : c.block.async = d.block.async) (w : Fin n)
    (l x : Fin 32)
    (hrs : ∀ x acc, acc ∈ laneEv arith kernel d w l x → acc.write = false → ∀ a,
      acc.range.hasShared a → c.block.shared a = d.block.shared a)
    (hrg : ∀ x acc, acc ∈ laneEv arith kernel d w l x → acc.write = false → ∀ a,
      acc.range.hasGlobal a → c.block.global a = d.block.global a) : laneEv arith kernel c w l x = laneEv arith kernel d w l x := by
  have hw : (c.block.view w).warp = (d.block.view w).warp := by
    show c.block.warp w = d.block.warp w; rw [hwarp]
  have ha : (c.block.view w).async = (d.block.view w).async := by
    show c.block.async w = d.block.async w; rw [hasync]
  unfold laneEv
  rw [hpos, hw, together_congr hpos]
  split
  · next hrun =>
    split
    · rfl
    · next instr hi =>
      by_cases hgo : instr.lanes (d.block.view w).warp (fun _ => true) x = true ∧
          (if instr.core.collective then d.together w (d.pos w l).pc = true else x = l)
      · rw [ite_eq_left hgo, ite_eq_left hgo]
        have hm : ∀ a ∈ instr.core.accesses arith (d.block.view w) x,
            a ∈ laneEv arith kernel d w l x := by
          intro a h
          unfold laneEv
          simp only [hrun, hi, ite_eq_left hgo]
          exact h
        symm
        exact accesses_congr _ _ _ _ _ (congrFun hw.symm x) (congrFun ha.symm x)
          (fun _ => hw.symm)
          (fun a ⟨u, hu, hv, ht⟩ => (hrs x u (hm u hu) hv a ht).symm)
          (fun a ⟨u, hu, hv, ht⟩ => (hrg x u (hm u hu) hv a ht).symm)
      · rw [ite_eq_right hgo, ite_eq_right hgo]
  · rfl

/-! ### The forms of a step -/

/-- the lane does not run: the step changes nothing -/
theorem stepLane_none {c c' : LaneConfig n} {w : Fin n} {l : Fin 32}
    (hli : laneInstr kernel c w l = none) (h : stepLane arith kernel w l c = some c') : c' = c := by
  by_cases hrun : (c.pos w l).status = Status.running
  · simp only [laneInstr, hrun] at hli
    unfold stepLane at h
    simp only [hrun, hli] at h
    cases h
  · rw [stepLane_idle hrun] at h
    exact (Option.some.inj h).symm

/-- collective instruction, the lanes of the warp are not together: the step changes nothing -/
theorem stepLane_apart {c c' : LaneConfig n} {w : Fin n} {l : Fin 32} {instr : Instr}
    (hli : laneInstr kernel c w l = some instr) (hcl : instr.core.collective = true)
    (htog : c.together w (c.pos w l).pc = false) (h : stepLane arith kernel w l c = some c') :
    c' = c := by
  obtain ⟨hrun, hins⟩ := laneInstr_some hli
  unfold stepLane at h
  simp only [hrun, hins] at h
  simp only [hcl, htog, ↓reduceIte, Bool.false_eq_true] at h
  exact (Option.some.inj h).symm

/-- collective instruction, the lanes of the warp are together: the step of the warp -/
theorem stepLane_together {c c' : LaneConfig n} {w : Fin n} {l : Fin 32} {instr : Instr}
    (hli : laneInstr kernel c w l = some instr) (hcl : instr.core.collective = true)
    (htog : c.together w (c.pos w l).pc = true) (h : stepLane arith kernel w l c = some c') :
    c' = c.setWarp w { pc := (c.pos w l).pc + 1, status := Status.running }
      (step arith instr (c.block.view w)) := by
  obtain ⟨hrun, hins⟩ := laneInstr_some hli
  unfold stepLane at h
  simp only [hrun, hins] at h
  simp only [hcl, htog, ↓reduceIte] at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨instr', ctl, hk, hc, hp, h2⟩ := warpStep_some hr
  rw [hins] at hk
  cases hk
  have := control_coll instr _ ctl hc hcl
  subst this
  simp only [ctlPos, Option.some.injEq] at hp
  rw [← hp, h2]

/-- instruction that is not collective: the step of one lane -/
theorem stepLane_single {c c' : LaneConfig n} {w : Fin n} {l : Fin 32} {instr : Instr}
    (hli : laneInstr kernel c w l = some instr) (hnc : instr.core.collective = false)
    (h : stepLane arith kernel w l c = some c') :
    ∃ p, npos kernel instr.core (c.pos w l).pc (goL instr (c.block.warp w l)) = some p ∧
      c' = c.setLane w l p (S1 arith l instr (c.block.view w)) := by
  obtain ⟨hrun, hins⟩ := laneInstr_some hli
  rw [stepLane_nf arith kernel w l c instr hrun hins hnc] at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨p, hp, rfl⟩

/-! ### The async state after a step -/

theorem asyncNext_coll {I : Instr} (hc : I.collective = true) (s : State) (x : Fin 32) :
    asyncNext I s x = s.async x := by
  cases I <;> first | rfl | simp [Instr.collective] at hc

theorem issues_eq {I : Instr} (h : (issuesCopy I) = true) :
    ∃ dst src srcSize, I = Instr.cp_async_cg_shared_global dst src srcSize := by
  cases I <;> first | exact ⟨_, _, _, rfl⟩ | simp [issuesCopy] at h

/-- the async state of a lane that is not the lane of the step does not change -/
theorem stepLane_async_frame {c c' : LaneConfig n} {w : Fin n} {l : Fin 32}
    (h : stepLane arith kernel w l c = some c') (v : Fin n) (x : Fin 32) (hne : ¬ (v = w ∧ x = l)) :
    c'.block.async v x = c.block.async v x := by
  cases hli : laneInstr kernel c w l with
  | none => rw [stepLane_none hli h]
  | some instr =>
    cases hcl : instr.core.collective with
    | true =>
      cases htog : c.together w (c.pos w l).pc with
      | false => rw [stepLane_apart hli hcl htog h]
      | true =>
        rw [stepLane_together hli hcl htog h]
        simp only [LaneConfig.setWarp, Block.update]
        by_cases hv : v = w
        · subst hv
          simp only [↓reduceIte]
          show (stepActive arith (fun _ => true) instr (c.block.view v)).async x = _
          rw [async_step, asyncNext_coll hcl]
          simp only [ite_self]
          rfl
        · simp only [hv, ↓reduceIte]
    | false =>
      obtain ⟨p, _, rfl⟩ := stepLane_single hli hcl h
      simp only [LaneConfig.setLane, Block.update]
      by_cases hv : v = w
      · subst hv
        simp only [↓reduceIte]
        have hx : x ≠ l := fun e => hne ⟨rfl, e⟩
        exact (stepActive_inactive arith instr _ (c.block.view v) x (by simp [hx])).2
      · simp only [hv, ↓reduceIte]

/-- the async state of the lane of the step -/
theorem stepLane_async_self {c c' : LaneConfig n} {w : Fin n} {l : Fin 32} {instr : Instr}
    (h : stepLane arith kernel w l c = some c') (hli : laneInstr kernel c w l = some instr) :
    c'.block.async w l = if goL instr (c.block.warp w l) = true then
      asyncNext instr.core (c.block.view w) l else c.block.async w l := by
  cases hcl : instr.core.collective with
  | true =>
    have hsame : (if goL instr (c.block.warp w l) = true then
        asyncNext instr.core (c.block.view w) l else c.block.async w l) = c.block.async w l := by
      rw [asyncNext_coll hcl]
      split <;> rfl
    rw [hsame]
    cases htog : c.together w (c.pos w l).pc with
    | false => rw [stepLane_apart hli hcl htog h]
    | true =>
      rw [stepLane_together hli hcl htog h]
      simp only [LaneConfig.setWarp, Block.update, ↓reduceIte]
      show (stepActive arith (fun _ => true) instr (c.block.view w)).async l = _
      rw [async_step, asyncNext_coll hcl]
      simp only [ite_self]
      rfl
  | false =>
    obtain ⟨p, _, rfl⟩ := stepLane_single hli hcl h
    simp only [LaneConfig.setLane, Block.update, ↓reduceIte]
    by_cases hgo : goL instr (c.block.warp w l) = true
    · rw [ite_eq_left hgo]
      show (S1 arith l instr (c.block.view w)).async l = _
      rw [S1_go arith instr l (c.block.view w) hgo]
      show (stepActive arith (fun y => decide (y = l)) instr.core (c.block.view w)).async l = _
      rw [async_plain arith instr.core (core_plain instr)]
      simp
    · rw [ite_eq_right hgo]
      show (S1 arith l instr (c.block.view w)).async l = _
      have hgo' : goL instr ((c.block.view w).warp l) = false := by
        cases hg : goL instr ((c.block.view w).warp l)
        · rfl
        · exact absurd hg hgo
      rw [S1_nogo arith instr l (c.block.view w) hgo']
      rfl

/-- a copy closes only in the `cp.async.wait_group` of its lane that completes it -/
theorem stepLane_close {c c' : LaneConfig n} {w : Fin n} {l : Fin 32}
    (h : stepLane arith kernel w l c = some c') {v : Fin n} {x : Fin 32} {cp : AsyncCopy × Nat}
    (ho : AOpen (c.block.async v x) cp) (hn : ¬ AOpen (c'.block.async v x) cp) :
    v = w ∧ x = l ∧ ∃ instr m, laneInstr kernel c w l = some instr ∧
      goL instr (c.block.warp w l) = true ∧ instr.core = Instr.cp_async_wait_group m ∧
      cp.1 ∈ (c.block.async w l).done m ∧ cp.2 < (c'.block.async w l).completed := by
  obtain ⟨hv, hx, i, m, hr, hi, hk, hg, hd⟩ := lane_async _ _ _ _ _ _ h v x cp.2 cp.1 ho hn
  subst hv hx
  refine ⟨rfl, rfl, i, m, by simp [laneInstr, hr, hi],hg, hk, hd, ?_⟩
  rw [stepLane_async_self h (show laneInstr kernel c v x = some i by simp [laneInstr, hr, hi]), ite_eq_left hg]
  have h2 := hn
  rw [stepLane_async_self h (show laneInstr kernel c v x = some i by simp [laneInstr, hr, hi]), ite_eq_left hg] at h2
  exact (asyncNext_close (s := c.block.view v) (I := i.core) (x := x) (id := cp.2) (c := cp.1) ho h2).choose_spec.2.2

theorem ovl_symm {r s : Range} (h : r.overlap s) : s.overlap r := by
  rcases h with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
  · exact Or.inl ⟨a, h2, h1⟩
  · exact Or.inr ⟨a, h2, h1⟩

/-- a copy opens only in the `cp.async` of its lane; the step has the accesses of the copy -/
theorem stepLane_new {c c' : LaneConfig n} {w : Fin n} {l : Fin 32}
    (h : stepLane arith kernel w l c = some c') {v : Fin n} {x : Fin 32} {cp : AsyncCopy × Nat}
    (hn : ¬ AOpen (c.block.async v x) cp) (ho : AOpen (c'.block.async v x) cp) :
    v = w ∧ x = l ∧ cp.1.issue ∈ laneEv arith kernel c w l l ∧
      cpyOf (laneEv arith kernel c w l l) = true := by
  by_cases hvx : v = w ∧ x = l
  · obtain ⟨rfl, rfl⟩ := hvx
    refine ⟨rfl, rfl, ?_⟩
    cases hli : laneInstr kernel c v x with
    | none =>
      rw [stepLane_none hli h] at ho
      exact absurd ho hn
    | some instr =>
      rw [stepLane_async_self h hli] at ho
      by_cases hgo : goL instr (c.block.warp v x) = true
      · rw [ite_eq_left hgo] at ho
        obtain ⟨dst, src, sz, hcore, hcp⟩ := asyncNext_open (s := c.block.view v) hn ho
        have hnc : instr.core.collective = false := by rw [hcore]; rfl
        have hmem : ∀ acc, acc ∈ instr.core.accesses arith (c.block.view v) x →
            acc ∈ laneEv arith kernel c v x x :=
          fun acc ha => mem_laneEv.2 ⟨instr, hli, hgo, by simp [hnc], ha⟩
        refine ⟨hmem _ ?_, ?_⟩
        · rw [hcore, hcp]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · unfold cpyOf
          rw [List.any_eq_true]
          exact ⟨_, hmem _ (by rw [hcore, Instr.accesses]; exact List.mem_cons_self ..), rfl⟩
      · rw [ite_eq_right hgo] at ho
        exact absurd ho hn
  · rw [stepLane_async_frame h v x hvx] at ho
    exact absurd ho hn

/-- a store access of a `cp.async.wait_group` in a step: the step is the step of the lane, and
the copy of the access is open before the step -/
theorem wait_acc {c : LaneConfig n} {w : Fin n} {l x : Fin 32} {acc : Access}
    (h : acc ∈ laneEv arith kernel c w l x) (hw : acc.write = true) (ha : acc.align = 1) :
    x = l ∧ ∃ c2, acc = c2.1.complete ∧
      AOpen (c.block.async w l) c2 := by
  obtain ⟨instr, hli, hgo, hx, hacc⟩ := mem_laneEv.1 h
  obtain ⟨m, hm⟩ := write_align hacc hw ha
  have hnc : instr.core.collective = false := by rw [hm]; rfl
  have hxl : x = l := by simpa [hnc] using hx
  subst x
  rw [hm, Instr.accesses] at hacc
  obtain ⟨c2, hc2, rfl⟩ := List.mem_map.1 hacc
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc2
  refine ⟨rfl, (c2, (c.block.async w l).completed + j),rfl, ?_⟩
  unfold AOpen
  rw [open_wait _ m]
  apply List.mem_append_left
  apply List.mem_zipIdx_iff_le_and_getElem?_sub.mpr
  exact ⟨Nat.le_add_right _ _, by simp only [Nat.add_sub_cancel_left]; exact hj⟩

/-- the async state after a `cp.async.wait_group` -/
theorem stepLane_wait {c c' : LaneConfig n} {w : Fin n} {l : Fin 32} {instr : Instr} {m : Nat}
    (h : stepLane arith kernel w l c = some c') (hli : laneInstr kernel c w l = some instr)
    (hgo : goL instr (c.block.warp w l) = true) (hcore : instr.core = Instr.cp_async_wait_group m) :
    c'.block.async w l = (c.block.async w l).wait m := by
  rw [stepLane_async_self h hli, ite_eq_left hgo, hcore]
  rfl

/-- the async state after a `cp.async` -/
theorem stepLane_copy {c c' : LaneConfig n} {w : Fin n} {l : Fin 32} {instr : Instr}
    {dst : Addr 32} {src : Addr 64} {srcSize : Src32}
    (h : stepLane arith kernel w l c = some c') (hli : laneInstr kernel c w l = some instr)
    (hgo : goL instr (c.block.warp w l) = true)
    (hcore : instr.core = Instr.cp_async_cg_shared_global dst src srcSize) :
    c'.block.async w l =
      (c.block.async w l).add (startCopy dst src srcSize (c.block.view w) l) := by
  rw [stepLane_async_self h hli, ite_eq_left hgo, hcore]
  rfl

/-! ### Accesses -/

theorem access_store_iff {I : Instr} {s : State} {x : Fin 32} {a : Access}
    (h : a ∈ I.accesses arith s x) : a.kind = .store ↔ issuesCopy I = false ∧ a.write = true := by
  rw [← access_async h]
  exact ⟨fun hk => ⟨by unfold Access.async; rw [hk], store_write hk⟩,
    fun ⟨ha, hw⟩ => store_kind hw ha⟩

def laneWr (arith : Arith) (kernel : List Instr) (d : LaneConfig n) (w : Fin n) (l : Fin 32) (P : Range → Prop) :
    Prop :=
  ∃ instr, laneInstr kernel d w l = some instr ∧ (issuesCopy instr.core) = false ∧
    ∃ x acc, acc ∈ laneEv arith kernel d w l x ∧ acc.write = true ∧ P acc.range

/-- two configurations that are equal but for memory, and equal on the bytes that the step reads:
the results are equal but for memory, the written bytes are equal, and the step from `d` changes
only the written bytes -/
theorem step_fp {c d c' d' : LaneConfig n} {w : Fin n} {l : Fin 32}
    (hpos : c.pos = d.pos) (hwarp : c.block.warp = d.block.warp)
    (hasync : c.block.async = d.block.async) (hpar : c.block.params = d.block.params)
    (hrs : ∀ x acc, acc ∈ laneEv arith kernel d w l x → acc.write = false → ∀ a,
      acc.range.hasShared a → c.block.shared a = d.block.shared a)
    (hrg : ∀ x acc, acc ∈ laneEv arith kernel d w l x → acc.write = false → ∀ a,
      acc.range.hasGlobal a → c.block.global a = d.block.global a)
    (hc : stepLane arith kernel w l c = some c') (hd : stepLane arith kernel w l d = some d') :
    c'.pos = d'.pos ∧ c'.block.warp = d'.block.warp ∧ c'.block.async = d'.block.async ∧
    c'.block.params = d'.block.params ∧
    (∀ a, (laneWr arith kernel d w l (fun r => r.hasShared a) → c'.block.shared a = d'.block.shared a) ∧
      (¬ laneWr arith kernel d w l (fun r => r.hasShared a) → d'.block.shared a = d.block.shared a)) ∧
    (∀ a, (laneWr arith kernel d w l (fun r => r.hasGlobal a) → c'.block.global a = d'.block.global a) ∧
      (¬ laneWr arith kernel d w l (fun r => r.hasGlobal a) → d'.block.global a = d.block.global a)) := by
  have hlic := laneInstr_congr (kernel := kernel) hpos w l
  have hsw : (c.block.view w).warp = (d.block.view w).warp := by
    show c.block.warp w = d.block.warp w; rw [hwarp]
  have hsa : (c.block.view w).async = (d.block.view w).async := by
    show c.block.async w = d.block.async w; rw [hasync]
  cases hli : laneInstr kernel d w l with
  | none =>
    rw [hli] at hlic
    rw [stepLane_none hlic hc, stepLane_none hli hd]
    refine ⟨hpos, hwarp, hasync, hpar, fun a => ⟨?_, fun _ => rfl⟩, fun a => ⟨?_, fun _ => rfl⟩⟩
    · rintro ⟨instr, hi, _⟩
      rw [hli] at hi; cases hi
    · rintro ⟨instr, hi, _⟩
      rw [hli] at hi; cases hi
  | some instr =>
    rw [hli] at hlic
    cases hcl : instr.core.collective with
    | true =>
      have hnw : ∀ P, ¬ laneWr arith kernel d w l P := by
        rintro P ⟨instr', hi, _, x, acc, hacc, hw, _⟩
        obtain ⟨instr'', hi'', _, _, hacc'⟩ := mem_laneEv.1 hacc
        rw [hli] at hi''; cases hi''
        rw [(coll_access hcl hacc').1] at hw
        cases hw
      cases htog : d.together w (d.pos w l).pc with
      | false =>
        have htogc : c.together w (c.pos w l).pc = false := by
          rw [together_congr hpos, hpos]; exact htog
        rw [stepLane_apart hlic hcl htogc hc, stepLane_apart hli hcl htog hd]
        exact ⟨hpos, hwarp, hasync, hpar, fun a => ⟨fun h => absurd h (hnw _), fun _ => rfl⟩,
          fun a => ⟨fun h => absurd h (hnw _), fun _ => rfl⟩⟩
      | true =>
        have htogc : c.together w (c.pos w l).pc = true := by
          rw [together_congr hpos, hpos]; exact htog
        rw [stepLane_together hlic hcl htogc hc, stepLane_together hli hcl htog hd]
        have hrd : ∀ x, goL instr ((d.block.view w).warp x) = true → ∀ acc,
            acc ∈ instr.core.accesses arith (d.block.view w) x → ∀ a, acc.range.hasShared a →
            (c.block.view w).shared a = (d.block.view w).shared a := by
          intro x hgo acc hacc a ha
          refine hrs x acc (mem_laneEv.2 ⟨instr, hli, hgo, ?_, hacc⟩) ((coll_access hcl hacc).1) a ha
          rw [ite_eq_left hcl]; exact htog
        obtain ⟨f1, f2, f3, f4⟩ := foot_coll arith instr.core (core_plain instr) hcl
          (fun x => goL instr ((d.block.view w).warp x)) (d.block.view w) (c.block.view w) hsw hsa hpar
          (fun x hx a ⟨u, hu, _, ha⟩ => hrd x hx u hu a ha)
        obtain ⟨g1, g2, g3, g4⟩ := foot_coll arith instr.core (core_plain instr) hcl
          (fun x => goL instr ((d.block.view w).warp x)) (d.block.view w) (d.block.view w) rfl rfl rfl
          (fun _ _ _ _ => rfl)
        have ec : step arith instr (c.block.view w) =
            stepActive arith (fun x => goL instr ((d.block.view w).warp x)) instr.core
              (c.block.view w) := by
          rw [step_goL, hsw]
        have ed : step arith instr (d.block.view w) =
            stepActive arith (fun x => goL instr ((d.block.view w).warp x)) instr.core
              (d.block.view w) := step_goL arith instr _
        rw [ec, ed]
        refine ⟨?_, ?_, ?_, hpar, fun a => ⟨fun h => absurd h (hnw _), fun _ => ?_⟩,
          fun a => ⟨fun h => absurd h (hnw _), fun _ => ?_⟩⟩
        · simp only [LaneConfig.setWarp]
          rw [hpos]
        · simp only [LaneConfig.setWarp, Block.update]
          rw [f1, hwarp]
        · simp only [LaneConfig.setWarp, Block.update]
          rw [f2, hasync]
        · simp only [LaneConfig.setWarp, Block.update]
          rw [g3]; rfl
        · simp only [LaneConfig.setWarp, Block.update]
          rw [g4]; rfl
    | false =>
      obtain ⟨p, hp, rfl⟩ := stepLane_single hlic hcl hc
      obtain ⟨p', hp', rfl⟩ := stepLane_single hli hcl hd
      have hpp : p = p' := by
        rw [hpos, hwarp, hp'] at hp
        exact (Option.some.inj hp).symm
      subst hpp
      have hgoEv : goL instr (d.block.warp w l) = true → ∀ acc,
          acc ∈ instr.core.accesses arith (d.block.view w) l → acc ∈ laneEv arith kernel d w l l := by
        intro hgo acc hacc
        refine mem_laneEv.2 ⟨instr, hli, hgo, ?_, hacc⟩
        rw [ite_eq_right (by simp [hcl])]
      obtain ⟨f1, f2, f3, f4⟩ := foot_guard arith instr hcl l (d.block.view w) (c.block.view w)
        (by rw [hsw]) (by rw [hsa]) hpar
        (by
          rintro hgo a ⟨acc, hacc, hw, ha⟩
          exact hrs l acc (hgoEv hgo acc hacc) hw a ha)
        (by
          rintro hgo a ⟨acc, hacc, hw, ha⟩
          exact hrg l acc (hgoEv hgo acc hacc) hw a ha)
      obtain ⟨_, _, g3, g4⟩ := foot_guard arith instr hcl l (d.block.view w) (d.block.view w)
        rfl rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      have hother : ∀ (s : State) (x : Fin 32), x ≠ l →
          (S1 arith l instr s).warp x = s.warp x ∧ (S1 arith l instr s).async x = s.async x :=
        fun s x hx => stepActive_inactive arith instr _ s x (by simp [hx])
      have hWs : ∀ a, laneWr arith kernel d w l (fun r => r.hasShared a) ↔
          (goL instr ((d.block.view w).warp l) = true ∧ WrS arith instr.core (d.block.view w) l a) := by
        intro a
        constructor
        · rintro ⟨instr', hi, hcp, x, acc, hacc, hw, ha⟩
          rw [hli] at hi; cases hi
          obtain ⟨instr'', hi'', hgo, hx, hacc'⟩ := mem_laneEv.1 hacc
          rw [hli] at hi''; cases hi''
          rw [ite_eq_right (by simp [hcl])] at hx
          subst hx
          exact ⟨hgo, ⟨acc, hacc', (access_store_iff hacc').2 ⟨hcp, hw⟩, ha⟩⟩
        · rintro ⟨hgo, hW⟩
          obtain ⟨acc, hacc, hk, ha⟩ := hW
          obtain ⟨hcp, hw⟩ := (access_store_iff hacc).1 hk
          exact ⟨instr, hli, hcp, l, acc, hgoEv hgo acc hacc, hw, ha⟩
      have hWg : ∀ a, laneWr arith kernel d w l (fun r => r.hasGlobal a) ↔
          (goL instr ((d.block.view w).warp l) = true ∧ WrG arith instr.core (d.block.view w) l a) := by
        intro a
        constructor
        · rintro ⟨instr', hi, hcp, x, acc, hacc, hw, ha⟩
          rw [hli] at hi; cases hi
          obtain ⟨instr'', hi'', hgo, hx, hacc'⟩ := mem_laneEv.1 hacc
          rw [hli] at hi''; cases hi''
          rw [ite_eq_right (by simp [hcl])] at hx
          subst hx
          exact ⟨hgo, ⟨acc, hacc', (access_store_iff hacc').2 ⟨hcp, hw⟩, ha⟩⟩
        · rintro ⟨hgo, hW⟩
          obtain ⟨acc, hacc, hk, ha⟩ := hW
          obtain ⟨hcp, hw⟩ := (access_store_iff hacc).1 hk
          exact ⟨instr, hli, hcp, l, acc, hgoEv hgo acc hacc, hw, ha⟩
      refine ⟨?_, ?_, ?_, hpar, fun a => ⟨fun h => ?_, fun h => ?_⟩,
        fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
      · simp only [LaneConfig.setLane]
        rw [hpos]
      · simp only [LaneConfig.setLane, Block.update]
        have : (S1 arith l instr (c.block.view w)).warp = (S1 arith l instr (d.block.view w)).warp := by
          funext x
          by_cases hx : x = l
          · subst hx; exact f1
          · rw [(hother _ x hx).1, (hother _ x hx).1, hsw]
        rw [this, hwarp]
      · simp only [LaneConfig.setLane, Block.update]
        have : (S1 arith l instr (c.block.view w)).async =
            (S1 arith l instr (d.block.view w)).async := by
          funext x
          by_cases hx : x = l
          · subst hx; exact f2
          · rw [(hother _ x hx).2, (hother _ x hx).2, hsa]
        rw [this, hasync]
      · exact (f3 a).1 ((hWs a).1 h)
      · exact (g3 a).2 (fun hh => h ((hWs a).2 hh))
      · exact (f4 a).1 ((hWg a).1 h)
      · exact (g4 a).2 (fun hh => h ((hWg a).2 hh))

end Model
