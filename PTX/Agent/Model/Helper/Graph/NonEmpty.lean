import Agent.Model.Spec
import Agent.Model.Helper.Lanes.Agreement
import Agent.Model.Helper.Graph.Order
import Agent.Model.Helper.Graph.HasRuns

/-!
Each complete run of the lane model gives an output of the graph model (`kernelOutput_of_run`):
the graph of the run has, for each byte of global memory, a final write with the value of the
memory at the end of the run. This is the direction "`gridOutput` → `kernelOutput`" of
`GraphOutput` (with `lanesAgree`).

The final write of a byte of global memory is the last write event in the order (step index,
slot), or the initial write. No later step changes the byte (`Real.end_after`,
`Real.end_start`).
-/

namespace Model

variable {gx gy gz n : Nat} {arith : Arith} {kernel : List Instr}

/-- a write event to global memory is not async -/
theorem global_write_sync {R : List (Record gx gy gz n)} {e : GEvent gx gy gz n}
    (hs : stepLane arith kernel e.record.step.warp e.record.step.lane e.record.before = some e.record.after)
    (he : e ∈ graphEvents arith kernel R) (hw : e.access.write = true) {a : BitVec 64}
    (ht : e.touches (Loc.global a)) : e.async = false := by
  cases has : e.async
  · rfl
  · obtain ⟨hre, hee⟩ := mem_graphEvents.1 he
    obtain ⟨_, c, _, _, k1⟩ := async_event hs hee has
    rcases k1 with ⟨_, _, hwf, _⟩ | ⟨_, hacc⟩
    · rw [hwf] at hw
      cases hw
    · have ht' : e.access.range.hasGlobal a := ht
      rw [hacc] at ht'
      exact ht'.elim

namespace GraphRuns

theorem release_done_inv {c : LaneConfig n} {v : Fin n} {x : Fin 32}
    (h : (c.release.pos v x).status = Status.done) : (c.pos v x).status = Status.done := by
  unfold LaneConfig.release at h
  split at h
  · by_cases hw : (c.pos v x).status = Status.waiting
    · simp only [hw, ↓reduceIte] at h
      cases h
    · simp only [hw, ↓reduceIte] at h
      exact h
  · exact h

/-- a lane that is done at the end of a real run is done at the start, or is done after a step
of the run in its block -/
theorem done_record (arith : Arith) (kernel : List Instr) :
    ∀ (sched : List (BlockId gx gy gz × Fin n × Fin 32)) (c c' : GridLaneConfig gx gy gz n)
      (bars : BlockId gx gy gz → Nat) (records : List (Record gx gy gz n)),
      runGridLanes arith kernel sched c = some c' →
      runViews arith kernel (realSteps arith kernel sched c) c bars = some records →
      ∀ k w l, (c'.pos k w l).status = Status.done →
        (c.pos k w l).status = Status.done ∨
        ∃ r, r ∈ records ∧ r.step.block = k ∧ (r.after.pos w l).status = Status.done
  | [], c, c', bars, records, h, _ => by
    intro k w l hd
    simp only [runGridLanes, Option.some.injEq] at h
    subst h
    exact Or.inl hd
  | (k0, w0, l0) :: rest, c, c', bars, records, h, hv => by
    intro k w l hd
    unfold runGridLanes at h
    cases hb : stepLane arith kernel w0 l0 (c.view k0) with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h
      simp only [realSteps, hb, runViews, see_real, Option.bind_some] at hv
      obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.1 hv
      rcases done_record arith kernel rest _ c' _ rs h hrs k w l hd with h1 | ⟨r, hr, h2⟩
      · by_cases hk : k = k0
        · subst hk
          right
          refine ⟨_, List.mem_cons_self, rfl, ?_⟩
          have h1' : (b.release.pos w l).status = Status.done := by
            simpa [GridLaneConfig.setBlock] using h1
          exact release_done_inv h1'
        · left
          have e : (c.setBlock k0 b.release).pos k = c.pos k := by
            simp [GridLaneConfig.setBlock, hk]
          rw [e] at h1
          exact h1
      · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, h2⟩

/-- the configuration after the records of a real run -/
def endOf (c : GridLaneConfig gx gy gz n) :
    List (Record gx gy gz n) → GridLaneConfig gx gy gz n
  | [] => c
  | r :: rs => endOf (c.setBlock r.step.block r.after.release) rs

/-- the configuration after the records of a real run is the result of the run -/
theorem real_end (arith : Arith) (kernel : List Instr) :
    ∀ (sched : List (BlockId gx gy gz × Fin n × Fin 32)) (c c' : GridLaneConfig gx gy gz n)
      (bars : BlockId gx gy gz → Nat) (records : List (Record gx gy gz n)),
      runGridLanes arith kernel sched c = some c' →
      runViews arith kernel (realSteps arith kernel sched c) c bars = some records →
      endOf c records = c'
  | [], c, c', bars, records, h, hv => by
    simp only [runGridLanes, Option.some.injEq] at h
    simp only [realSteps, runViews, Option.some.injEq] at hv
    subst h
    subst hv
    rfl
  | (k0, w0, l0) :: rest, c, c', bars, records, h, hv => by
    unfold runGridLanes at h
    cases hb : stepLane arith kernel w0 l0 (c.view k0) with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h
      simp only [realSteps, hb, runViews, see_real, Option.bind_some] at hv
      obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.1 hv
      exact real_end arith kernel rest _ c' _ rs h hrs

section run

variable {c : GridLaneConfig gx gy gz n}
  {bars : BlockId gx gy gz → Nat} {rs : List (Record gx gy gz n)}

/-- the memory at the end of the run is the start memory at a location if no step stores to it -/
theorem Real.end_start (h : Real arith kernel c bars rs) (l : Loc gx gy gz)
    (hno : ∀ (j : Nat) (rj : Record gx gy gz n), rs[j]? = some rj → ¬ Wr arith kernel rj l) :
    (endOf c rs).grid.value l = c.grid.value l := by
  induction h with
  | nil c bars => rfl
  | cons c bars r0 rs h1 h2 h3 h4 h5 ih =>
    show (endOf (c.setBlock r0.step.block r0.after.release) rs).grid.value l = _
    rw [ih (fun j rj hj => hno (j + 1) rj (by rw [List.getElem?_cons_succ]; exact hj))]
    exact Classical.byContradiction fun hne => hno 0 r0 rfl (value_frame h1 h2 l hne)

/-- the memory at the end of the run is the memory after step `j` at a location if no later step
stores to it -/
theorem Real.end_after (h : Real arith kernel c bars rs) (l : Loc gx gy gz) :
    ∀ (j : Nat) (rw : Record gx gy gz n), rs[j]? = some rw → On rw l →
      (∀ (m : Nat) (rm : Record gx gy gz n), j < m → rs[m]? = some rm → ¬ Wr arith kernel rm l) →
      (endOf c rs).grid.value l = wrv rw l := by
  induction h with
  | nil c bars =>
    intro j rw hj
    simp at hj
  | cons c bars r0 rs h1 h2 h3 h4 h5 ih =>
    intro j rw hj hon hno
    show (endOf (c.setBlock r0.step.block r0.after.release) rs).grid.value l = _
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      rw [h5.end_start l (fun m rm hm => hno (m + 1) rm (by omega)
        (by rw [List.getElem?_cons_succ]; exact hm))]
      exact value_after l hon
    | succ j =>
      rw [List.getElem?_cons_succ] at hj
      exact ih j rw hj hon (fun m rm hjm hm => hno (m + 1) rm (by omega)
        (by rw [List.getElem?_cons_succ]; exact hm))

/-- each byte of global memory has a final write in the graph of a real run; its value is the
value of the memory at the end of the run -/
theorem final_end (h : Real arith kernel c bars rs) (a : BitVec 64) :
    (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).final (Loc.global a)
      ((endOf c rs).grid.global a) := by
  by_cases hex : ∃ x, x ∈ graphEvents arith kernel rs ∧
      (x.access.write = true ∧ x.touches (Loc.global a))
  · obtain ⟨m, hm, hP, hmax⟩ := exists_maximal lex lex_trans lex_irrefl
      (fun x : GEvent gx gy gz n => x.access.write = true ∧ x.touches (Loc.global a)) _ hex
    refine ⟨some m, ⟨hm, hP.1, hP.2⟩, ?_, fun w' hw' hc => ?_⟩
    · have hend := h.end_after (Loc.global a) m.index m.record (mem_graph.1 hm).1 trivial
        (fun i rm hi hrm hwr => by
          obtain ⟨e, he, hei, _, hew, het⟩ := event_of_wr hrm hwr
          exact hmax e he ⟨hew, het⟩ (Or.inl (by omega)))
      refine Eq.trans ?_ hend.symm
      symm
      have hs := h.step (mem_graph.1 hm).1
      apply last_value hm hs (global_write_sync hs hm hP.1 hP.2) hP.1 hP.2
      intro f hf hi _ hw ht hlt
      exact hmax f hf ⟨hw, ht⟩ (Or.inr ⟨hi.symm, hlt⟩)
    · have hinv := causal_inv h hc
      cases w' with
      | none => exact hinv
      | some e => exact hmax e hw'.1 ⟨hw'.2.1, hw'.2.2⟩ (Fwd.lex hinv)
  · refine ⟨none, trivial, ?_, fun w' hw' hc => ?_⟩
    · exact (h.end_start (Loc.global a) (fun j rj hj hwr => by
        obtain ⟨e, he, _, _, hew, het⟩ := event_of_wr hj hwr
        exact hex ⟨e, he, hew, het⟩)).symm
    · have hinv := causal_inv h hc
      cases w' with
      | none => exact hinv
      | some e => exact hex ⟨e, hw'.1, hw'.2.1, hw'.2.2⟩

end run

end GraphRuns

/-- each complete run of the lane model gives an output of the graph model -/
theorem kernelOutput_of_run (arith : Arith) (kernel : List Instr) {gx gy gz n : Nat}
    (start : Grid gx gy gz n) {sched : List (BlockId gx gy gz × Fin n × Fin 32)}
    {c : GridLaneConfig gx gy gz n}
    (hrun : runGridLanes arith kernel sched (GridLaneConfig.start start) = some c)
    (hdone : c.done) : kernelOutput arith kernel start c.grid.global := by
  obtain ⟨records, h1, hreal, h3⟩ := GraphRuns.runViews_real arith kernel sched
    (GridLaneConfig.start start) c (fun _ => 0) hrun
  have hend := GraphRuns.real_end arith kernel sched _ c _ records hrun h1
  refine ⟨_, records, GraphRuns.rfOf arith kernel records, GraphRuns.coOf, h1,
    GraphRuns.consistent hreal, GraphRuns.rf_complete arith kernel start records,
    GraphRuns.rf_order arith kernel records, ?_, fun a => ?_⟩
  · intro k w lane
    rcases GraphRuns.done_record arith kernel sched _ c _ records hrun h1 k w lane
      (hdone k w lane) with h | h
    · cases h
    · exact h
  · have hf := GraphRuns.final_end hreal a
    rw [hend] at hf
    exact hf

end Model
