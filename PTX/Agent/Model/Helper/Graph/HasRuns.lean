import Agent.Model.Helper.Graph.Events

/-!
Last part of the proof of `GraphHasRuns`: the graph of a real run is consistent.

* `causal_inv`: the causal order goes forward in the order (step index, slot).
* `async_store`: the store event of a `cp.async` step has a copy, and the copy is open after the step.
* `consistent`: the four axioms.
* `graphHasRuns`: each run of the lane model is one of the execution graphs of the kernel.
-/

namespace Model.GraphRuns

variable {gx gy gz n : Nat}

/-! ### The causal order goes forward -/

/-- `f` is in a later step than `e`, or in the same step, of the same lane, at a later slot, and
`e` is not async -/
def Fwd (e f : GEvent gx gy gz n) : Prop :=
  e.index < f.index ∨ (e.index = f.index ∧ e.lane = f.lane ∧ e.slot < f.slot ∧ e.async = false)

theorem Fwd.trans {a b c : GEvent gx gy gz n} (h1 : Fwd a b) (h2 : Fwd b c) : Fwd a c := by
  rcases h1 with h | ⟨h1, h2', h3, h4⟩ <;> rcases h2 with h' | ⟨h1', h2'', h3', h4'⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, h2'.trans h2'', by omega, h4⟩

theorem Fwd.lex {a b : GEvent gx gy gz n} (h : Fwd a b) : lex a b := by
  rcases h with h | ⟨h1, _, h3, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h3⟩

theorem Fwd.le {a b : GEvent gx gy gz n} (h : Fwd a b) : a.index ≤ b.index := by
  rcases h with h | ⟨h1, _, _, _⟩ <;> omega

/-- what the causal order gives for each pair of events -/
def CausalInv (x y : Option (GEvent gx gy gz n)) : Prop :=
  match x, y with
  | _, none => False
  | none, some _ => True
  | some e, some f => Fwd e f

theorem causal_first {ε β : Type} (x : Execution ε β) {e g : ε} (hc : x.causal e g) :
    ∃ f, (x.po e f ∨ x.sync e f) ∧ (f = g ∨ x.causal f g) := by
  induction hc with
  | po hp => exact ⟨_, Or.inl hp, Or.inl rfl⟩
  | sync hs => exact ⟨_, Or.inr hs, Or.inl rfl⟩
  | trans _ h2 ih1 _ =>
    obtain ⟨z, hz, hzy⟩ := ih1
    refine ⟨z, hz, Or.inr ?_⟩
    rcases hzy with rfl | hzy
    · exact h2
    · exact Execution.causal.trans hzy h2

section real

variable {arith : Arith} {kernel : List Instr} {c : GridLaneConfig gx gy gz n}
  {bars : BlockId gx gy gz → Nat} {rs : List (Record gx gy gz n)}

theorem po_fwd {e f : GEvent gx gy gz n}
    (hp : (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).po (some e) (some f)) : Fwd e f := by
  obtain ⟨_, _, hst, hb⟩ := hp
  rcases hb with ⟨ha, hi | ⟨hi, hs⟩⟩ | ⟨_, hi, _⟩
  · exact Or.inl hi
  · exact Or.inr ⟨hi, hst.2.2, hs, ha⟩
  · exact Or.inl hi

theorem sync_fwd (h : Real arith kernel c bars rs) {e f : GEvent gx gy gz n}
    (hs : (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).sync (some e) (some f)) : e.index < f.index := by
  obtain ⟨he, hf, hk, _, r, _, _, _, hb1, hb2, _⟩ := hs
  rcases Nat.lt_or_ge e.index f.index with hlt | hge
  · exact hlt
  · have := h.bars_mono f.index e.index f.record e.record (mem_graph.1 hf).1 (mem_graph.1 he).1 hge
      hk.symm
    omega

theorem causal_inv (h : Real arith kernel c bars rs) {x y : Option (GEvent gx gy gz n)}
    (hc : (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).causal x y) : CausalInv x y := by
  induction hc with
  | @po e f hp =>
    cases e <;> cases f
    · exact hp
    · trivial
    · exact hp
    · exact po_fwd hp
  | @sync e f hs =>
    cases e <;> cases f
    · exact hs
    · exact False.elim hs
    · exact hs
    · exact Or.inl (sync_fwd h hs)
  | @trans e f g _ _ ih1 ih2 =>
    cases g with
    | none => cases f <;> exact ih2
    | some g =>
      cases f with
      | none => cases e <;> exact False.elim ih1
      | some f =>
        cases e with
        | none => trivial
        | some e => exact Fwd.trans ih1 ih2

/-! ### Accesses -/

/-- the accesses of one lane are all loads, or all stores, or a load and then one more access -/
theorem accesses_shape (arith : Arith) (K : Instr) (s : State) (lane : Fin 32) :
    (∀ a, a ∈ K.accesses arith s lane → a.write = false) ∨
    (∀ a, a ∈ K.accesses arith s lane → a.write = true) ∨
    (∃ x y, K.accesses arith s lane = [x, y] ∧ x.write = false) := by
  cases K <;> first
    | (refine Or.inl ?_; simp [Instr.accesses, ldmatrixAccesses, State.load, Access.write]; done)
    | (refine Or.inr (Or.inl ?_); simp [Instr.accesses, Access.store, AsyncCopy.complete, Access.write]; done)
    | exact Or.inr (Or.inr ⟨_, _, rfl, rfl⟩)
    | skip
  all_goals
    refine Or.inl fun a ha => ?_
    simp only [Instr.accesses, ldmatrixAccesses, List.mem_flatMap, List.mem_map] at ha
    obtain ⟨k, _, i, _, hi⟩ := ha
    rw [← hi]
    rfl

/-- in the accesses of one lane, no store is before a load -/
theorem no_store_before_load (K : Instr) (s : State) (lane : Fin 32) {i j : Nat} {a b : Access}
    (hi : (K.accesses arith s lane)[i]? = some a) (hj : (K.accesses arith s lane)[j]? = some b) (hij : i < j)
    (ha : a.write = true) (hb : b.write = false) : False := by
  rcases accesses_shape arith K s lane with h | h | ⟨x, y, hxy, hx⟩
  · rw [h a (List.mem_of_getElem? hi)] at ha
    cases ha
  · rw [h b (List.mem_of_getElem? hj)] at hb
    cases hb
  · rw [hxy] at hi hj
    obtain ⟨hj', _⟩ := List.getElem?_eq_some_iff.1 hj
    simp only [List.length_cons, List.length_nil] at hj'
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    rw [hx] at ha
    cases ha

/-- the store event of a `cp.async` step: its location is a shared byte of the copy that the step
adds, and the copy is open after the step -/
theorem async_store (h : Real arith kernel c bars rs) {e : GEvent gx gy gz n} {l : Loc gx gy gz}
    (he : e ∈ graphEvents arith kernel rs) (ha : e.async = true) (hw : e.access.write = true)
    (ht : e.touches l) :
    ∃ k a cp, l = Loc.shared k a ∧ e.record.step.block = k ∧
      (Range.shared cp.dst 16).hasShared a ∧
      e.record.after.block.copyOpen e.record.step.warp e.lane e.copy cp := by
  obtain ⟨hr, instr, hi, hl, hm, hasync⟩ := ev_data he
  have hs := h.step hr
  obtain ⟨hrun, hins⟩ := instr_some hi
  have hcopy : (issuesCopy instr.core) = true := by rw [← hasync]; exact ha
  obtain ⟨dst, src, sz, hcore⟩ :
      ∃ dst src sz, instr.core = Instr.cp_async_cg_shared_global dst src sz := by
    generalize instr.core = K at hcopy
    cases K <;> first
      | exact ⟨_, _, _, rfl⟩
      | simp [issuesCopy] at hcopy
  have hcl : instr.core.collective = false := by rw [hcore]; rfl
  obtain ⟨hlane, hgo⟩ := (lanes_single hi hcl _).1 hl
  have hadd := lane_add arith kernel _ _ _ _ hs instr dst src sz hrun hins hcore hgo
  rw [hcore] at hm
  let cp := startCopy dst src sz (e.record.before.block.view e.record.step.warp) e.record.step.lane
  have hacc : e.access = cp.issue := by
    have hmem := List.mem_of_getElem? hm
    rw [hlane] at hmem
    rcases List.mem_cons.1 hmem with h1 | h1
    · rw [h1] at hw
      cases hw
    · exact List.mem_singleton.1 h1
  cases l with
  | global a =>
    rw [touches_iff, hacc] at ht
    exact False.elim ht
  | shared k a =>
    rw [touches_iff, hacc] at ht
    refine ⟨k, a, cp, rfl, ht.1, ht.2, ?_⟩
    unfold Block.copyOpen GEvent.copy
    rw [hlane, hadd, open_add]
    exact List.mem_append_right _ List.mem_cons_self

/-! ### The axioms -/

theorem rf_source (h : Real arith kernel c bars rs) :
    ∀ b w r, (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).rf b w r →
      (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).writes w b ∧
      (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).reads r b ∧ w ≠ r ∧
      (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).value w b =
        (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).value r b := by
  intro l w r hrf
  cases r with
  | none => exact False.elim hrf
  | some r =>
    have hv := rf_values h l w r hrf
    obtain ⟨hm, hw, ht, hsrc⟩ := hrf
    have hvr : (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).value (some r) l =
        r.value l := rfl
    cases w with
    | none =>
      refine ⟨trivial, ⟨hm, hw, ht⟩, fun e => (by cases e), ?_⟩
      rw [hvr, hv]
      rfl
    | some w =>
      refine ⟨⟨hsrc.1.1, hsrc.1.2.1, hsrc.1.2.2.2.1⟩, ⟨hm, hw, ht⟩, fun e => ?_, ?_⟩
      · cases e
        have := hsrc.1.2.2.2.2
        omega
      · rw [hvr, hv]
        rfl

theorem coherence (h : Real arith kernel c bars rs) :
    ∀ b w w', (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).writes w b →
      (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).writes w' b →
      (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).causal w w' →
      (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).co w w' := by
  intro b w w' _ _ hc
  have hinv := causal_inv h hc
  cases w' with
  | none => cases w <;> exact False.elim hinv
  | some w' =>
    cases w with
    | none => trivial
    | some w => exact Fwd.lex hinv

theorem causalityRead (h : Real arith kernel c bars rs) :
    ∀ b r w, (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).causal r w →
      ¬ (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).rf b w r := by
  intro b r w hc hrf
  have hinv := causal_inv h hc
  cases r with
  | none => exact hrf
  | some r =>
    cases w with
    | none => exact hinv
    | some w =>
      have h1 : w.index < r.index := hrf.2.2.2.1.2.2.2.2
      have h2 := Fwd.le hinv
      omega

theorem causalityWrite (h : Real arith kernel c bars rs) :
    ∀ b w r, (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).causal w r →
      (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).writes w b →
      (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).reads r b →
      ∀ w', (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).co w' w →
        ¬ (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).rf b w' r := by
  intro l w r hc hw hr w' hco hrf
  cases r with
  | none => exact hr
  | some r =>
  cases w with
  | none => cases w' <;> exact hco
  | some w =>
  obtain ⟨hwm, hww, hwt⟩ := hw
  obtain ⟨hrm, hrw, hrt⟩ := hr
  have hfwd : Fwd w r := causal_inv h hc
  -- a store event (not `cp.async`) to the location before the read, not earlier than `w`
  have key : ∃ x, Cand arith kernel rs l r.index x ∧ (x = w ∨ w.index < x.index) := by
    cases hasync : w.async with
    | false =>
      rcases hfwd with hlt | ⟨hi, hl, hs, _⟩
      · exact ⟨w, ⟨hwm, hww, hasync, hwt, hlt⟩, Or.inl rfl⟩
      · exfalso
        obtain ⟨hw1, iw, hiw, _, haw, hcw⟩ := ev_data hwm
        obtain ⟨hr1, ir, hir, _, har, _⟩ := ev_data hrm
        rw [hi, hr1] at hw1
        have hrec : r.record = w.record := Option.some.inj hw1
        rw [← hrec, hir] at hiw
        cases hiw
        rw [← hrec, hl] at haw
        exact no_store_before_load _ _ _ haw har hs hww hrw
    | true =>
      obtain ⟨z, hz, hzr⟩ := causal_first _ hc
      cases z with
      | none => rcases hz with hz | hz <;> exact False.elim hz
      | some f =>
        rcases hz with hz | hz
        · obtain ⟨_, hfm, hst, hb⟩ := hz
          rcases hb with ⟨ha, _⟩ | ⟨_, hwf, hjoin⟩
          · rw [hasync] at ha
            cases ha
          · have hfr : f.index ≤ r.index := by
              rcases hzr with hzr | hzr
              · cases hzr
                exact Nat.le_refl _
              · exact Fwd.le (causal_inv h hzr)
            obtain ⟨k, a, cp, rfl, hk, hrange, hopen⟩ := async_store h hwm hasync hww hwt
            have hclosed : ¬ f.record.after.block.copyOpen w.record.step.warp w.lane w.copy cp := by
              rw [hst.2.1, hst.2.2]
              intro ho
              exact Nat.not_le_of_lt hjoin (List.mem_zipIdx ho).1
            obtain ⟨m, rm, hm1, hm2, hrm', hkm, _, hwait⟩ :=
              h.closes_after (mem_graph.1 hwm).1 (mem_graph.1 hfm).1 hwf hst.1.symm
                w.record.step.warp w.lane w.copy cp hopen hclosed
            have hmr : m ≠ r.index := by
              intro e
              subst e
              obtain ⟨hr1, hr2⟩ := mem_graph.1 hrm
              rw [hrm'] at hr1
              have hrec : rm = r.record := Option.some.inj hr1
              have hwr := waits_write (hrec ▸ hwait) hr2
              rw [hrw] at hwr
              cases hwr
            obtain ⟨x, hxm, hxi, hxa, hxw, hxt⟩ :=
              event_of_wr hrm' (waits_wr hwait k (hkm.trans hk) a hrange)
            exact ⟨x, ⟨hxm, hxw, hxa, hxt, by omega⟩, Or.inr (by omega)⟩
        · obtain ⟨_, _, _, ha, _⟩ := hz
          rw [hasync] at ha
          cases ha
  obtain ⟨x, hx, hxw⟩ := key
  obtain ⟨_, _, _, hsrc⟩ := hrf
  cases w' with
  | none => exact hsrc x hx
  | some w' =>
    have hco' : lex w' w := hco
    refine hsrc.2 x hx ?_
    rcases hxw with rfl | hlt
    · exact hco'
    · unfold lex at *
      omega

/-- the graph of a real run is consistent -/
theorem consistent (h : Real arith kernel c bars rs) :
    (graph arith kernel c.grid rs (rfOf arith kernel rs) coOf).consistent :=
  { source := rf_source h
    coherence := coherence h
    causalityRead := causalityRead h
    causalityWrite := causalityWrite h }

end real

end Model.GraphRuns

namespace Model

/-- each run of the lane model is one of the execution graphs of the kernel -/
theorem graphHasRuns : GraphHasRuns := by
  intro arith kernel gx gy gz n start sched c hrun
  obtain ⟨records, h1, hreal, h3⟩ := GraphRuns.runViews_real arith kernel sched
    (GridLaneConfig.start start) c (fun _ => 0) hrun
  exact ⟨_, records, GraphRuns.rfOf arith kernel records, GraphRuns.coOf, h3, h1,
    GraphRuns.consistent hreal, GraphRuns.rf_complete arith kernel start records,
    GraphRuns.rf_order arith kernel records⟩

end Model
