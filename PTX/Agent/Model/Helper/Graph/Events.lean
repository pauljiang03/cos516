import Agent.Model.Helper.Graph.Records

/-!
Third part of the proof of `GraphHasRuns`: the events of the graph, and the relations `rf` and `co`
of a real run.

* `mem_events`, `mem_graph`: what an event of the graph is.
* `rfOf`: a read reads from the last store event (not `cp.async`) to the location in an earlier
  step, or from the initial write if there is none.
* `coOf`: the order of the events by (step index, slot), with the initial write first.
* `rf_complete`, `rf_order`, `rf_values`.
-/

namespace Model.GraphRuns

variable {gx gy gz n : Nat} {arith : Arith}

/-! ### Events -/

theorem mem_events {kernel : List Instr} {i : Nat} {r : Record gx gy gz n} {e : GEvent gx gy gz n} :
    e ∈ r.events arith kernel i ↔
      ∃ instr, r.instr kernel = some instr ∧ e.lane ∈ r.lanes kernel ∧
        (instr.core.accesses arith (r.before.block.view r.step.warp) e.lane)[e.slot]? = some e.access ∧
        e.index = i ∧ e.record = r ∧ e.async = (issuesCopy instr.core) := by
  unfold Record.events
  cases hi : r.instr kernel with
  | none => simp
  | some instr =>
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨lane, hl, ⟨acc, slot⟩, hm, rfl⟩
      rw [List.mem_zipIdx_iff_getElem?] at hm
      exact ⟨instr, rfl, hl, hm, rfl, rfl, access_async (List.mem_of_getElem? hm)⟩
    · rintro ⟨instr', hi', hl, hm, h1, h2, h3⟩
      cases hi'
      refine ⟨e.lane, hl, (e.access, e.slot), List.mem_zipIdx_iff_getElem?.2 hm, ?_⟩
      cases e
      simp only at h1 h2 h3
      subst h1 h2
      rfl

theorem mem_graph {kernel : List Instr} {rs : List (Record gx gy gz n)} {e : GEvent gx gy gz n} :
    e ∈ graphEvents arith kernel rs ↔
      rs[e.index]? = some e.record ∧ e ∈ e.record.events arith kernel e.index := by
  unfold graphEvents
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨⟨r, i⟩, hm, he⟩
    rw [List.mem_zipIdx_iff_getElem?] at hm
    obtain ⟨_, _, _, _, h1, h2, _⟩ := mem_events.1 he
    simp only at h1 h2 hm he
    subst h1 h2
    exact ⟨hm, he⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(e.record, e.index), List.mem_zipIdx_iff_getElem?.2 h1, h2⟩

/-- the data of an event of the graph -/
theorem ev_data {kernel : List Instr} {rs : List (Record gx gy gz n)} {e : GEvent gx gy gz n}
    (he : e ∈ graphEvents arith kernel rs) :
    rs[e.index]? = some e.record ∧ ∃ instr, e.record.instr kernel = some instr ∧
      e.lane ∈ e.record.lanes kernel ∧
      (instr.core.accesses arith (e.record.before.block.view e.record.step.warp) e.lane)[e.slot]? =
        some e.access ∧
      e.async = (issuesCopy instr.core) := by
  obtain ⟨h1, h2⟩ := mem_graph.1 he
  obtain ⟨instr, hi, hl, hm, _, _, ha⟩ := mem_events.1 h2
  exact ⟨h1, instr, hi, hl, hm, ha⟩

theorem touches_iff (e : GEvent gx gy gz n) (l : Loc gx gy gz) :
    e.touches l ↔ Touch e.record e.access l := by
  cases l <;> exact Iff.rfl

theorem touches_on {e : GEvent gx gy gz n} {l : Loc gx gy gz} (h : e.touches l) : On e.record l := by
  cases l with
  | shared k a => exact h.1
  | global a => trivial

theorem event_of_wr {kernel : List Instr} {rs : List (Record gx gy gz n)} {m : Nat}
    {rm : Record gx gy gz n} {l : Loc gx gy gz} (hm : rs[m]? = some rm) (hwr : Wr arith kernel rm l) :
    ∃ e, e ∈ graphEvents arith kernel rs ∧ e.index = m ∧ e.async = false ∧ e.access.write = true ∧
      e.touches l := by
  obtain ⟨instr, lane, acc, hi, hcopy, hl, hacc, hw, ht⟩ := hwr
  obtain ⟨slot, hslot⟩ := List.mem_iff_getElem?.1 hacc
  refine ⟨{ index := m, lane := lane, slot := slot, record := rm, access := acc },
    mem_graph.2 ⟨hm, mem_events.2 ⟨instr, hi, hl, hslot, rfl, rfl, access_async hacc⟩⟩, rfl, (access_async hacc).trans hcopy, hw, ?_⟩
  exact (touches_iff _ l).2 ht

/-- a `wait_group` step has a store access to each byte of a copy that it completes -/
theorem waits_wr {kernel : List Instr} {rm : Record gx gy gz n} {lane : Fin 32} {cp : AsyncCopy}
    (hwait : Waits kernel rm lane cp) (k : BlockId gx gy gz) (hk : rm.step.block = k)
    (a : BitVec 32) (ha : (Range.shared cp.dst 16).hasShared a) : Wr arith kernel rm (Loc.shared k a) := by
  obtain ⟨instr, m, hi, hcore, hl, hd⟩ := hwait
  refine ⟨instr, lane, cp.complete, hi, by rw [hcore]; rfl, hl, ?_, rfl,
    hk, ha⟩
  rw [hcore]
  exact List.mem_map_of_mem hd

/-- each event of a `wait_group` step is a store -/
theorem waits_write {kernel : List Instr} {rm : Record gx gy gz n} {lane : Fin 32} {cp : AsyncCopy}
    (hwait : Waits kernel rm lane cp) {i : Nat} {e : GEvent gx gy gz n}
    (he : e ∈ rm.events arith kernel i) : e.access.write = true := by
  obtain ⟨instr, m, hi, hcore, _, _⟩ := hwait
  obtain ⟨instr', hi', _, hm, _⟩ := mem_events.1 he
  rw [hi] at hi'
  cases hi'
  rw [hcore] at hm
  have hmem := List.mem_of_getElem? hm
  simp only [Instr.accesses, List.mem_map] at hmem
  obtain ⟨c, _, hc⟩ := hmem
  rw [← hc]
  rfl

/-! ### `rf` and `co` of a real run -/

/-- order of the events by (step index, slot) -/
def lex (e f : GEvent gx gy gz n) : Prop :=
  e.index < f.index ∨ (e.index = f.index ∧ e.slot < f.slot)

theorem lex_trans (a b c : GEvent gx gy gz n) (h1 : lex a b) (h2 : lex b c) : lex a c := by
  unfold lex at *
  omega

theorem lex_irrefl (a : GEvent gx gy gz n) : ¬ lex a a := by
  unfold lex
  omega

/-- `w` is a store event (not `cp.async`) to the location in a step before step `i` -/
def Cand (arith : Arith) (kernel : List Instr) (rs : List (Record gx gy gz n)) (l : Loc gx gy gz) (i : Nat)
    (w : GEvent gx gy gz n) : Prop :=
  w ∈ graphEvents arith kernel rs ∧ w.access.write = true ∧ w.async = false ∧ w.touches l ∧ w.index < i

/-- a read reads from the last store event (not `cp.async`) to the location in an earlier step,
or from the initial write if there is none -/
def rfOf (arith : Arith) (kernel : List Instr) (rs : List (Record gx gy gz n)) (l : Loc gx gy gz)
    (w r : Option (GEvent gx gy gz n)) : Prop :=
  match r with
  | none => False
  | some r => r ∈ graphEvents arith kernel rs ∧ r.access.write = false ∧ r.touches l ∧
      match w with
      | none => ∀ w', ¬ Cand arith kernel rs l r.index w'
      | some w => Cand arith kernel rs l r.index w ∧ ∀ w', Cand arith kernel rs l r.index w' → ¬ lex w w'

/-- the initial write is first, then the events in the order (step index, slot) -/
def coOf (e f : Option (GEvent gx gy gz n)) : Prop :=
  match e, f with
  | none, some _ => True
  | some e, some f => lex e f
  | _, none => False

theorem exists_maximal {α : Type} (lt : α → α → Prop) (htr : ∀ a b c, lt a b → lt b c → lt a c)
    (hirr : ∀ a, ¬ lt a a) (P : α → Prop) :
    ∀ (L : List α), (∃ x, x ∈ L ∧ P x) → ∃ x, x ∈ L ∧ P x ∧ ∀ y, y ∈ L → P y → ¬ lt x y
  | [], h => by
    obtain ⟨x, hx, _⟩ := h
    cases hx
  | a :: L, h => by
    by_cases hL : ∃ x, x ∈ L ∧ P x
    · obtain ⟨m, hm, hPm, hmax⟩ := exists_maximal lt htr hirr P L hL
      by_cases ha : P a ∧ lt m a
      · refine ⟨a, List.mem_cons_self, ha.1, fun y hy hPy hlt => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hirr _ hlt
        · exact hmax y hy hPy (htr _ _ _ ha.2 hlt)
      · refine ⟨m, List.mem_cons_of_mem _ hm, hPm, fun y hy hPy hlt => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ha ⟨hPy, hlt⟩
        · exact hmax y hy hPy hlt
    · obtain ⟨x, hx, hPx⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · refine ⟨x, List.mem_cons_self, hPx, fun y hy hPy hlt => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hirr _ hlt
        · exact hL ⟨y, hy, hPy⟩
      · exact absurd ⟨x, hx, hPx⟩ hL

/-- each read has a source -/
theorem rf_complete (arith : Arith) (kernel : List Instr) (g : Grid gx gy gz n) (rs : List (Record gx gy gz n)) :
    (graph arith kernel g rs (rfOf arith kernel rs) coOf).complete := by
  intro r l hr
  cases r with
  | none => exact hr.elim
  | some r =>
    obtain ⟨hmem, hw, ht⟩ := hr
    by_cases hc : ∃ w, w ∈ graphEvents arith kernel rs ∧ Cand arith kernel rs l r.index w
    · obtain ⟨w, _, hcw, hmax⟩ :=
        exists_maximal lex lex_trans lex_irrefl (Cand arith kernel rs l r.index) _ hc
      exact ⟨some w, hmem, hw, ht, hcw, fun w' hw' => hmax w' hw'.1 hw'⟩
    · exact ⟨none, hmem, hw, ht, fun w' hw' => hc ⟨w', hw'.1, hw'⟩⟩

theorem rf_order (arith : Arith) (kernel : List Instr) (rs : List (Record gx gy gz n)) : rfOrder (rfOf arith kernel rs) := by
  intro l w r h
  exact h.2.2.2.1.2.2.2.2

/-- each read has the value of its source -/
def RfValues (start : Grid gx gy gz n)
    (rf : Loc gx gy gz → Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop) : Prop :=
  ∀ l w r, rf l w (some r) →
    r.value l = match w with
      | none => start.value l
      | some w => w.value l

theorem read_at {w : Nat} (m : Mem w) (base a : BitVec w) (n : Nat)
    (h : ∃ i, i < n ∧ base + BitVec.ofNat w i = a) :
    (m.readBytes base n).getD (a - base).toNat 0 = m a := by
  obtain ⟨i, hi, rfl⟩ := h
  have e : base + BitVec.ofNat w i - base = BitVec.ofNat w i := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [e]
  have lt : (BitVec.ofNat w i).toNat < n := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
  unfold Mem.readBytes
  rw [List.getD, List.getElem?_map, List.getElem?_eq_getElem (by simpa), List.getElem_range]
  simp only [Option.map_some, Option.getD_some, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem read_value {kernel : List Instr} {rs : List (Record gx gy gz n)} {e : GEvent gx gy gz n} {l : Loc gx gy gz}
    (he : e ∈ graphEvents arith kernel rs) (hr : e.access.write = false) (ht : e.touches l) :
    e.value l = match l with
      | .shared _ a => e.record.before.block.shared a
      | .global a => e.record.before.block.global a := by
  obtain ⟨_, _, _, _, hm, _⟩ := ev_data he
  have hd := (access_shape (List.mem_of_getElem? hm)).2.2 hr
  unfold GEvent.value
  rw [hd]
  unfold GEvent.touches at ht
  cases l <;> cases er : e.access.range <;> rw [er] at ht
  · exact read_at _ _ _ _ ht.2
  · exact ht.2.elim
  · exact ht.elim
  · exact read_at _ _ _ _ ht

theorem last_value {kernel : List Instr} {rs : List (Record gx gy gz n)}
    {e : GEvent gx gy gz n} {l : Loc gx gy gz}
    (he : e ∈ graphEvents arith kernel rs)
    (hs : stepLane arith kernel e.record.step.warp e.record.step.lane e.record.before = some e.record.after)
    (ha : e.async = false) (hw : e.access.write = true) (ht : e.touches l)
    (hm : ∀ f, f ∈ graphEvents arith kernel rs → f.index = e.index → f.async = false →
      f.access.write = true → f.touches l → e.slot < f.slot → False) : wrv e.record l = e.value l := by
  obtain ⟨hr, instr, hi, hl, hacc, has⟩ := ev_data he
  have hnc : instr.core.collective = false := by
    cases hc : instr.core.collective
    · rfl
    · exact absurd (coll_access hc (List.mem_of_getElem? hacc)).1 (by simp [hw])
  obtain ⟨hlane, hgo⟩ := (lanes_single hi hnc _).mp hl
  obtain ⟨hrun, hins⟩ := instr_some hi
  rw [stepLane_nf _ _ _ _ _ _ hrun hins hnc] at hs
  obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp hs
  have kind := store_kind hw ha
  have eq : ∀ j v, e.slot < j →
      (instr.core.accesses arith (e.record.before.block.view e.record.step.warp) e.record.step.lane)[j]? = some v →
      v.kind = .store → ¬ Touch e.record v l := by
    intro j v hj hv hk hvt
    have hj' := access_async (List.mem_of_getElem? hv)
    refine hm ⟨e.index, e.record.step.lane, j, e.record, v⟩
      (mem_graph.2 ⟨hr, mem_events.2 ⟨instr, hi, hlane ▸ hl, hv, rfl, rfl, hj'⟩⟩)
      rfl (hj'.trans (has.symm.trans ha)) (store_write hk) ((touches_iff _ _).2 hvt) hj
  rw [hlane] at hacc
  unfold wrv
  rw [← hp]
  cases l with
  | shared k a =>
    have h : LastStore (fun v => StoresS v a)
        (instr.core.accesses arith (e.record.before.block.view e.record.step.warp) e.record.step.lane) e.slot e.access :=
      ⟨hacc, ⟨kind, ht.2⟩, fun j v hj hv h => eq j v hj hv h.1 ⟨ht.1, h.2⟩⟩
    have hh := single_shared hgo h
    exact hh.trans (by unfold valS GEvent.value; cases e.access.range <;> rfl)
  | global a =>
    have h : LastStore (fun v => StoresG v a)
        (instr.core.accesses arith (e.record.before.block.view e.record.step.warp) e.record.step.lane) e.slot e.access :=
      ⟨hacc, ⟨kind, ht⟩, fun j v hj hv h => eq j v hj hv h.1 h.2⟩
    have hh := single_global hgo h
    exact hh.trans (by unfold valG GEvent.value; cases e.access.range <;> rfl)

/-- each read gets the value of its source -/
theorem rf_values {kernel : List Instr} {c : GridLaneConfig gx gy gz n}
    {bars : BlockId gx gy gz → Nat} {rs : List (Record gx gy gz n)}
    (h : Real arith kernel c bars rs) : RfValues c.grid (rfOf arith kernel rs) := by
  intro l w r hrf
  obtain ⟨hmem, hw, ht, hsrc⟩ := hrf
  have hr := (mem_graph.1 hmem).1
  have hon : On r.record l := touches_on ht
  have hrd : r.value l = rd r.record l := by
    obtain ⟨c0, b0, hs⟩ := h.at hr
    obtain ⟨_, hb, hv, _⟩ := hs.cons_inv
    rw [read_value hmem hw ht, hb]
    unfold rd
    rw [hv]
    cases l <;> rfl
  rw [hrd]
  cases w with
  | none =>
    show rd r.record l = c.grid.value l
    exact h.rd_start l _ _ hr hon (fun j rj hj hrj hwr => by
      obtain ⟨e, he, hidx, ha, hwt, htt⟩ := event_of_wr hrj hwr
      exact hsrc e ⟨he, hwt, ha, htt, by omega⟩)
  | some w =>
    obtain ⟨⟨hwm, hww, hwa, hwt, hwi⟩, hmax⟩ := hsrc
    show rd r.record l = w.value l
    have hwv : w.value l = wrv w.record l := by
      symm
      apply last_value hwm (h.step (mem_graph.1 hwm).1) hwa hww hwt
      intro f hf hi ha hfw hft hlt
      exact hmax f ⟨hf, hfw, ha, hft, hi ▸ hwi⟩ (Or.inr ⟨hi.symm, hlt⟩)
    rw [hwv]
    exact h.rd_after l (mem_graph.1 hwm).1 hr hwi hon (touches_on hwt) (fun m rm hm1 hm2 hrm hwr => by
      obtain ⟨e, he, hidx, ha, hwt', htt⟩ := event_of_wr hrm hwr
      exact hmax e ⟨he, hwt', ha, htt, by omega⟩ (Or.inl (by omega)))

end Model.GraphRuns
