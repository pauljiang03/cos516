import Agent.Model.Helper.Graph.Async
import Agent.Model.Helper.Common.Values

namespace Model

def issuesCopy (i : Instr) : Bool :=
  match i with
  | .cp_async_cg_shared_global _ _ _ => true
  | _ => false

theorem access_async {arith : Arith} {K : Instr} {s : State} {lane : Fin 32} {a : Access}
    (h : a ∈ K.accesses arith s lane) : a.async = issuesCopy K := by
  cases K <;> simp only [Instr.accesses, ldmatrixAccesses, List.mem_cons, List.not_mem_nil,
    List.mem_flatMap, List.mem_map, or_false] at h
  all_goals first
    | exact h.elim
    | (subst h; rfl)
    | (rcases h with rfl | rfl <;> rfl)
    | (obtain ⟨_, _, rfl⟩ := h; rfl)
    | (obtain ⟨_, _, _, _, rfl⟩ := h; rfl)

theorem store_kind {a : Access} (hw : a.write = true) (ha : a.async = false) : a.kind = .store := by
  cases a with
  | mk k _ _ _ => cases k <;> first | rfl | (cases hw; done) | cases ha

theorem open_add (a : AsyncState) (c : AsyncCopy) :
    (a.add c).open = a.open ++ [(c, a.issued)] := by
  simp only [AsyncState.open, AsyncState.issued, AsyncState.add, ← List.append_assoc]
  rw [List.zipIdx_append, List.zipIdx_singleton]

theorem open_commit (a : AsyncState) : a.commit.open = a.open := by
  simp [AsyncState.open, AsyncState.commit]

theorem open_wait (a : AsyncState) (m : Nat) :
    a.open = (a.done m).zipIdx a.completed ++ (a.wait m).open := by
  unfold AsyncState.open AsyncState.wait AsyncState.done
  simp only
  rw [← List.zipIdx_append, ← List.append_assoc, ← List.flatten_append, List.take_append_drop]

theorem asyncNext_close {I : Instr} {s : State} {x : Fin 32} {c : AsyncCopy} {id : Nat}
    (h1 : (c, id) ∈ (s.async x).open) (h2 : (c, id) ∉ (asyncNext I s x).open) :
    ∃ m, I = Instr.cp_async_wait_group m ∧ c ∈ (s.async x).done m ∧
      id < (asyncNext I s x).completed := by
  cases I <;> first | exact absurd h1 h2 | skip
  case cp_async_cg_shared_global => simp [asyncNext, open_add, h1] at h2
  case cp_async_commit_group => simp [asyncNext, open_commit, h1] at h2
  case cp_async_wait_group m =>
    rw [open_wait _ m] at h1
    have h := (List.mem_append.mp h1).resolve_right h2
    exact ⟨m, rfl, List.mem_of_getElem? (List.mem_zipIdx_iff_le_and_getElem?_sub.mp h).2,
      (List.mem_zipIdx h).2.1⟩

variable {n : Nat}

/-- a collective instruction changes no memory and no async state -/
theorem step_coll (arith : Arith) (instr : Instr) (hc : instr.core.collective = true) (s : State) :
    (step arith instr s).shared = s.shared ∧ (step arith instr s).global = s.global ∧
      (step arith instr s).async = s.async := by
  unfold step
  rw [stepActive_unguard]
  generalize instr.lanes s.warp (fun _ => true) = L
  generalize instr.core = K at hc
  cases K <;> first
    | exact ⟨rfl, rfl, rfl⟩
    | simp [Instr.collective] at hc

/-! ### The forms of a lane step -/

theorem lane_cases (arith : Arith) (kernel : List Instr) (w : Fin n) (l : Fin 32)
    (c b : LaneConfig n) (hs : stepLane arith kernel w l c = some b) :
    b = c ∨
    (∃ instr p, (c.pos w l).status = Status.running ∧ kernel[(c.pos w l).pc]? = some instr ∧
      instr.core.collective = true ∧ b = c.setWarp w p (step arith instr (c.block.view w))) ∨
    (∃ instr p, (c.pos w l).status = Status.running ∧ kernel[(c.pos w l).pc]? = some instr ∧
      instr.core.collective = false ∧
      b = c.setLane w l p (S1 arith l instr (c.block.view w))) := by
  cases hrun : (c.pos w l).status with
  | running =>
    cases hins : kernel[(c.pos w l).pc]? with
    | none => simp [stepLane, hrun, hins] at hs
    | some instr =>
      cases hcl : instr.core.collective with
      | true =>
        unfold stepLane at hs
        simp only [hrun, hins, hcl, ite_true] at hs
        split at hs
        · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hs
          obtain ⟨instr', ctl, hk, _, _, h2⟩ := warpStep_some hr'
          rw [hins] at hk
          cases hk
          exact Or.inr (Or.inl ⟨instr, r'.1, rfl, rfl, hcl, by rw [h2]⟩)
        · cases hs
          exact Or.inl rfl
      | false =>
        rw [stepLane_nf arith kernel w l c instr hrun hins hcl] at hs
        obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.1 hs
        exact Or.inr (Or.inr ⟨instr, p, rfl, rfl, hcl, rfl⟩)
  | waiting =>
    simp only [stepLane, hrun, Option.some.injEq] at hs
    exact Or.inl hs.symm
  | done =>
    simp only [stepLane, hrun, Option.some.injEq] at hs
    exact Or.inl hs.symm

/-- memory changes only inside a store access of the lane that makes the step -/
theorem lane_frame (arith : Arith) (kernel : List Instr) (w : Fin n) (l : Fin 32)
    (c b : LaneConfig n) (hs : stepLane arith kernel w l c = some b) :
    (∀ a, b.block.shared a ≠ c.block.shared a →
      ∃ instr acc, (c.pos w l).status = Status.running ∧ kernel[(c.pos w l).pc]? = some instr ∧
        instr.core.collective = false ∧ (issuesCopy instr.core) = false ∧
        goL instr (c.block.warp w l) = true ∧
        acc ∈ instr.core.accesses arith (c.block.view w) l ∧ acc.write = true ∧ acc.range.hasShared a) ∧
    (∀ a, b.block.global a ≠ c.block.global a →
      ∃ instr acc, (c.pos w l).status = Status.running ∧ kernel[(c.pos w l).pc]? = some instr ∧
        instr.core.collective = false ∧ (issuesCopy instr.core) = false ∧
        goL instr (c.block.warp w l) = true ∧
        acc ∈ instr.core.accesses arith (c.block.view w) l ∧ acc.write = true ∧ acc.range.hasGlobal a) := by
  rcases lane_cases arith kernel w l c b hs with rfl | ⟨instr, p, _, _, hcl, rfl⟩ |
    ⟨instr, p, hrun, hins, hcl, rfl⟩
  · exact ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  · obtain ⟨hs, hg, _⟩ := step_coll arith instr hcl (c.block.view w)
    exact ⟨fun a h => absurd (congrFun hs a) h, fun a h => absurd (congrFun hg a) h⟩
  · obtain ⟨_, _, hs, hg⟩ := foot_guard arith instr hcl l (c.block.view w) (c.block.view w)
      rfl rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    constructor
    · intro a h
      obtain ⟨hgo, u, hu, hw, ha⟩ := Classical.byContradiction (fun hn => h ((hs a).2 hn))
      have hc := (access_async hu).symm
      unfold Access.async at hc
      rw [hw] at hc
      exact ⟨instr, u, hrun, hins, hcl, hc, hgo, hu, store_write hw, ha⟩
    · intro a h
      obtain ⟨hgo, u, hu, hw, ha⟩ := Classical.byContradiction (fun hn => h ((hg a).2 hn))
      have hc := (access_async hu).symm
      unfold Access.async at hc
      rw [hw] at hc
      exact ⟨instr, u, hrun, hins, hcl, hc, hgo, hu, store_write hw, ha⟩

/-- an open copy is closed only by a `wait_group` step of its lane -/
theorem lane_async (arith : Arith) (kernel : List Instr) (w : Fin n) (l : Fin 32)
    (c b : LaneConfig n) (hs : stepLane arith kernel w l c = some b) (w' : Fin n) (l' : Fin 32)
    (id : Nat) (cp : AsyncCopy) (h1 : c.block.copyOpen w' l' id cp) (h2 : ¬ b.block.copyOpen w' l' id cp) :
    w' = w ∧ l' = l ∧ ∃ instr m, (c.pos w l).status = Status.running ∧
      kernel[(c.pos w l).pc]? = some instr ∧ instr.core = Instr.cp_async_wait_group m ∧
      goL instr (c.block.warp w l) = true ∧ cp ∈ ((c.block.view w).async l).done m := by
  rcases lane_cases arith kernel w l c b hs with rfl | ⟨instr, p, hrun, hins, hcl, rfl⟩ |
    ⟨instr, p, hrun, hins, hcl, rfl⟩
  · exact absurd h1 h2
  · exfalso
    apply h2
    obtain ⟨_, _, h3⟩ := step_coll arith instr hcl (c.block.view w)
    have e : (c.setWarp w p (step arith instr (c.block.view w))).block.async w' l' =
        c.block.async w' l' := by
      show (if w' = w then (step arith instr (c.block.view w)).async else c.block.async w') l' = _
      rw [h3]
      by_cases hw : w' = w
      · rw [ite_eq_left hw, hw]; rfl
      · rw [ite_eq_right hw]
    unfold Block.copyOpen
    rw [e]
    exact h1
  · have e0 : (c.setLane w l p (S1 arith l instr (c.block.view w))).block.async w' l' =
        (if w' = w then (S1 arith l instr (c.block.view w)).async else c.block.async w') l' :=
      rfl
    unfold Block.copyOpen at h1 h2
    rw [e0] at h2
    by_cases hw : w' = w
    · subst hw
      rw [ite_eq_left rfl] at h2
      by_cases hl : l' = l
      · subst hl
        cases hgo : goL instr (c.block.warp w' l') with
        | false =>
          rw [S1_nogo arith instr l' (c.block.view w') hgo] at h2
          exact absurd h1 h2
        | true =>
          unfold S1 at h2
          rw [async_step, lanes_eq, ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨decide_eq_true rfl, hgo⟩)] at h2
          obtain ⟨m, hK, hd, _⟩ := asyncNext_close (s := c.block.view w') h1 h2
          exact ⟨rfl, rfl, instr, m, hrun, hins, hK, hgo, hd⟩
      · exfalso
        apply h2
        rw [(stepActive_inactive arith instr (fun y => decide (y = l)) (c.block.view w') l'
          (by simp [hl])).2]
        exact h1
    · rw [ite_eq_right hw] at h2
      exact absurd h1 h2

/-- a `cp.async` step puts its copy at the end of `pending` of the lane -/
theorem lane_add (arith : Arith) (kernel : List Instr) (w : Fin n) (l : Fin 32)
    (c b : LaneConfig n) (hs : stepLane arith kernel w l c = some b) (instr : Instr)
    (dst : Addr 32) (src : Addr 64) (sz : Src32)
    (hrun : (c.pos w l).status = Status.running) (hins : kernel[(c.pos w l).pc]? = some instr)
    (hcore : instr.core = Instr.cp_async_cg_shared_global dst src sz)
    (hgo : goL instr (c.block.warp w l) = true) :
    b.block.async w l =
      (c.block.async w l).add (startCopy dst src sz (c.block.view w) l) := by
  have hcl : instr.core.collective = false := by rw [hcore]; rfl
  rw [stepLane_nf arith kernel w l c instr hrun hins hcl] at hs
  obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.1 hs
  show (if w = w then (S1 arith l instr (c.block.view w)).async else c.block.async w) l = _
  rw [ite_eq_left rfl, S1_go arith instr l (c.block.view w) hgo, hcore]
  simp [S1, stepActive, onActive, Block.view]

end Model
