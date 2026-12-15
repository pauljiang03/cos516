import Agent.Model.Helper.Common.Stores

/-! One step of a warp in a configuration: the cases of `stepWarp`, the events of the step, the barrier. -/

namespace Model

theorem stepWarp_running (arith : Arith) (kernel : List Instr) {n : Nat} (w : Fin n) (c : Config n)
    (h : (c.pos w).status = Status.running) :
    stepWarp arith kernel w c =
      (warpStep arith kernel (c.pos w).pc (c.block.view w)).map fun r => c.setWarp w r.1 r.2 := by
  unfold stepWarp
  rw [h]

theorem stepWarp_not_running (arith : Arith) (kernel : List Instr) {n : Nat} (w : Fin n)
    (c : Config n) (h : (c.pos w).status ≠ Status.running) : stepWarp arith kernel w c = some c := by
  unfold stepWarp
  cases hs : (c.pos w).status with
  | running => exact absurd hs h
  | waiting => rfl
  | done => rfl

theorem mem_warpEvents (arith : Arith) (kernel : List Instr) {n : Nat} (w : Fin n) (c : Config n)
    (e : Event n) :
    e ∈ warpEvents arith kernel w c ↔
      (c.pos w).status = Status.running ∧ ∃ instr, kernel[(c.pos w).pc]? = some instr ∧
        ∃ lane, instr.lanes (c.block.view w).warp (fun _ => true) lane = true ∧
          ∃ acc, acc ∈ instr.core.accesses arith (c.block.view w) lane ∧
            e = { warp := w, lane := lane, access := acc, closed := false } := by
  unfold warpEvents
  split
  · next instr hst hk =>
    simp only [List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨lane, he⟩
      cases hl : instr.lanes (c.block.view w).warp (fun _ => true) lane
      · simp [hl] at he
      · simp only [hl, ite_true, List.mem_map] at he
        obtain ⟨acc, hacc, rfl⟩ := he
        exact ⟨hst, instr, hk, lane, hl, acc, hacc, rfl⟩
    · rintro ⟨_, instr', hk', lane, hl, acc, hacc, rfl⟩
      cases Option.some.inj (hk.symm.trans hk')
      refine ⟨lane, ?_⟩
      simp only [hl, ite_true, List.mem_map]
      exact ⟨acc, hacc, rfl⟩
  · next hno =>
    constructor
    · intro he
      exact absurd he List.not_mem_nil
    · rintro ⟨hst, instr, hk, _⟩
      exact absurd hk (hno instr hst)

theorem release_not {n : Nat} {c : Config n} (h : c.atBarrier = false) : c.release = c := by
  unfold Config.release
  simp [h]

theorem release_block {n : Nat} (c : Config n) : c.release.block = c.block := by
  unfold Config.release
  split <;> rfl

end Model
