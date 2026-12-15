import Agent.Model.Spec
import Agent.Model.Helper

-- which write a read can get its value from when there are no races
theorem raceFreeReads : RaceFreeReads := by
  --- AGENT
  intro ε β x hc hr b w r hrf
  obtain ⟨hw, hrd, hne, _⟩ := hc.source b w r hrf
  have hwr : x.causal w r := by
    rcases hr w r hne ⟨b, Or.inl ⟨hw, Or.inl hrd⟩⟩ with h | h | h
    · exact h
    · exact absurd hrf (hc.causalityRead b r w h)
    · exact absurd hrd (h.1 b).2
  refine ⟨hwr, fun w' hw' hw'r => ?_⟩
  have hno : ¬ x.causal w w' := fun h =>
    hc.causalityWrite b w' r hw'r hw' hrd w (hc.coherence b w w' hw hw' h) hrf
  refine ⟨hno, ?_⟩
  by_cases heq : w' = w
  · exact Or.inl heq
  · rcases hr w' w heq ⟨b, Or.inl ⟨hw', Or.inr hw⟩⟩ with h | h | h
    · exact Or.inr (Or.inl h)
    · exact absurd h hno
    · exact Or.inr (Or.inr h)
  --- AGENT

-- how the list of accesses agrees with the reads and writes of a warp step
theorem writesAgree : WritesAgree := by
  --- AGENT
  exact Model.writesAgree
  --- AGENT

theorem readsAgree : ReadsAgree := by
  --- AGENT
  exact Model.readsAgree
  --- AGENT

-- termination and outputs when we schedule one lane at a time
theorem lanesAgree : LanesAgree := by
  --- AGENT
  exact Model.lanesAgree
  --- AGENT

-- one example of functions that satisfy the conditions on floating point operations
theorem arithExists : ArithExists := by
  --- AGENT
  refine ⟨{
    mma := fun _ _ => Vector.replicate 4 0
    addRound := fun x y => if y = 0x80000000#32 then x else if x = 0x80000000#32 then y else 0
    cvtF16 := fun x => x.setWidth 16
    addRound16 := fun _ _ => 0
    subF32 := fun x y => if y = 0#32 then x else 0
    mulF32 := fun x y => if y = 0x3F800000#32 then x else if x = 0x3F800000#32 then y else 0
    maxF32 := fun x y => if x = y then x else 0
    divF32 := fun _ _ => 0
    fmaF32 := fun _ _ _ => 0
    ex2F32 := fun x => x
    cvtF32 := fun x => x.setWidth 32
    mulComm := ?_, maxComm := ?_, fmaComm := ?_, mulOne := ?_, addNegZero := ?_, subZero := ?_,
    maxSelf := ?_, cvtRound := ?_ }⟩
  · intro x y
    by_cases hx : x = 0x3F800000#32 <;> by_cases hy : y = 0x3F800000#32 <;> simp [hx, hy]
  · intro x y
    by_cases h : x = y
    · simp [h]
    · have h' : ¬ y = x := fun e => h e.symm
      simp [h, h']
  · intro x y z
    rfl
  · intro x _
    simp
  · intro x _
    refine ⟨by simp, ?_⟩
    by_cases hx : x = 0x80000000#32 <;> simp [hx]
  · intro x _
    simp
  · intro x _
    simp
  · intro x _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := x.isLt
    omega
  --- AGENT

-- going from lane schedules to execution graphs
theorem graphHasRuns : GraphHasRuns := by
  --- AGENT
  exact Model.graphHasRuns
  --- AGENT

theorem graphRaceFree : GraphRaceFree := by
  --- AGENT
  exact Model.graphRaceFree
  --- AGENT

theorem graphOutput : GraphOutput := by
  --- AGENT
  exact Model.graphOutput
  --- AGENT

-- race checks for stores, loads and copies in one warp
theorem testEqualStores : TestEqualStores := by
  --- AGENT
  exact Model.testEqualStores
  --- AGENT

theorem testUnequalStores : TestUnequalStores := by
  --- AGENT
  exact Model.testUnequalStores
  --- AGENT

theorem testReadBeforeBarrier : TestReadBeforeBarrier := by
  --- AGENT
  exact Model.testReadBeforeBarrier
  --- AGENT

theorem testReadAfterBarrier : TestReadAfterBarrier := by
  --- AGENT
  exact Model.testReadAfterBarrier
  --- AGENT

theorem testEqualCopies : TestEqualCopies := by
  --- AGENT
  exact Model.testEqualCopies
  --- AGENT
