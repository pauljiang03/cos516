import Agent.Model.Helper.Lanes.Steps

namespace Model

def asyncNext (I : Instr) (s : State) (x : Fin 32) : AsyncState :=
  match I with
  | Instr.cp_async_cg_shared_global dst src srcSize =>
      (s.async x).add (startCopy dst src srcSize s x)
  | Instr.cp_async_commit_group => (s.async x).commit
  | Instr.cp_async_wait_group n => (s.async x).wait n
  | _ => s.async x

theorem async_plain (arith : Arith) (I : Instr) (hpl : plain I = true) (act : Fin 32 → Bool)
    (s : State) (x : Fin 32) :
    (stepActive arith act I s).async x = if act x = true then asyncNext I s x else s.async x := by
  have hs : ∀ K, (stepStores arith act K s).async = s.async :=
    fun K => (stepStores_rest _ _ _ _).2.1
  cases I <;>
    first
    | (simp [plain] at hpl; done)
    | (simp [stepActive, asyncNext, onActive, hs]; done)
    | (simp only [stepActive, asyncNext, onActive, hs]; split <;> rfl)

theorem async_step (arith : Arith) (instr : Instr) (act : Fin 32 → Bool) (s : State) (x : Fin 32) :
    (stepActive arith act instr s).async x =
      if instr.lanes s.warp act x = true then asyncNext instr.core s x else s.async x := by
  rw [stepActive_unguard, async_plain arith instr.core (core_plain instr)]

end Model
