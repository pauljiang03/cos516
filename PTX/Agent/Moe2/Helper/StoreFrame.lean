--- AGENT
import DSL.Execution

namespace StoreFrame

theorem fold {α β γ : Type} (f : α → β → α) (g : α → γ)
    (h : ∀ a b, g (f a b) = g a) (xs : List β) (s : α) :
    g (xs.foldl f s) = g s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih, h]

theorem stores {α : Type} (g : State → α) (h : ∀ s a, g (s.apply a) = g s)
    (ar : Arith) (act : Fin 32 → Bool) (i : Instr) (s : State) :
    g (stepStores ar act i s) = g s := by
  unfold stepStores
  apply fold
  intro a l
  split
  · exact fold _ g h _ _
  · rfl

@[simp] theorem warp (ar : Arith) (act : Fin 32 → Bool) (i : Instr) (s : State) :
    (stepStores ar act i s).warp = s.warp :=
  stores State.warp (by intros; unfold State.apply; split <;> rfl) _ _ _ _
@[simp] theorem async (ar : Arith) (act : Fin 32 → Bool) (i : Instr) (s : State) :
    (stepStores ar act i s).async = s.async :=
  stores State.async (by intros; unfold State.apply; split <;> rfl) _ _ _ _
@[simp] theorem params (ar : Arith) (act : Fin 32 → Bool) (i : Instr) (s : State) :
    (stepStores ar act i s).params = s.params :=
  stores State.params (by intros; unfold State.apply; split <;> rfl) _ _ _ _
end StoreFrame
--- AGENT
