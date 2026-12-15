import Agent.FlashAttention.Helper.Integer2
import Agent.FlashAttention.Helper.Formulas
--- AGENT
namespace FA
open Instr TA
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
variable {c : Ctx} {a : Nat} {s : State}
theorem k448 : flashAttention[448]? = some (or_b32 ⟨19⟩ (.reg ⟨317⟩) (.reg ⟨318⟩)) := rfl
theorem r448 (r : Reach c a s) (h : 448 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨19⟩ = u448 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 448) (hi := 1863) (Instr.wr32 ⟨19⟩) (fun w => (w l).r32 ⟨19⟩ = u448 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k448] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u448, r446 ht (by decide) l, r447 ht (by decide) l] <;> rfl
theorem k449 : flashAttention[449]? = some (xor_b32 ⟨20⟩ (.reg ⟨19⟩) 64) := rfl
theorem r449 (r : Reach c a s) (h : 449 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨20⟩ = u449 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 449) (hi := 1863) (Instr.wr32 ⟨20⟩) (fun w => (w l).r32 ⟨20⟩ = u449 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k449] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u449, r448 ht (by decide) l] <;> rfl
theorem k450 : flashAttention[450]? = some (shl_b32 ⟨319⟩ (.reg ⟨12⟩) 8) := rfl
theorem r450 (r : Reach c a s) (h : 450 < a ∧ a ≤ 453) (l : Fin 32) :
    (s.warp l).r32 ⟨319⟩ = u450 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 450) (hi := 453) (Instr.wr32 ⟨319⟩) (fun w => (w l).r32 ⟨319⟩ = u450 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k450] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u450, r55 ht (by decide) l] <;> rfl
theorem k451 : flashAttention[451]? = some (bfe_s32 ⟨320⟩ (.reg ⟨3⟩) 4 1) := rfl
theorem r451 (r : Reach c a s) (h : 451 < a ∧ a ≤ 560) (l : Fin 32) :
    (s.warp l).r32 ⟨320⟩ = u451 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 451) (hi := 560) (Instr.wr32 ⟨320⟩) (fun w => (w l).r32 ⟨320⟩ = u451 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k451] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u451, r32 ht (by decide) l] <;> rfl
theorem k452 : flashAttention[452]? = some (and_b32 ⟨321⟩ (.reg ⟨3⟩) 16) := rfl
theorem r452 (r : Reach c a s) (h : 452 < a ∧ a ≤ 516) (l : Fin 32) :
    (s.warp l).r32 ⟨321⟩ = u452 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 452) (hi := 516) (Instr.wr32 ⟨321⟩) (fun w => (w l).r32 ⟨321⟩ = u452 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k452] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u452, r32 ht (by decide) l] <;> rfl
theorem k453 : flashAttention[453]? = some (or_b32 ⟨322⟩ (.reg ⟨319⟩) (.reg ⟨314⟩)) := rfl
theorem r453 (r : Reach c a s) (h : 453 < a ∧ a ≤ 454) (l : Fin 32) :
    (s.warp l).r32 ⟨322⟩ = u453 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 453) (hi := 454) (Instr.wr32 ⟨322⟩) (fun w => (w l).r32 ⟨322⟩ = u453 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k453] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u453, r450 ht (by decide) l, r443 ht (by decide) l] <;> rfl
theorem k454 : flashAttention[454]? = some (xor_b32 ⟨323⟩ (.reg ⟨322⟩) (.reg ⟨321⟩)) := rfl
theorem r454 (r : Reach c a s) (h : 454 < a ∧ a ≤ 484) (l : Fin 32) :
    (s.warp l).r32 ⟨323⟩ = u454 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 454) (hi := 484) (Instr.wr32 ⟨323⟩) (fun w => (w l).r32 ⟨323⟩ = u454 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k454] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u454, r452 ht (by decide) l, r453 ht (by decide) l] <;> rfl
theorem k455 : flashAttention[455]? = some (add_s32 ⟨324⟩ (.reg ⟨220⟩) (.reg ⟨323⟩)) := rfl
theorem r455 (r : Reach c a s) (h : 455 < a ∧ a ≤ 463) (l : Fin 32) :
    (s.warp l).r32 ⟨324⟩ = u455 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 455) (hi := 463) (Instr.wr32 ⟨324⟩) (fun w => (w l).r32 ⟨324⟩ = u455 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k455] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u455, r156 ht (by decide) l, r454 ht (by decide) l] <;> rfl
theorem k456 : flashAttention[456]? = some (add_s32 ⟨21⟩ (.reg ⟨324⟩) 65536) := rfl
theorem r456 (r : Reach c a s) (h : 456 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨21⟩ = u456 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 456) (hi := 1863) (Instr.wr32 ⟨21⟩) (fun w => (w l).r32 ⟨21⟩ = u456 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k456] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u456, r455 ht (by decide) l] <;> rfl
theorem k457 : flashAttention[457]? = some (add_s32 ⟨22⟩ (.reg ⟨324⟩) 65664) := rfl
theorem r457 (r : Reach c a s) (h : 457 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨22⟩ = u457 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 457) (hi := 1863) (Instr.wr32 ⟨22⟩) (fun w => (w l).r32 ⟨22⟩ = u457 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k457] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u457, r455 ht (by decide) l] <;> rfl
theorem k458 : flashAttention[458]? = some (add_s32 ⟨23⟩ (.reg ⟨324⟩) 69632) := rfl
theorem r458 (r : Reach c a s) (h : 458 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨23⟩ = u458 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 458) (hi := 1863) (Instr.wr32 ⟨23⟩) (fun w => (w l).r32 ⟨23⟩ = u458 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k458] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u458, r455 ht (by decide) l] <;> rfl
theorem k459 : flashAttention[459]? = some (add_s32 ⟨24⟩ (.reg ⟨324⟩) 69760) := rfl
theorem r459 (r : Reach c a s) (h : 459 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨24⟩ = u459 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 459) (hi := 1863) (Instr.wr32 ⟨24⟩) (fun w => (w l).r32 ⟨24⟩ = u459 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k459] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u459, r455 ht (by decide) l] <;> rfl
theorem k460 : flashAttention[460]? = some (add_s32 ⟨25⟩ (.reg ⟨324⟩) 73728) := rfl
theorem r460 (r : Reach c a s) (h : 460 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨25⟩ = u460 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 460) (hi := 1863) (Instr.wr32 ⟨25⟩) (fun w => (w l).r32 ⟨25⟩ = u460 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k460] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u460, r455 ht (by decide) l] <;> rfl
theorem k461 : flashAttention[461]? = some (add_s32 ⟨26⟩ (.reg ⟨324⟩) 73856) := rfl
theorem r461 (r : Reach c a s) (h : 461 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨26⟩ = u461 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 461) (hi := 1863) (Instr.wr32 ⟨26⟩) (fun w => (w l).r32 ⟨26⟩ = u461 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k461] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u461, r455 ht (by decide) l] <;> rfl
theorem k462 : flashAttention[462]? = some (add_s32 ⟨27⟩ (.reg ⟨324⟩) 77824) := rfl
theorem r462 (r : Reach c a s) (h : 462 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨27⟩ = u462 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 462) (hi := 1863) (Instr.wr32 ⟨27⟩) (fun w => (w l).r32 ⟨27⟩ = u462 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k462] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u462, r455 ht (by decide) l] <;> rfl
theorem k463 : flashAttention[463]? = some (add_s32 ⟨28⟩ (.reg ⟨324⟩) 77952) := rfl
theorem r463 (r : Reach c a s) (h : 463 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨28⟩ = u463 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 463) (hi := 1863) (Instr.wr32 ⟨28⟩) (fun w => (w l).r32 ⟨28⟩ = u463 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k463] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u463, r455 ht (by decide) l] <;> rfl
theorem k464 : flashAttention[464]? = some (xor_b32 ⟨325⟩ (.reg ⟨323⟩) 32) := rfl
theorem r464 (r : Reach c a s) (h : 464 < a ∧ a ≤ 465) (l : Fin 32) :
    (s.warp l).r32 ⟨325⟩ = u464 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 464) (hi := 465) (Instr.wr32 ⟨325⟩) (fun w => (w l).r32 ⟨325⟩ = u464 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k464] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u464, r454 ht (by decide) l] <;> rfl
theorem k465 : flashAttention[465]? = some (add_s32 ⟨326⟩ (.reg ⟨220⟩) (.reg ⟨325⟩)) := rfl
theorem r465 (r : Reach c a s) (h : 465 < a ∧ a ≤ 473) (l : Fin 32) :
    (s.warp l).r32 ⟨326⟩ = u465 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 465) (hi := 473) (Instr.wr32 ⟨326⟩) (fun w => (w l).r32 ⟨326⟩ = u465 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k465] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u465, r464 ht (by decide) l, r156 ht (by decide) l] <;> rfl
theorem k466 : flashAttention[466]? = some (add_s32 ⟨29⟩ (.reg ⟨326⟩) 65536) := rfl
theorem r466 (r : Reach c a s) (h : 466 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨29⟩ = u466 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 466) (hi := 1863) (Instr.wr32 ⟨29⟩) (fun w => (w l).r32 ⟨29⟩ = u466 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k466] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u466, r465 ht (by decide) l] <;> rfl
theorem k467 : flashAttention[467]? = some (add_s32 ⟨30⟩ (.reg ⟨326⟩) 65664) := rfl
theorem r467 (r : Reach c a s) (h : 467 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨30⟩ = u467 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 467) (hi := 1863) (Instr.wr32 ⟨30⟩) (fun w => (w l).r32 ⟨30⟩ = u467 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k467] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u467, r465 ht (by decide) l] <;> rfl
theorem k468 : flashAttention[468]? = some (add_s32 ⟨31⟩ (.reg ⟨326⟩) 69632) := rfl
theorem r468 (r : Reach c a s) (h : 468 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨31⟩ = u468 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 468) (hi := 1863) (Instr.wr32 ⟨31⟩) (fun w => (w l).r32 ⟨31⟩ = u468 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k468] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u468, r465 ht (by decide) l] <;> rfl
theorem k469 : flashAttention[469]? = some (add_s32 ⟨32⟩ (.reg ⟨326⟩) 69760) := rfl
theorem r469 (r : Reach c a s) (h : 469 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨32⟩ = u469 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 469) (hi := 1863) (Instr.wr32 ⟨32⟩) (fun w => (w l).r32 ⟨32⟩ = u469 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k469] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u469, r465 ht (by decide) l] <;> rfl
theorem k470 : flashAttention[470]? = some (add_s32 ⟨33⟩ (.reg ⟨326⟩) 73728) := rfl
theorem r470 (r : Reach c a s) (h : 470 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨33⟩ = u470 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 470) (hi := 1863) (Instr.wr32 ⟨33⟩) (fun w => (w l).r32 ⟨33⟩ = u470 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k470] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u470, r465 ht (by decide) l] <;> rfl
theorem k471 : flashAttention[471]? = some (add_s32 ⟨34⟩ (.reg ⟨326⟩) 73856) := rfl
theorem r471 (r : Reach c a s) (h : 471 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨34⟩ = u471 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 471) (hi := 1863) (Instr.wr32 ⟨34⟩) (fun w => (w l).r32 ⟨34⟩ = u471 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k471] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u471, r465 ht (by decide) l] <;> rfl
theorem k472 : flashAttention[472]? = some (add_s32 ⟨35⟩ (.reg ⟨326⟩) 77824) := rfl
theorem r472 (r : Reach c a s) (h : 472 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨35⟩ = u472 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 472) (hi := 1863) (Instr.wr32 ⟨35⟩) (fun w => (w l).r32 ⟨35⟩ = u472 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k472] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u472, r465 ht (by decide) l] <;> rfl
theorem k473 : flashAttention[473]? = some (add_s32 ⟨36⟩ (.reg ⟨326⟩) 77952) := rfl
theorem r473 (r : Reach c a s) (h : 473 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨36⟩ = u473 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 473) (hi := 1863) (Instr.wr32 ⟨36⟩) (fun w => (w l).r32 ⟨36⟩ = u473 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k473] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u473, r465 ht (by decide) l] <;> rfl
theorem k474 : flashAttention[474]? = some (xor_b32 ⟨327⟩ (.reg ⟨323⟩) 64) := rfl
theorem r474 (r : Reach c a s) (h : 474 < a ∧ a ≤ 475) (l : Fin 32) :
    (s.warp l).r32 ⟨327⟩ = u474 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 474) (hi := 475) (Instr.wr32 ⟨327⟩) (fun w => (w l).r32 ⟨327⟩ = u474 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k474] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u474, r454 ht (by decide) l] <;> rfl
theorem k475 : flashAttention[475]? = some (add_s32 ⟨328⟩ (.reg ⟨220⟩) (.reg ⟨327⟩)) := rfl
theorem r475 (r : Reach c a s) (h : 475 < a ∧ a ≤ 483) (l : Fin 32) :
    (s.warp l).r32 ⟨328⟩ = u475 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 475) (hi := 483) (Instr.wr32 ⟨328⟩) (fun w => (w l).r32 ⟨328⟩ = u475 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k475] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u475, r474 ht (by decide) l, r156 ht (by decide) l] <;> rfl
theorem k476 : flashAttention[476]? = some (add_s32 ⟨37⟩ (.reg ⟨328⟩) 65536) := rfl
theorem r476 (r : Reach c a s) (h : 476 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨37⟩ = u476 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 476) (hi := 1863) (Instr.wr32 ⟨37⟩) (fun w => (w l).r32 ⟨37⟩ = u476 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k476] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u476, r475 ht (by decide) l] <;> rfl
theorem k477 : flashAttention[477]? = some (add_s32 ⟨38⟩ (.reg ⟨328⟩) 65664) := rfl
theorem r477 (r : Reach c a s) (h : 477 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨38⟩ = u477 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 477) (hi := 1863) (Instr.wr32 ⟨38⟩) (fun w => (w l).r32 ⟨38⟩ = u477 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k477] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u477, r475 ht (by decide) l] <;> rfl
theorem k478 : flashAttention[478]? = some (add_s32 ⟨39⟩ (.reg ⟨328⟩) 69632) := rfl
theorem r478 (r : Reach c a s) (h : 478 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨39⟩ = u478 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 478) (hi := 1863) (Instr.wr32 ⟨39⟩) (fun w => (w l).r32 ⟨39⟩ = u478 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k478] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u478, r475 ht (by decide) l] <;> rfl
theorem k479 : flashAttention[479]? = some (add_s32 ⟨40⟩ (.reg ⟨328⟩) 69760) := rfl
theorem r479 (r : Reach c a s) (h : 479 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨40⟩ = u479 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 479) (hi := 1863) (Instr.wr32 ⟨40⟩) (fun w => (w l).r32 ⟨40⟩ = u479 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k479] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u479, r475 ht (by decide) l] <;> rfl
theorem k480 : flashAttention[480]? = some (add_s32 ⟨41⟩ (.reg ⟨328⟩) 73728) := rfl
theorem r480 (r : Reach c a s) (h : 480 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨41⟩ = u480 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 480) (hi := 1863) (Instr.wr32 ⟨41⟩) (fun w => (w l).r32 ⟨41⟩ = u480 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k480] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u480, r475 ht (by decide) l] <;> rfl
theorem k481 : flashAttention[481]? = some (add_s32 ⟨42⟩ (.reg ⟨328⟩) 73856) := rfl
theorem r481 (r : Reach c a s) (h : 481 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨42⟩ = u481 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 481) (hi := 1863) (Instr.wr32 ⟨42⟩) (fun w => (w l).r32 ⟨42⟩ = u481 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k481] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u481, r475 ht (by decide) l] <;> rfl
theorem k482 : flashAttention[482]? = some (add_s32 ⟨43⟩ (.reg ⟨328⟩) 77824) := rfl
theorem r482 (r : Reach c a s) (h : 482 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨43⟩ = u482 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 482) (hi := 1863) (Instr.wr32 ⟨43⟩) (fun w => (w l).r32 ⟨43⟩ = u482 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k482] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u482, r475 ht (by decide) l] <;> rfl
theorem k483 : flashAttention[483]? = some (add_s32 ⟨44⟩ (.reg ⟨328⟩) 77952) := rfl
theorem r483 (r : Reach c a s) (h : 483 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨44⟩ = u483 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 483) (hi := 1863) (Instr.wr32 ⟨44⟩) (fun w => (w l).r32 ⟨44⟩ = u483 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k483] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u483, r475 ht (by decide) l] <;> rfl
theorem k484 : flashAttention[484]? = some (xor_b32 ⟨329⟩ (.reg ⟨323⟩) 96) := rfl
theorem r484 (r : Reach c a s) (h : 484 < a ∧ a ≤ 485) (l : Fin 32) :
    (s.warp l).r32 ⟨329⟩ = u484 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 484) (hi := 485) (Instr.wr32 ⟨329⟩) (fun w => (w l).r32 ⟨329⟩ = u484 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k484] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u484, r454 ht (by decide) l] <;> rfl
theorem k485 : flashAttention[485]? = some (add_s32 ⟨330⟩ (.reg ⟨220⟩) (.reg ⟨329⟩)) := rfl
theorem r485 (r : Reach c a s) (h : 485 < a ∧ a ≤ 493) (l : Fin 32) :
    (s.warp l).r32 ⟨330⟩ = u485 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 485) (hi := 493) (Instr.wr32 ⟨330⟩) (fun w => (w l).r32 ⟨330⟩ = u485 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k485] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u485, r156 ht (by decide) l, r484 ht (by decide) l] <;> rfl
theorem k486 : flashAttention[486]? = some (add_s32 ⟨45⟩ (.reg ⟨330⟩) 65536) := rfl
theorem r486 (r : Reach c a s) (h : 486 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨45⟩ = u486 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 486) (hi := 1863) (Instr.wr32 ⟨45⟩) (fun w => (w l).r32 ⟨45⟩ = u486 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k486] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u486, r485 ht (by decide) l] <;> rfl
theorem k487 : flashAttention[487]? = some (add_s32 ⟨46⟩ (.reg ⟨330⟩) 65664) := rfl
theorem r487 (r : Reach c a s) (h : 487 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨46⟩ = u487 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 487) (hi := 1863) (Instr.wr32 ⟨46⟩) (fun w => (w l).r32 ⟨46⟩ = u487 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k487] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u487, r485 ht (by decide) l] <;> rfl
theorem k488 : flashAttention[488]? = some (add_s32 ⟨47⟩ (.reg ⟨330⟩) 69632) := rfl
theorem r488 (r : Reach c a s) (h : 488 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨47⟩ = u488 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 488) (hi := 1863) (Instr.wr32 ⟨47⟩) (fun w => (w l).r32 ⟨47⟩ = u488 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k488] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u488, r485 ht (by decide) l] <;> rfl
theorem k489 : flashAttention[489]? = some (add_s32 ⟨48⟩ (.reg ⟨330⟩) 69760) := rfl
theorem r489 (r : Reach c a s) (h : 489 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨48⟩ = u489 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 489) (hi := 1863) (Instr.wr32 ⟨48⟩) (fun w => (w l).r32 ⟨48⟩ = u489 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k489] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u489, r485 ht (by decide) l] <;> rfl
theorem k490 : flashAttention[490]? = some (add_s32 ⟨49⟩ (.reg ⟨330⟩) 73728) := rfl
theorem r490 (r : Reach c a s) (h : 490 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨49⟩ = u490 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 490) (hi := 1863) (Instr.wr32 ⟨49⟩) (fun w => (w l).r32 ⟨49⟩ = u490 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k490] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u490, r485 ht (by decide) l] <;> rfl
theorem k491 : flashAttention[491]? = some (add_s32 ⟨50⟩ (.reg ⟨330⟩) 73856) := rfl
theorem r491 (r : Reach c a s) (h : 491 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨50⟩ = u491 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 491) (hi := 1863) (Instr.wr32 ⟨50⟩) (fun w => (w l).r32 ⟨50⟩ = u491 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k491] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u491, r485 ht (by decide) l] <;> rfl
theorem k492 : flashAttention[492]? = some (add_s32 ⟨51⟩ (.reg ⟨330⟩) 77824) := rfl
theorem r492 (r : Reach c a s) (h : 492 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨51⟩ = u492 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 492) (hi := 1863) (Instr.wr32 ⟨51⟩) (fun w => (w l).r32 ⟨51⟩ = u492 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k492] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u492, r485 ht (by decide) l] <;> rfl
theorem k493 : flashAttention[493]? = some (add_s32 ⟨52⟩ (.reg ⟨330⟩) 77952) := rfl
theorem r493 (r : Reach c a s) (h : 493 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨52⟩ = u493 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 493) (hi := 1863) (Instr.wr32 ⟨52⟩) (fun w => (w l).r32 ⟨52⟩ = u493 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k493] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u493, r485 ht (by decide) l] <;> rfl
theorem k494 : flashAttention[494]? = some (shl_b32 ⟨331⟩ (.reg ⟨315⟩) 4) := rfl
theorem r494 (r : Reach c a s) (h : 494 < a ∧ a ≤ 550) (l : Fin 32) :
    (s.warp l).r32 ⟨331⟩ = u494 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 494) (hi := 550) (Instr.wr32 ⟨331⟩) (fun w => (w l).r32 ⟨331⟩ = u494 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k494] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u494, r444 ht (by decide) l] <;> rfl
theorem k495 : flashAttention[495]? = some (bfe_s32 ⟨332⟩ (.reg ⟨3⟩) 2 1) := rfl
theorem r495 (r : Reach c a s) (h : 495 < a ∧ a ≤ 549) (l : Fin 32) :
    (s.warp l).r32 ⟨332⟩ = u495 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 495) (hi := 549) (Instr.wr32 ⟨332⟩) (fun w => (w l).r32 ⟨332⟩ = u495 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k495] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u495, r32 ht (by decide) l] <;> rfl
theorem k496 : flashAttention[496]? = some (and_b32 ⟨333⟩ (.reg ⟨3⟩) 4) := rfl
theorem r496 (r : Reach c a s) (h : 496 < a ∧ a ≤ 497) (l : Fin 32) :
    (s.warp l).r32 ⟨333⟩ = u496 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 496) (hi := 497) (Instr.wr32 ⟨333⟩) (fun w => (w l).r32 ⟨333⟩ = u496 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k496] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u496, r32 ht (by decide) l] <;> rfl
theorem k497 : flashAttention[497]? = some (shl_b32 ⟨334⟩ (.reg ⟨333⟩) 2) := rfl
theorem r497 (r : Reach c a s) (h : 497 < a ∧ a ≤ 499) (l : Fin 32) :
    (s.warp l).r32 ⟨334⟩ = u497 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 497) (hi := 499) (Instr.wr32 ⟨334⟩) (fun w => (w l).r32 ⟨334⟩ = u497 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k497] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u497, r496 ht (by decide) l] <;> rfl
theorem k498 : flashAttention[498]? = some (add_s32 ⟨335⟩ (.reg ⟨220⟩) (.reg ⟨331⟩)) := rfl
theorem r498 (r : Reach c a s) (h : 498 < a ∧ a ≤ 499) (l : Fin 32) :
    (s.warp l).r32 ⟨335⟩ = u498 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 498) (hi := 499) (Instr.wr32 ⟨335⟩) (fun w => (w l).r32 ⟨335⟩ = u498 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k498] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u498, r156 ht (by decide) l, r494 ht (by decide) l] <;> rfl
theorem k499 : flashAttention[499]? = some (add_s32 ⟨336⟩ (.reg ⟨335⟩) (.reg ⟨334⟩)) := rfl
theorem r499 (r : Reach c a s) (h : 499 < a ∧ a ≤ 503) (l : Fin 32) :
    (s.warp l).r32 ⟨336⟩ = u499 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 499) (hi := 503) (Instr.wr32 ⟨336⟩) (fun w => (w l).r32 ⟨336⟩ = u499 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k499] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u499, r497 ht (by decide) l, r498 ht (by decide) l] <;> rfl
theorem k500 : flashAttention[500]? = some (add_s32 ⟨53⟩ (.reg ⟨336⟩) (.reg ⟨312⟩)) := rfl
theorem r500 (r : Reach c a s) (h : 500 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨53⟩ = u500 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 500) (hi := 1863) (Instr.wr32 ⟨53⟩) (fun w => (w l).r32 ⟨53⟩ = u500 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k500] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u500, r441 ht (by decide) l, r499 ht (by decide) l] <;> rfl
theorem k501 : flashAttention[501]? = some (and_b32 ⟨337⟩ (.reg ⟨3⟩) 3) := rfl
theorem r501 (r : Reach c a s) (h : 501 < a ∧ a ≤ 548) (l : Fin 32) :
    (s.warp l).r32 ⟨337⟩ = u501 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 501) (hi := 548) (Instr.wr32 ⟨337⟩) (fun w => (w l).r32 ⟨337⟩ = u501 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k501] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u501, r32 ht (by decide) l] <;> rfl
theorem k502 : flashAttention[502]? = some (shl_b32 ⟨338⟩ (.reg ⟨337⟩) 5) := rfl
theorem r502 (r : Reach c a s) (h : 502 < a ∧ a ≤ 551) (l : Fin 32) :
    (s.warp l).r32 ⟨338⟩ = u502 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 502) (hi := 551) (Instr.wr32 ⟨338⟩) (fun w => (w l).r32 ⟨338⟩ = u502 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k502] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u502, r501 ht (by decide) l] <;> rfl
theorem k503 : flashAttention[503]? = some (add_s32 ⟨54⟩ (.reg ⟨336⟩) (.reg ⟨338⟩)) := rfl
theorem r503 (r : Reach c a s) (h : 503 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨54⟩ = u503 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 503) (hi := 1863) (Instr.wr32 ⟨54⟩) (fun w => (w l).r32 ⟨54⟩ = u503 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k503] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u503, r499 ht (by decide) l, r502 ht (by decide) l] <;> rfl
theorem k504 : flashAttention[504]? = some (shl_b32 ⟨339⟩ (.reg ⟨3⟩) 5) := rfl
theorem r504 (r : Reach c a s) (h : 504 < a ∧ a ≤ 505) (l : Fin 32) :
    (s.warp l).r32 ⟨339⟩ = u504 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 504) (hi := 505) (Instr.wr32 ⟨339⟩) (fun w => (w l).r32 ⟨339⟩ = u504 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k504] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u504, r32 ht (by decide) l] <;> rfl
theorem k505 : flashAttention[505]? = some (and_b32 ⟨340⟩ (.reg ⟨339⟩) 896) := rfl
theorem r505 (r : Reach c a s) (h : 505 < a ∧ a ≤ 509) (l : Fin 32) :
    (s.warp l).r32 ⟨340⟩ = u505 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 505) (hi := 509) (Instr.wr32 ⟨340⟩) (fun w => (w l).r32 ⟨340⟩ = u505 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k505] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u505, r504 ht (by decide) l] <;> rfl
theorem k506 : flashAttention[506]? = some (and_b32 ⟨341⟩ (.reg ⟨3⟩) 31) := rfl
theorem r506 (r : Reach c a s) (h : 506 < a ∧ a ≤ 540) (l : Fin 32) :
    (s.warp l).r32 ⟨341⟩ = u506 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 506) (hi := 540) (Instr.wr32 ⟨341⟩) (fun w => (w l).r32 ⟨341⟩ = u506 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k506] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u506, r32 ht (by decide) l] <;> rfl
theorem k507 : flashAttention[507]? = some (shl_b32 ⟨342⟩ (.reg ⟨341⟩) 2) := rfl
theorem r507 (r : Reach c a s) (h : 507 < a ∧ a ≤ 509) (l : Fin 32) :
    (s.warp l).r32 ⟨342⟩ = u507 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 507) (hi := 509) (Instr.wr32 ⟨342⟩) (fun w => (w l).r32 ⟨342⟩ = u507 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k507] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u507, r506 ht (by decide) l] <;> rfl
theorem k508 : flashAttention[508]? = some (shr_u32 ⟨343⟩ (.reg ⟨312⟩) 1) := rfl
theorem r508 (r : Reach c a s) (h : 508 < a ∧ a ≤ 552) (l : Fin 32) :
    (s.warp l).r32 ⟨343⟩ = u508 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 508) (hi := 552) (Instr.wr32 ⟨343⟩) (fun w => (w l).r32 ⟨343⟩ = u508 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k508] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u508, r441 ht (by decide) l] <;> rfl
theorem k509 : flashAttention[509]? = some (or_b32 ⟨344⟩ (.reg ⟨340⟩) (.reg ⟨342⟩)) := rfl
theorem r509 (r : Reach c a s) (h : 509 < a ∧ a ≤ 510) (l : Fin 32) :
    (s.warp l).r32 ⟨344⟩ = u509 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 509) (hi := 510) (Instr.wr32 ⟨344⟩) (fun w => (w l).r32 ⟨344⟩ = u509 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k509] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u509, r505 ht (by decide) l, r507 ht (by decide) l] <;> rfl
theorem k510 : flashAttention[510]? = some (xor_b32 ⟨345⟩ (.reg ⟨344⟩) (.reg ⟨343⟩)) := rfl
theorem r510 (r : Reach c a s) (h : 510 < a ∧ a ≤ 512) (l : Fin 32) :
    (s.warp l).r32 ⟨345⟩ = u510 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 510) (hi := 512) (Instr.wr32 ⟨345⟩) (fun w => (w l).r32 ⟨345⟩ = u510 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k510] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u510, r508 ht (by decide) l, r509 ht (by decide) l] <;> rfl
theorem k511 : flashAttention[511]? = some (add_s32 ⟨55⟩ (.reg ⟨220⟩) (.reg ⟨345⟩)) := rfl
theorem r511 (r : Reach c a s) (h : 511 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨55⟩ = u511 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 511) (hi := 1863) (Instr.wr32 ⟨55⟩) (fun w => (w l).r32 ⟨55⟩ = u511 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k511] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u511, r156 ht (by decide) l, r510 ht (by decide) l] <;> rfl
theorem k512 : flashAttention[512]? = some (xor_b32 ⟨346⟩ (.reg ⟨345⟩) 64) := rfl
theorem r512 (r : Reach c a s) (h : 512 < a ∧ a ≤ 513) (l : Fin 32) :
    (s.warp l).r32 ⟨346⟩ = u512 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 512) (hi := 513) (Instr.wr32 ⟨346⟩) (fun w => (w l).r32 ⟨346⟩ = u512 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k512] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u512, r510 ht (by decide) l] <;> rfl
theorem k513 : flashAttention[513]? = some (add_s32 ⟨56⟩ (.reg ⟨220⟩) (.reg ⟨346⟩)) := rfl
theorem r513 (r : Reach c a s) (h : 513 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨56⟩ = u513 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 513) (hi := 1863) (Instr.wr32 ⟨56⟩) (fun w => (w l).r32 ⟨56⟩ = u513 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k513] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u513, r512 ht (by decide) l, r156 ht (by decide) l] <;> rfl
theorem k514 : flashAttention[514]? = some (shl_b32 ⟨347⟩ (.reg ⟨12⟩) 7) := rfl
theorem r514 (r : Reach c a s) (h : 514 < a ∧ a ≤ 515) (l : Fin 32) :
    (s.warp l).r32 ⟨347⟩ = u514 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 514) (hi := 515) (Instr.wr32 ⟨347⟩) (fun w => (w l).r32 ⟨347⟩ = u514 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k514] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u514, r55 ht (by decide) l] <;> rfl
theorem k515 : flashAttention[515]? = some (or_b32 ⟨348⟩ (.reg ⟨347⟩) (.reg ⟨314⟩)) := rfl
theorem r515 (r : Reach c a s) (h : 515 < a ∧ a ≤ 516) (l : Fin 32) :
    (s.warp l).r32 ⟨348⟩ = u515 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 515) (hi := 516) (Instr.wr32 ⟨348⟩) (fun w => (w l).r32 ⟨348⟩ = u515 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k515] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u515, r514 ht (by decide) l, r443 ht (by decide) l] <;> rfl
theorem k516 : flashAttention[516]? = some (xor_b32 ⟨349⟩ (.reg ⟨348⟩) (.reg ⟨321⟩)) := rfl
theorem r516 (r : Reach c a s) (h : 516 < a ∧ a ≤ 534) (l : Fin 32) :
    (s.warp l).r32 ⟨349⟩ = u516 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 516) (hi := 534) (Instr.wr32 ⟨349⟩) (fun w => (w l).r32 ⟨349⟩ = u516 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k516] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u516, r515 ht (by decide) l, r452 ht (by decide) l] <;> rfl
theorem k517 : flashAttention[517]? = some (add_s32 ⟨350⟩ (.reg ⟨220⟩) (.reg ⟨349⟩)) := rfl
theorem r517 (r : Reach c a s) (h : 517 < a ∧ a ≤ 521) (l : Fin 32) :
    (s.warp l).r32 ⟨350⟩ = u517 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 517) (hi := 521) (Instr.wr32 ⟨350⟩) (fun w => (w l).r32 ⟨350⟩ = u517 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k517] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u517, r156 ht (by decide) l, r516 ht (by decide) l] <;> rfl
theorem k518 : flashAttention[518]? = some (add_s32 ⟨57⟩ (.reg ⟨350⟩) 65536) := rfl
theorem r518 (r : Reach c a s) (h : 518 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨57⟩ = u518 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 518) (hi := 1863) (Instr.wr32 ⟨57⟩) (fun w => (w l).r32 ⟨57⟩ = u518 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k518] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u518, r517 ht (by decide) l] <;> rfl
theorem k519 : flashAttention[519]? = some (add_s32 ⟨58⟩ (.reg ⟨350⟩) 67584) := rfl
theorem r519 (r : Reach c a s) (h : 519 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨58⟩ = u519 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 519) (hi := 1863) (Instr.wr32 ⟨58⟩) (fun w => (w l).r32 ⟨58⟩ = u519 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k519] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u519, r517 ht (by decide) l] <;> rfl
theorem k520 : flashAttention[520]? = some (add_s32 ⟨59⟩ (.reg ⟨350⟩) 69632) := rfl
theorem r520 (r : Reach c a s) (h : 520 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨59⟩ = u520 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 520) (hi := 1863) (Instr.wr32 ⟨59⟩) (fun w => (w l).r32 ⟨59⟩ = u520 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k520] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u520, r517 ht (by decide) l] <;> rfl
theorem k521 : flashAttention[521]? = some (add_s32 ⟨60⟩ (.reg ⟨350⟩) 71680) := rfl
theorem r521 (r : Reach c a s) (h : 521 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨60⟩ = u521 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 521) (hi := 1863) (Instr.wr32 ⟨60⟩) (fun w => (w l).r32 ⟨60⟩ = u521 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k521] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u521, r517 ht (by decide) l] <;> rfl
theorem k522 : flashAttention[522]? = some (xor_b32 ⟨351⟩ (.reg ⟨349⟩) 32) := rfl
theorem r522 (r : Reach c a s) (h : 522 < a ∧ a ≤ 523) (l : Fin 32) :
    (s.warp l).r32 ⟨351⟩ = u522 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 522) (hi := 523) (Instr.wr32 ⟨351⟩) (fun w => (w l).r32 ⟨351⟩ = u522 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k522] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u522, r516 ht (by decide) l] <;> rfl
theorem k523 : flashAttention[523]? = some (add_s32 ⟨352⟩ (.reg ⟨220⟩) (.reg ⟨351⟩)) := rfl
theorem r523 (r : Reach c a s) (h : 523 < a ∧ a ≤ 527) (l : Fin 32) :
    (s.warp l).r32 ⟨352⟩ = u523 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 523) (hi := 527) (Instr.wr32 ⟨352⟩) (fun w => (w l).r32 ⟨352⟩ = u523 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k523] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u523, r522 ht (by decide) l, r156 ht (by decide) l] <;> rfl
theorem k524 : flashAttention[524]? = some (add_s32 ⟨61⟩ (.reg ⟨352⟩) 65536) := rfl
theorem r524 (r : Reach c a s) (h : 524 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨61⟩ = u524 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 524) (hi := 1863) (Instr.wr32 ⟨61⟩) (fun w => (w l).r32 ⟨61⟩ = u524 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k524] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u524, r523 ht (by decide) l] <;> rfl
theorem k525 : flashAttention[525]? = some (add_s32 ⟨62⟩ (.reg ⟨352⟩) 67584) := rfl
theorem r525 (r : Reach c a s) (h : 525 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨62⟩ = u525 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 525) (hi := 1863) (Instr.wr32 ⟨62⟩) (fun w => (w l).r32 ⟨62⟩ = u525 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k525] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u525, r523 ht (by decide) l] <;> rfl
theorem k526 : flashAttention[526]? = some (add_s32 ⟨63⟩ (.reg ⟨352⟩) 69632) := rfl
theorem r526 (r : Reach c a s) (h : 526 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨63⟩ = u526 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 526) (hi := 1863) (Instr.wr32 ⟨63⟩) (fun w => (w l).r32 ⟨63⟩ = u526 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k526] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u526, r523 ht (by decide) l] <;> rfl
theorem k527 : flashAttention[527]? = some (add_s32 ⟨64⟩ (.reg ⟨352⟩) 71680) := rfl
theorem r527 (r : Reach c a s) (h : 527 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨64⟩ = u527 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 527) (hi := 1863) (Instr.wr32 ⟨64⟩) (fun w => (w l).r32 ⟨64⟩ = u527 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k527] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u527, r523 ht (by decide) l] <;> rfl
theorem k528 : flashAttention[528]? = some (xor_b32 ⟨353⟩ (.reg ⟨349⟩) 64) := rfl
theorem r528 (r : Reach c a s) (h : 528 < a ∧ a ≤ 529) (l : Fin 32) :
    (s.warp l).r32 ⟨353⟩ = u528 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 528) (hi := 529) (Instr.wr32 ⟨353⟩) (fun w => (w l).r32 ⟨353⟩ = u528 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k528] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u528, r516 ht (by decide) l] <;> rfl
theorem k529 : flashAttention[529]? = some (add_s32 ⟨354⟩ (.reg ⟨220⟩) (.reg ⟨353⟩)) := rfl
theorem r529 (r : Reach c a s) (h : 529 < a ∧ a ≤ 533) (l : Fin 32) :
    (s.warp l).r32 ⟨354⟩ = u529 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 529) (hi := 533) (Instr.wr32 ⟨354⟩) (fun w => (w l).r32 ⟨354⟩ = u529 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k529] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u529, r528 ht (by decide) l, r156 ht (by decide) l] <;> rfl
theorem k530 : flashAttention[530]? = some (add_s32 ⟨65⟩ (.reg ⟨354⟩) 65536) := rfl
theorem r530 (r : Reach c a s) (h : 530 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨65⟩ = u530 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 530) (hi := 1863) (Instr.wr32 ⟨65⟩) (fun w => (w l).r32 ⟨65⟩ = u530 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k530] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u530, r529 ht (by decide) l] <;> rfl
theorem k531 : flashAttention[531]? = some (add_s32 ⟨66⟩ (.reg ⟨354⟩) 67584) := rfl
theorem r531 (r : Reach c a s) (h : 531 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨66⟩ = u531 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 531) (hi := 1863) (Instr.wr32 ⟨66⟩) (fun w => (w l).r32 ⟨66⟩ = u531 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k531] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u531, r529 ht (by decide) l] <;> rfl
theorem k532 : flashAttention[532]? = some (add_s32 ⟨67⟩ (.reg ⟨354⟩) 69632) := rfl
theorem r532 (r : Reach c a s) (h : 532 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨67⟩ = u532 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 532) (hi := 1863) (Instr.wr32 ⟨67⟩) (fun w => (w l).r32 ⟨67⟩ = u532 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k532] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u532, r529 ht (by decide) l] <;> rfl
theorem k533 : flashAttention[533]? = some (add_s32 ⟨68⟩ (.reg ⟨354⟩) 71680) := rfl
theorem r533 (r : Reach c a s) (h : 533 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨68⟩ = u533 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 533) (hi := 1863) (Instr.wr32 ⟨68⟩) (fun w => (w l).r32 ⟨68⟩ = u533 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k533] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u533, r529 ht (by decide) l] <;> rfl
theorem k534 : flashAttention[534]? = some (xor_b32 ⟨355⟩ (.reg ⟨349⟩) 96) := rfl
theorem r534 (r : Reach c a s) (h : 534 < a ∧ a ≤ 535) (l : Fin 32) :
    (s.warp l).r32 ⟨355⟩ = u534 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 534) (hi := 535) (Instr.wr32 ⟨355⟩) (fun w => (w l).r32 ⟨355⟩ = u534 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k534] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u534, r516 ht (by decide) l] <;> rfl
theorem k535 : flashAttention[535]? = some (add_s32 ⟨356⟩ (.reg ⟨220⟩) (.reg ⟨355⟩)) := rfl
theorem r535 (r : Reach c a s) (h : 535 < a ∧ a ≤ 539) (l : Fin 32) :
    (s.warp l).r32 ⟨356⟩ = u535 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 535) (hi := 539) (Instr.wr32 ⟨356⟩) (fun w => (w l).r32 ⟨356⟩ = u535 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k535] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u535, r156 ht (by decide) l, r534 ht (by decide) l] <;> rfl
theorem k536 : flashAttention[536]? = some (add_s32 ⟨69⟩ (.reg ⟨356⟩) 65536) := rfl
theorem r536 (r : Reach c a s) (h : 536 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨69⟩ = u536 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 536) (hi := 1863) (Instr.wr32 ⟨69⟩) (fun w => (w l).r32 ⟨69⟩ = u536 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k536] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u536, r535 ht (by decide) l] <;> rfl
theorem k537 : flashAttention[537]? = some (add_s32 ⟨70⟩ (.reg ⟨356⟩) 67584) := rfl
theorem r537 (r : Reach c a s) (h : 537 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨70⟩ = u537 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 537) (hi := 1863) (Instr.wr32 ⟨70⟩) (fun w => (w l).r32 ⟨70⟩ = u537 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k537] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u537, r535 ht (by decide) l] <;> rfl
theorem k538 : flashAttention[538]? = some (add_s32 ⟨71⟩ (.reg ⟨356⟩) 69632) := rfl
theorem r538 (r : Reach c a s) (h : 538 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨71⟩ = u538 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 538) (hi := 1863) (Instr.wr32 ⟨71⟩) (fun w => (w l).r32 ⟨71⟩ = u538 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k538] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u538, r535 ht (by decide) l] <;> rfl

end FA
--- AGENT
