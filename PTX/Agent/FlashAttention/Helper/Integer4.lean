import Agent.FlashAttention.Helper.Integer3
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
theorem k539 : flashAttention[539]? = some (add_s32 ⟨72⟩ (.reg ⟨356⟩) 71680) := rfl
theorem r539 (r : Reach c a s) (h : 539 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨72⟩ = u539 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 539) (hi := 1863) (Instr.wr32 ⟨72⟩) (fun w => (w l).r32 ⟨72⟩ = u539 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k539] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u539, r535 ht (by decide) l] <;> rfl
theorem k540 : flashAttention[540]? = some (shl_b32 ⟨357⟩ (.reg ⟨341⟩) 8) := rfl
theorem r540 (r : Reach c a s) (h : 540 < a ∧ a ≤ 541) (l : Fin 32) :
    (s.warp l).r32 ⟨357⟩ = u540 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 540) (hi := 541) (Instr.wr32 ⟨357⟩) (fun w => (w l).r32 ⟨357⟩ = u540 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k540] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u540, r506 ht (by decide) l] <;> rfl
theorem k541 : flashAttention[541]? = some (or_b32 ⟨358⟩ (.reg ⟨357⟩) (.reg ⟨314⟩)) := rfl
theorem r541 (r : Reach c a s) (h : 541 < a ∧ a ≤ 542) (l : Fin 32) :
    (s.warp l).r32 ⟨358⟩ = u541 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 541) (hi := 542) (Instr.wr32 ⟨358⟩) (fun w => (w l).r32 ⟨358⟩ = u541 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k541] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u541, r443 ht (by decide) l, r540 ht (by decide) l] <;> rfl
theorem k542 : flashAttention[542]? = some (xor_b32 ⟨73⟩ (.reg ⟨358⟩) (.reg ⟨343⟩)) := rfl
theorem r542 (r : Reach c a s) (h : 542 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨73⟩ = u542 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 542) (hi := 1863) (Instr.wr32 ⟨73⟩) (fun w => (w l).r32 ⟨73⟩ = u542 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k542] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u542, r508 ht (by decide) l, r541 ht (by decide) l] <;> rfl
theorem k543 : flashAttention[543]? = some (xor_b32 ⟨74⟩ (.reg ⟨73⟩) 64) := rfl
theorem r543 (r : Reach c a s) (h : 543 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨74⟩ = u543 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 543) (hi := 1863) (Instr.wr32 ⟨74⟩) (fun w => (w l).r32 ⟨74⟩ = u543 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k543] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u543, r542 ht (by decide) l] <;> rfl
theorem k544 : flashAttention[544]? = some (shl_b64 ⟨56⟩ (.reg ⟨1⟩) 1) := rfl
theorem r544 (r : Reach c a s) (h : 544 < a ∧ a ≤ 545) (l : Fin 32) :
    (s.warp l).r64 ⟨56⟩ = u544 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 544) (hi := 545) (wr64 ⟨56⟩) (fun w => (w l).r64 ⟨56⟩ = u544 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k544] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u544, r274 ht (by decide) l] <;> rfl
theorem k545 : flashAttention[545]? = some (add_s64 ⟨57⟩ (.reg ⟨7⟩) (.reg ⟨56⟩)) := rfl
theorem r545 (r : Reach c a s) (h : 545 < a ∧ a ≤ 547) (l : Fin 32) :
    (s.warp l).r64 ⟨57⟩ = u545 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 545) (hi := 547) (wr64 ⟨57⟩) (fun w => (w l).r64 ⟨57⟩ = u545 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k545] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u545, r272 ht (by decide) l, r544 ht (by decide) l] <;> rfl
theorem k546 : flashAttention[546]? = some (shl_b64 ⟨58⟩ (.reg ⟨2⟩) 1) := rfl
theorem r546 (r : Reach c a s) (h : 546 < a ∧ a ≤ 547) (l : Fin 32) :
    (s.warp l).r64 ⟨58⟩ = u546 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 546) (hi := 547) (wr64 ⟨58⟩) (fun w => (w l).r64 ⟨58⟩ = u546 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k546] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u546, r275 ht (by decide) l] <;> rfl
theorem k547 : flashAttention[547]? = some (add_s64 ⟨6⟩ (.reg ⟨57⟩) (.reg ⟨58⟩)) := rfl
theorem r547 (r : Reach c a s) (h : 547 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r64 ⟨6⟩ = u547 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 547) (hi := 1863) (wr64 ⟨6⟩) (fun w => (w l).r64 ⟨6⟩ = u547 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k547] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u547, r545 ht (by decide) l, r546 ht (by decide) l] <;> rfl
theorem k548 : flashAttention[548]? = some (shl_b32 ⟨359⟩ (.reg ⟨337⟩) 11) := rfl
theorem r548 (r : Reach c a s) (h : 548 < a ∧ a ≤ 553) (l : Fin 32) :
    (s.warp l).r32 ⟨359⟩ = u548 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 548) (hi := 553) (Instr.wr32 ⟨359⟩) (fun w => (w l).r32 ⟨359⟩ = u548 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k548] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u548, r501 ht (by decide) l] <;> rfl
theorem k549 : flashAttention[549]? = some (and_b32 ⟨360⟩ (.reg ⟨332⟩) 1040) := rfl
theorem r549 (r : Reach c a s) (h : 549 < a ∧ a ≤ 550) (l : Fin 32) :
    (s.warp l).r32 ⟨360⟩ = u549 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 549) (hi := 550) (Instr.wr32 ⟨360⟩) (fun w => (w l).r32 ⟨360⟩ = u549 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k549] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u549, r495 ht (by decide) l] <;> rfl
theorem k550 : flashAttention[550]? = some (or_b32 ⟨361⟩ (.reg ⟨331⟩) (.reg ⟨360⟩)) := rfl
theorem r550 (r : Reach c a s) (h : 550 < a ∧ a ≤ 551) (l : Fin 32) :
    (s.warp l).r32 ⟨361⟩ = u550 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 550) (hi := 551) (Instr.wr32 ⟨361⟩) (fun w => (w l).r32 ⟨361⟩ = u550 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k550] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u550, r549 ht (by decide) l, r494 ht (by decide) l] <;> rfl
theorem k551 : flashAttention[551]? = some (or_b32 ⟨362⟩ (.reg ⟨361⟩) (.reg ⟨338⟩)) := rfl
theorem r551 (r : Reach c a s) (h : 551 < a ∧ a ≤ 552) (l : Fin 32) :
    (s.warp l).r32 ⟨362⟩ = u551 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 551) (hi := 552) (Instr.wr32 ⟨362⟩) (fun w => (w l).r32 ⟨362⟩ = u551 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k551] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u551, r550 ht (by decide) l, r502 ht (by decide) l] <;> rfl
theorem k552 : flashAttention[552]? = some (xor_b32 ⟨363⟩ (.reg ⟨362⟩) (.reg ⟨343⟩)) := rfl
theorem r552 (r : Reach c a s) (h : 552 < a ∧ a ≤ 553) (l : Fin 32) :
    (s.warp l).r32 ⟨363⟩ = u552 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 552) (hi := 553) (Instr.wr32 ⟨363⟩) (fun w => (w l).r32 ⟨363⟩ = u552 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k552] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u552, r508 ht (by decide) l, r551 ht (by decide) l] <;> rfl
theorem k553 : flashAttention[553]? = some (or_b32 ⟨364⟩ (.reg ⟨363⟩) (.reg ⟨359⟩)) := rfl
theorem r553 (r : Reach c a s) (h : 553 < a ∧ a ≤ 555) (l : Fin 32) :
    (s.warp l).r32 ⟨364⟩ = u553 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 553) (hi := 555) (Instr.wr32 ⟨364⟩) (fun w => (w l).r32 ⟨364⟩ = u553 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k553] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u553, r552 ht (by decide) l, r548 ht (by decide) l] <;> rfl
theorem k554 : flashAttention[554]? = some (add_s32 ⟨75⟩ (.reg ⟨220⟩) (.reg ⟨364⟩)) := rfl
theorem r554 (r : Reach c a s) (h : 554 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨75⟩ = u554 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 554) (hi := 1863) (Instr.wr32 ⟨75⟩) (fun w => (w l).r32 ⟨75⟩ = u554 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k554] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u554, r553 ht (by decide) l, r156 ht (by decide) l] <;> rfl
theorem k555 : flashAttention[555]? = some (xor_b32 ⟨365⟩ (.reg ⟨364⟩) 64) := rfl
theorem r555 (r : Reach c a s) (h : 555 < a ∧ a ≤ 556) (l : Fin 32) :
    (s.warp l).r32 ⟨365⟩ = u555 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 555) (hi := 556) (Instr.wr32 ⟨365⟩) (fun w => (w l).r32 ⟨365⟩ = u555 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k555] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u555, r553 ht (by decide) l] <;> rfl
theorem k556 : flashAttention[556]? = some (add_s32 ⟨76⟩ (.reg ⟨220⟩) (.reg ⟨365⟩)) := rfl
theorem r556 (r : Reach c a s) (h : 556 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨76⟩ = u556 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 556) (hi := 1863) (Instr.wr32 ⟨76⟩) (fun w => (w l).r32 ⟨76⟩ = u556 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k556] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u556, r555 ht (by decide) l, r156 ht (by decide) l] <;> rfl
theorem k557 : flashAttention[557]? = some (shl_b32 ⟨366⟩ (.reg ⟨312⟩) 2) := rfl
theorem r557 (r : Reach c a s) (h : 557 < a ∧ a ≤ 561) (l : Fin 32) :
    (s.warp l).r32 ⟨366⟩ = u557 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 557) (hi := 561) (Instr.wr32 ⟨366⟩) (fun w => (w l).r32 ⟨366⟩ = u557 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k557] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u557, r441 ht (by decide) l] <;> rfl
theorem k558 : flashAttention[558]? = some (shl_b32 ⟨367⟩ (.reg ⟨3⟩) 6) := rfl
theorem r558 (r : Reach c a s) (h : 558 < a ∧ a ≤ 559) (l : Fin 32) :
    (s.warp l).r32 ⟨367⟩ = u558 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 558) (hi := 559) (Instr.wr32 ⟨367⟩) (fun w => (w l).r32 ⟨367⟩ = u558 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k558] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u558, r32 ht (by decide) l] <;> rfl
theorem k559 : flashAttention[559]? = some (and_b32 ⟨368⟩ (.reg ⟨367⟩) 512) := rfl
theorem r559 (r : Reach c a s) (h : 559 < a ∧ a ≤ 563) (l : Fin 32) :
    (s.warp l).r32 ⟨368⟩ = u559 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 559) (hi := 563) (Instr.wr32 ⟨368⟩) (fun w => (w l).r32 ⟨368⟩ = u559 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k559] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u559, r558 ht (by decide) l] <;> rfl
theorem k560 : flashAttention[560]? = some (and_b32 ⟨369⟩ (.reg ⟨320⟩) 1040) := rfl
theorem r560 (r : Reach c a s) (h : 560 < a ∧ a ≤ 562) (l : Fin 32) :
    (s.warp l).r32 ⟨369⟩ = u560 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 560) (hi := 562) (Instr.wr32 ⟨369⟩) (fun w => (w l).r32 ⟨369⟩ = u560 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k560] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u560, r451 ht (by decide) l] <;> rfl
theorem k561 : flashAttention[561]? = some (or_b32 ⟨370⟩ (.reg ⟨314⟩) (.reg ⟨366⟩)) := rfl
theorem r561 (r : Reach c a s) (h : 561 < a ∧ a ≤ 562) (l : Fin 32) :
    (s.warp l).r32 ⟨370⟩ = u561 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 561) (hi := 562) (Instr.wr32 ⟨370⟩) (fun w => (w l).r32 ⟨370⟩ = u561 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k561] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u561, r443 ht (by decide) l, r557 ht (by decide) l] <;> rfl
theorem k562 : flashAttention[562]? = some (xor_b32 ⟨371⟩ (.reg ⟨370⟩) (.reg ⟨369⟩)) := rfl
theorem r562 (r : Reach c a s) (h : 562 < a ∧ a ≤ 563) (l : Fin 32) :
    (s.warp l).r32 ⟨371⟩ = u562 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 562) (hi := 563) (Instr.wr32 ⟨371⟩) (fun w => (w l).r32 ⟨371⟩ = u562 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k562] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u562, r560 ht (by decide) l, r561 ht (by decide) l] <;> rfl
theorem k563 : flashAttention[563]? = some (or_b32 ⟨372⟩ (.reg ⟨371⟩) (.reg ⟨368⟩)) := rfl
theorem r563 (r : Reach c a s) (h : 563 < a ∧ a ≤ 569) (l : Fin 32) :
    (s.warp l).r32 ⟨372⟩ = u563 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 563) (hi := 569) (Instr.wr32 ⟨372⟩) (fun w => (w l).r32 ⟨372⟩ = u563 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k563] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u563, r562 ht (by decide) l, r559 ht (by decide) l] <;> rfl
theorem k564 : flashAttention[564]? = some (add_s32 ⟨77⟩ (.reg ⟨220⟩) (.reg ⟨372⟩)) := rfl
theorem r564 (r : Reach c a s) (h : 564 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨77⟩ = u564 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 564) (hi := 1863) (Instr.wr32 ⟨77⟩) (fun w => (w l).r32 ⟨77⟩ = u564 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k564] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u564, r563 ht (by decide) l, r156 ht (by decide) l] <;> rfl
theorem k565 : flashAttention[565]? = some (xor_b32 ⟨373⟩ (.reg ⟨372⟩) 32) := rfl
theorem r565 (r : Reach c a s) (h : 565 < a ∧ a ≤ 566) (l : Fin 32) :
    (s.warp l).r32 ⟨373⟩ = u565 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 565) (hi := 566) (Instr.wr32 ⟨373⟩) (fun w => (w l).r32 ⟨373⟩ = u565 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k565] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u565, r563 ht (by decide) l] <;> rfl
theorem k566 : flashAttention[566]? = some (add_s32 ⟨78⟩ (.reg ⟨220⟩) (.reg ⟨373⟩)) := rfl
theorem r566 (r : Reach c a s) (h : 566 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨78⟩ = u566 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 566) (hi := 1863) (Instr.wr32 ⟨78⟩) (fun w => (w l).r32 ⟨78⟩ = u566 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k566] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u566, r156 ht (by decide) l, r565 ht (by decide) l] <;> rfl
theorem k567 : flashAttention[567]? = some (xor_b32 ⟨374⟩ (.reg ⟨372⟩) 64) := rfl
theorem r567 (r : Reach c a s) (h : 567 < a ∧ a ≤ 568) (l : Fin 32) :
    (s.warp l).r32 ⟨374⟩ = u567 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 567) (hi := 568) (Instr.wr32 ⟨374⟩) (fun w => (w l).r32 ⟨374⟩ = u567 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k567] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u567, r563 ht (by decide) l] <;> rfl
theorem k568 : flashAttention[568]? = some (add_s32 ⟨79⟩ (.reg ⟨220⟩) (.reg ⟨374⟩)) := rfl
theorem r568 (r : Reach c a s) (h : 568 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨79⟩ = u568 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 568) (hi := 1863) (Instr.wr32 ⟨79⟩) (fun w => (w l).r32 ⟨79⟩ = u568 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k568] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u568, r156 ht (by decide) l, r567 ht (by decide) l] <;> rfl
theorem k569 : flashAttention[569]? = some (xor_b32 ⟨375⟩ (.reg ⟨372⟩) 96) := rfl
theorem r569 (r : Reach c a s) (h : 569 < a ∧ a ≤ 570) (l : Fin 32) :
    (s.warp l).r32 ⟨375⟩ = u569 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 569) (hi := 570) (Instr.wr32 ⟨375⟩) (fun w => (w l).r32 ⟨375⟩ = u569 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k569] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u569, r563 ht (by decide) l] <;> rfl
theorem k570 : flashAttention[570]? = some (add_s32 ⟨80⟩ (.reg ⟨220⟩) (.reg ⟨375⟩)) := rfl
theorem r570 (r : Reach c a s) (h : 570 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨80⟩ = u570 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 570) (hi := 1863) (Instr.wr32 ⟨80⟩) (fun w => (w l).r32 ⟨80⟩ = u570 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k570] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u570, r569 ht (by decide) l, r156 ht (by decide) l] <;> rfl
theorem k674 : flashAttention[674]? = some (rem_s32 ⟨1380⟩ (.reg ⟨1⟩) (.reg ⟨2⟩)) := rfl
theorem r674 (r : Reach c a s) (h : 674 < a ∧ a ≤ 899) (l : Fin 32) :
    (s.warp l).r32 ⟨1380⟩ = u674 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 674) (hi := 899) (Instr.wr32 ⟨1380⟩) (fun w => (w l).r32 ⟨1380⟩ = u674 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k674] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u674, r8 ht (by decide) l, r18 ht (by decide) l] <;> rfl
theorem k675 : flashAttention[675]? = some (shl_b32 ⟨408⟩ (.reg ⟨1380⟩) 6) := rfl
theorem r675 (r : Reach c a s) (h : 675 < a ∧ a ≤ 683) (l : Fin 32) :
    (s.warp l).r32 ⟨408⟩ = u675 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 675) (hi := 683) (Instr.wr32 ⟨408⟩) (fun w => (w l).r32 ⟨408⟩ = u675 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k675] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u675, r674 ht (by decide) l] <;> rfl
theorem k676 : flashAttention[676]? = some (or_b32 ⟨409⟩ (.reg ⟨408⟩) (.reg ⟨4⟩)) := rfl
theorem r676 (r : Reach c a s) (h : 676 < a ∧ a ≤ 684) (l : Fin 32) :
    (s.warp l).r32 ⟨409⟩ = u676 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 676) (hi := 684) (Instr.wr32 ⟨409⟩) (fun w => (w l).r32 ⟨409⟩ = u676 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k676] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u676, r34 ht (by decide) l, r675 ht (by decide) l] <;> rfl
theorem k677 : flashAttention[677]? = some (or_b32 ⟨410⟩ (.reg ⟨408⟩) (.reg ⟨5⟩)) := rfl
theorem r677 (r : Reach c a s) (h : 677 < a ∧ a ≤ 685) (l : Fin 32) :
    (s.warp l).r32 ⟨410⟩ = u677 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 677) (hi := 685) (Instr.wr32 ⟨410⟩) (fun w => (w l).r32 ⟨410⟩ = u677 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k677] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u677, r35 ht (by decide) l, r675 ht (by decide) l] <;> rfl
theorem k678 : flashAttention[678]? = some (or_b32 ⟨411⟩ (.reg ⟨408⟩) (.reg ⟨6⟩)) := rfl
theorem r678 (r : Reach c a s) (h : 678 < a ∧ a ≤ 686) (l : Fin 32) :
    (s.warp l).r32 ⟨411⟩ = u678 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 678) (hi := 686) (Instr.wr32 ⟨411⟩) (fun w => (w l).r32 ⟨411⟩ = u678 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k678] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u678, r675 ht (by decide) l, r36 ht (by decide) l] <;> rfl
theorem k679 : flashAttention[679]? = some (or_b32 ⟨412⟩ (.reg ⟨408⟩) (.reg ⟨7⟩)) := rfl
theorem r679 (r : Reach c a s) (h : 679 < a ∧ a ≤ 687) (l : Fin 32) :
    (s.warp l).r32 ⟨412⟩ = u679 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 679) (hi := 687) (Instr.wr32 ⟨412⟩) (fun w => (w l).r32 ⟨412⟩ = u679 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k679] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u679, r675 ht (by decide) l, r37 ht (by decide) l] <;> rfl
theorem k680 : flashAttention[680]? = some (or_b32 ⟨413⟩ (.reg ⟨408⟩) (.reg ⟨8⟩)) := rfl
theorem r680 (r : Reach c a s) (h : 680 < a ∧ a ≤ 688) (l : Fin 32) :
    (s.warp l).r32 ⟨413⟩ = u680 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 680) (hi := 688) (Instr.wr32 ⟨413⟩) (fun w => (w l).r32 ⟨413⟩ = u680 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k680] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u680, r675 ht (by decide) l, r38 ht (by decide) l] <;> rfl
theorem k681 : flashAttention[681]? = some (or_b32 ⟨414⟩ (.reg ⟨408⟩) (.reg ⟨9⟩)) := rfl
theorem r681 (r : Reach c a s) (h : 681 < a ∧ a ≤ 689) (l : Fin 32) :
    (s.warp l).r32 ⟨414⟩ = u681 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 681) (hi := 689) (Instr.wr32 ⟨414⟩) (fun w => (w l).r32 ⟨414⟩ = u681 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k681] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u681, r675 ht (by decide) l, r39 ht (by decide) l] <;> rfl
theorem k682 : flashAttention[682]? = some (or_b32 ⟨415⟩ (.reg ⟨408⟩) (.reg ⟨10⟩)) := rfl
theorem r682 (r : Reach c a s) (h : 682 < a ∧ a ≤ 690) (l : Fin 32) :
    (s.warp l).r32 ⟨415⟩ = u682 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 682) (hi := 690) (Instr.wr32 ⟨415⟩) (fun w => (w l).r32 ⟨415⟩ = u682 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k682] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u682, r40 ht (by decide) l, r675 ht (by decide) l] <;> rfl
theorem k683 : flashAttention[683]? = some (or_b32 ⟨416⟩ (.reg ⟨408⟩) (.reg ⟨11⟩)) := rfl
theorem r683 (r : Reach c a s) (h : 683 < a ∧ a ≤ 691) (l : Fin 32) :
    (s.warp l).r32 ⟨416⟩ = u683 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 683) (hi := 691) (Instr.wr32 ⟨416⟩) (fun w => (w l).r32 ⟨416⟩ = u683 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k683] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u683, r41 ht (by decide) l, r675 ht (by decide) l] <;> rfl
theorem k684 : flashAttention[684]? = some (mul_lo_s32 ⟨417⟩ (.reg ⟨409⟩) (.reg ⟨90⟩)) := rfl
theorem r684 (r : Reach c a s) (h : 684 < a ∧ a ≤ 692) (l : Fin 32) :
    (s.warp l).r32 ⟨417⟩ = u684 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 684) (hi := 692) (Instr.wr32 ⟨417⟩) (fun w => (w l).r32 ⟨417⟩ = u684 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k684] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u684, r2 ht (by decide) l, r676 ht (by decide) l] <;> rfl
theorem k685 : flashAttention[685]? = some (mul_lo_s32 ⟨418⟩ (.reg ⟨410⟩) (.reg ⟨90⟩)) := rfl
theorem r685 (r : Reach c a s) (h : 685 < a ∧ a ≤ 693) (l : Fin 32) :
    (s.warp l).r32 ⟨418⟩ = u685 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 685) (hi := 693) (Instr.wr32 ⟨418⟩) (fun w => (w l).r32 ⟨418⟩ = u685 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k685] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u685, r2 ht (by decide) l, r677 ht (by decide) l] <;> rfl
theorem k686 : flashAttention[686]? = some (mul_lo_s32 ⟨419⟩ (.reg ⟨411⟩) (.reg ⟨90⟩)) := rfl
theorem r686 (r : Reach c a s) (h : 686 < a ∧ a ≤ 694) (l : Fin 32) :
    (s.warp l).r32 ⟨419⟩ = u686 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 686) (hi := 694) (Instr.wr32 ⟨419⟩) (fun w => (w l).r32 ⟨419⟩ = u686 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k686] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u686, r2 ht (by decide) l, r678 ht (by decide) l] <;> rfl
theorem k687 : flashAttention[687]? = some (mul_lo_s32 ⟨420⟩ (.reg ⟨412⟩) (.reg ⟨90⟩)) := rfl
theorem r687 (r : Reach c a s) (h : 687 < a ∧ a ≤ 695) (l : Fin 32) :
    (s.warp l).r32 ⟨420⟩ = u687 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 687) (hi := 695) (Instr.wr32 ⟨420⟩) (fun w => (w l).r32 ⟨420⟩ = u687 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k687] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u687, r2 ht (by decide) l, r679 ht (by decide) l] <;> rfl
theorem k688 : flashAttention[688]? = some (mul_lo_s32 ⟨421⟩ (.reg ⟨413⟩) (.reg ⟨90⟩)) := rfl
theorem r688 (r : Reach c a s) (h : 688 < a ∧ a ≤ 696) (l : Fin 32) :
    (s.warp l).r32 ⟨421⟩ = u688 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 688) (hi := 696) (Instr.wr32 ⟨421⟩) (fun w => (w l).r32 ⟨421⟩ = u688 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k688] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u688, r680 ht (by decide) l, r2 ht (by decide) l] <;> rfl
theorem k689 : flashAttention[689]? = some (mul_lo_s32 ⟨422⟩ (.reg ⟨414⟩) (.reg ⟨90⟩)) := rfl
theorem r689 (r : Reach c a s) (h : 689 < a ∧ a ≤ 697) (l : Fin 32) :
    (s.warp l).r32 ⟨422⟩ = u689 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 689) (hi := 697) (Instr.wr32 ⟨422⟩) (fun w => (w l).r32 ⟨422⟩ = u689 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k689] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u689, r681 ht (by decide) l, r2 ht (by decide) l] <;> rfl
theorem k690 : flashAttention[690]? = some (mul_lo_s32 ⟨423⟩ (.reg ⟨415⟩) (.reg ⟨90⟩)) := rfl
theorem r690 (r : Reach c a s) (h : 690 < a ∧ a ≤ 698) (l : Fin 32) :
    (s.warp l).r32 ⟨423⟩ = u690 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 690) (hi := 698) (Instr.wr32 ⟨423⟩) (fun w => (w l).r32 ⟨423⟩ = u690 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k690] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u690, r682 ht (by decide) l, r2 ht (by decide) l] <;> rfl
theorem k691 : flashAttention[691]? = some (mul_lo_s32 ⟨424⟩ (.reg ⟨416⟩) (.reg ⟨90⟩)) := rfl
theorem r691 (r : Reach c a s) (h : 691 < a ∧ a ≤ 699) (l : Fin 32) :
    (s.warp l).r32 ⟨424⟩ = u691 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 691) (hi := 699) (Instr.wr32 ⟨424⟩) (fun w => (w l).r32 ⟨424⟩ = u691 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k691] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u691, r2 ht (by decide) l, r683 ht (by decide) l] <;> rfl
theorem k692 : flashAttention[692]? = some (mad_wide_s32 ⟨59⟩ (.reg ⟨417⟩) 2 (.reg ⟨3⟩)) := rfl
theorem r692 (r : Reach c a s) (h : 692 < a ∧ a ≤ 704) (l : Fin 32) :
    (s.warp l).r64 ⟨59⟩ = u692 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 692) (hi := 704) (wr64 ⟨59⟩) (fun w => (w l).r64 ⟨59⟩ = u692 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k692] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u692, r58 ht (by decide) l, r684 ht (by decide) l] <;> rfl
theorem k693 : flashAttention[693]? = some (mad_wide_s32 ⟨60⟩ (.reg ⟨418⟩) 2 (.reg ⟨3⟩)) := rfl
theorem r693 (r : Reach c a s) (h : 693 < a ∧ a ≤ 713) (l : Fin 32) :
    (s.warp l).r64 ⟨60⟩ = u693 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 693) (hi := 713) (wr64 ⟨60⟩) (fun w => (w l).r64 ⟨60⟩ = u693 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k693] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u693, r58 ht (by decide) l, r685 ht (by decide) l] <;> rfl
theorem k694 : flashAttention[694]? = some (mad_wide_s32 ⟨61⟩ (.reg ⟨419⟩) 2 (.reg ⟨3⟩)) := rfl
theorem r694 (r : Reach c a s) (h : 694 < a ∧ a ≤ 722) (l : Fin 32) :
    (s.warp l).r64 ⟨61⟩ = u694 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 694) (hi := 722) (wr64 ⟨61⟩) (fun w => (w l).r64 ⟨61⟩ = u694 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k694] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u694, r58 ht (by decide) l, r686 ht (by decide) l] <;> rfl
theorem k695 : flashAttention[695]? = some (mad_wide_s32 ⟨62⟩ (.reg ⟨420⟩) 2 (.reg ⟨3⟩)) := rfl
theorem r695 (r : Reach c a s) (h : 695 < a ∧ a ≤ 731) (l : Fin 32) :
    (s.warp l).r64 ⟨62⟩ = u695 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 695) (hi := 731) (wr64 ⟨62⟩) (fun w => (w l).r64 ⟨62⟩ = u695 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k695] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u695, r58 ht (by decide) l, r687 ht (by decide) l] <;> rfl
theorem k696 : flashAttention[696]? = some (mad_wide_s32 ⟨63⟩ (.reg ⟨421⟩) 2 (.reg ⟨3⟩)) := rfl
theorem r696 (r : Reach c a s) (h : 696 < a ∧ a ≤ 740) (l : Fin 32) :
    (s.warp l).r64 ⟨63⟩ = u696 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 696) (hi := 740) (wr64 ⟨63⟩) (fun w => (w l).r64 ⟨63⟩ = u696 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k696] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u696, r688 ht (by decide) l, r58 ht (by decide) l] <;> rfl
theorem k697 : flashAttention[697]? = some (mad_wide_s32 ⟨64⟩ (.reg ⟨422⟩) 2 (.reg ⟨3⟩)) := rfl
theorem r697 (r : Reach c a s) (h : 697 < a ∧ a ≤ 749) (l : Fin 32) :
    (s.warp l).r64 ⟨64⟩ = u697 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 697) (hi := 749) (wr64 ⟨64⟩) (fun w => (w l).r64 ⟨64⟩ = u697 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k697] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u697, r689 ht (by decide) l, r58 ht (by decide) l] <;> rfl
theorem k698 : flashAttention[698]? = some (mad_wide_s32 ⟨65⟩ (.reg ⟨423⟩) 2 (.reg ⟨3⟩)) := rfl
theorem r698 (r : Reach c a s) (h : 698 < a ∧ a ≤ 758) (l : Fin 32) :
    (s.warp l).r64 ⟨65⟩ = u698 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 698) (hi := 758) (wr64 ⟨65⟩) (fun w => (w l).r64 ⟨65⟩ = u698 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k698] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u698, r690 ht (by decide) l, r58 ht (by decide) l] <;> rfl
theorem k699 : flashAttention[699]? = some (mad_wide_s32 ⟨66⟩ (.reg ⟨424⟩) 2 (.reg ⟨3⟩)) := rfl
theorem r699 (r : Reach c a s) (h : 699 < a ∧ a ≤ 767) (l : Fin 32) :
    (s.warp l).r64 ⟨66⟩ = u699 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 699) (hi := 767) (wr64 ⟨66⟩) (fun w => (w l).r64 ⟨66⟩ = u699 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k699] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u699, r58 ht (by decide) l, r691 ht (by decide) l] <;> rfl

end FA
--- AGENT
