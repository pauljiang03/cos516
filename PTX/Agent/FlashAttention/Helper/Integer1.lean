import Agent.FlashAttention.Helper.Reach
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
theorem k0 : flashAttention[0]? = some (ld_param_b32 ⟨92⟩ 8) := rfl
theorem r0 (r : Reach c a s) (h : 0 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨92⟩ = u0 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 0) (hi := 1863) (Instr.wr32 ⟨92⟩) (fun w => (w l).r32 ⟨92⟩ = u0 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k0] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u0] <;> rfl
theorem k1 : flashAttention[1]? = some (ld_param_b32 ⟨91⟩ 7) := rfl
theorem r1 (r : Reach c a s) (h : 1 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨91⟩ = u1 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1) (hi := 1863) (Instr.wr32 ⟨91⟩) (fun w => (w l).r32 ⟨91⟩ = u1 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1] <;> rfl
theorem k2 : flashAttention[2]? = some (ld_param_b32 ⟨90⟩ 6) := rfl
theorem r2 (r : Reach c a s) (h : 2 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨90⟩ = u2 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 2) (hi := 1863) (Instr.wr32 ⟨90⟩) (fun w => (w l).r32 ⟨90⟩ = u2 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k2] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u2] <;> rfl
theorem k3 : flashAttention[3]? = some (ld_param_b64 ⟨48⟩ 0) := rfl
theorem r3 (r : Reach c a s) (h : 3 < a ∧ a ≤ 43) (l : Fin 32) :
    (s.warp l).r64 ⟨48⟩ = u3 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 3) (hi := 43) (wr64 ⟨48⟩) (fun w => (w l).r64 ⟨48⟩ = u3 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k3] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u3] <;> rfl
theorem k4 : flashAttention[4]? = some (ld_param_b64 ⟨49⟩ 1) := rfl
theorem r4 (r : Reach c a s) (h : 4 < a ∧ a ≤ 109) (l : Fin 32) :
    (s.warp l).r64 ⟨49⟩ = u4 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 4) (hi := 109) (wr64 ⟨49⟩) (fun w => (w l).r64 ⟨49⟩ = u4 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k4] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u4] <;> rfl
theorem k5 : flashAttention[5]? = some (mov_u32 ⟨159⟩ (.special .ctaidX)) := rfl
theorem r5 (r : Reach c a s) (h : 5 < a ∧ a ≤ 10) (l : Fin 32) :
    (s.warp l).r32 ⟨159⟩ = u5 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 5) (hi := 10) (Instr.wr32 ⟨159⟩) (fun w => (w l).r32 ⟨159⟩ = u5 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k5] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u5, (ht.env.2 l).2.1] <;> rfl
theorem k6 : flashAttention[6]? = some (ld_param_b64 ⟨50⟩ 2) := rfl
theorem r6 (r : Reach c a s) (h : 6 < a ∧ a ≤ 110) (l : Fin 32) :
    (s.warp l).r64 ⟨50⟩ = u6 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 6) (hi := 110) (wr64 ⟨50⟩) (fun w => (w l).r64 ⟨50⟩ = u6 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k6] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u6] <;> rfl
theorem k7 : flashAttention[7]? = some (mov_u32 ⟨160⟩ (.special .ctaidY)) := rfl
theorem r7 (r : Reach c a s) (h : 7 < a ∧ a ≤ 12) (l : Fin 32) :
    (s.warp l).r32 ⟨160⟩ = u7 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 7) (hi := 12) (Instr.wr32 ⟨160⟩) (fun w => (w l).r32 ⟨160⟩ = u7 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k7] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u7, (ht.env.2 l).2.2.1] <;> rfl
theorem k8 : flashAttention[8]? = some (mov_u32 ⟨1⟩ (.special .ctaidZ)) := rfl
theorem r8 (r : Reach c a s) (h : 8 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨1⟩ = u8 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 8) (hi := 1863) (Instr.wr32 ⟨1⟩) (fun w => (w l).r32 ⟨1⟩ = u8 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k8] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u8, (ht.env.2 l).2.2.2] <;> rfl
theorem k9 : flashAttention[9]? = some (ld_param_b32 ⟨161⟩ 4) := rfl
theorem r9 (r : Reach c a s) (h : 9 < a ∧ a ≤ 10) (l : Fin 32) :
    (s.warp l).r32 ⟨161⟩ = u9 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 9) (hi := 10) (Instr.wr32 ⟨161⟩) (fun w => (w l).r32 ⟨161⟩ = u9 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k9] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u9] <;> rfl
theorem k10 : flashAttention[10]? = some (mul_lo_s32 ⟨162⟩ (.reg ⟨161⟩) (.reg ⟨159⟩)) := rfl
theorem r10 (r : Reach c a s) (h : 10 < a ∧ a ≤ 12) (l : Fin 32) :
    (s.warp l).r32 ⟨162⟩ = u10 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 10) (hi := 12) (Instr.wr32 ⟨162⟩) (fun w => (w l).r32 ⟨162⟩ = u10 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k10] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u10, r9 ht (by decide) l, r5 ht (by decide) l] <;> rfl
theorem k11 : flashAttention[11]? = some (ld_param_b32 ⟨163⟩ 5) := rfl
theorem r11 (r : Reach c a s) (h : 11 < a ∧ a ≤ 12) (l : Fin 32) :
    (s.warp l).r32 ⟨163⟩ = u11 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 11) (hi := 12) (Instr.wr32 ⟨163⟩) (fun w => (w l).r32 ⟨163⟩ = u11 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k11] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u11] <;> rfl
theorem k12 : flashAttention[12]? = some (mad_lo_s32 ⟨164⟩ (.reg ⟨163⟩) (.reg ⟨160⟩) (.reg ⟨162⟩)) := rfl
theorem r12 (r : Reach c a s) (h : 12 < a ∧ a ≤ 274) (l : Fin 32) :
    (s.warp l).r32 ⟨164⟩ = u12 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 12) (hi := 274) (Instr.wr32 ⟨164⟩) (fun w => (w l).r32 ⟨164⟩ = u12 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k12] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u12, r10 ht (by decide) l, r11 ht (by decide) l, r7 ht (by decide) l] <;> rfl
theorem k32 : flashAttention[32]? = some (mov_u32 ⟨3⟩ (.special .tidX)) := rfl
theorem r32 (r : Reach c a s) (h : 32 < a ∧ a ≤ 558) (l : Fin 32) :
    (s.warp l).r32 ⟨3⟩ = u32 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 32) (hi := 558) (Instr.wr32 ⟨3⟩) (fun w => (w l).r32 ⟨3⟩ = u32 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k32] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u32, (ht.env.2 l).1] <;> rfl
theorem k33 : flashAttention[33]? = some (and_b32 ⟨183⟩ (.reg ⟨3⟩) 112) := rfl
theorem r33 (r : Reach c a s) (h : 33 < a ∧ a ≤ 155) (l : Fin 32) :
    (s.warp l).r32 ⟨183⟩ = u33 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 33) (hi := 155) (Instr.wr32 ⟨183⟩) (fun w => (w l).r32 ⟨183⟩ = u33 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k33] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u33, r32 ht (by decide) l] <;> rfl
theorem k34 : flashAttention[34]? = some (bfe_u32 ⟨4⟩ (.reg ⟨3⟩) 4 3) := rfl
theorem r34 (r : Reach c a s) (h : 34 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨4⟩ = u34 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 34) (hi := 1863) (Instr.wr32 ⟨4⟩) (fun w => (w l).r32 ⟨4⟩ = u34 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k34] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u34, r32 ht (by decide) l] <;> rfl
theorem k35 : flashAttention[35]? = some (or_b32 ⟨5⟩ (.reg ⟨4⟩) 8) := rfl
theorem r35 (r : Reach c a s) (h : 35 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨5⟩ = u35 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 35) (hi := 1863) (Instr.wr32 ⟨5⟩) (fun w => (w l).r32 ⟨5⟩ = u35 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k35] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u35, r34 ht (by decide) l] <;> rfl
theorem k36 : flashAttention[36]? = some (or_b32 ⟨6⟩ (.reg ⟨4⟩) 16) := rfl
theorem r36 (r : Reach c a s) (h : 36 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨6⟩ = u36 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 36) (hi := 1863) (Instr.wr32 ⟨6⟩) (fun w => (w l).r32 ⟨6⟩ = u36 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k36] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u36, r34 ht (by decide) l] <;> rfl
theorem k37 : flashAttention[37]? = some (or_b32 ⟨7⟩ (.reg ⟨4⟩) 24) := rfl
theorem r37 (r : Reach c a s) (h : 37 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨7⟩ = u37 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 37) (hi := 1863) (Instr.wr32 ⟨7⟩) (fun w => (w l).r32 ⟨7⟩ = u37 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k37] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u37, r34 ht (by decide) l] <;> rfl
theorem k38 : flashAttention[38]? = some (or_b32 ⟨8⟩ (.reg ⟨4⟩) 32) := rfl
theorem r38 (r : Reach c a s) (h : 38 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨8⟩ = u38 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 38) (hi := 1863) (Instr.wr32 ⟨8⟩) (fun w => (w l).r32 ⟨8⟩ = u38 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k38] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u38, r34 ht (by decide) l] <;> rfl
theorem k39 : flashAttention[39]? = some (or_b32 ⟨9⟩ (.reg ⟨4⟩) 40) := rfl
theorem r39 (r : Reach c a s) (h : 39 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨9⟩ = u39 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 39) (hi := 1863) (Instr.wr32 ⟨9⟩) (fun w => (w l).r32 ⟨9⟩ = u39 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k39] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u39, r34 ht (by decide) l] <;> rfl
theorem k40 : flashAttention[40]? = some (or_b32 ⟨10⟩ (.reg ⟨4⟩) 48) := rfl
theorem r40 (r : Reach c a s) (h : 40 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨10⟩ = u40 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 40) (hi := 1863) (Instr.wr32 ⟨10⟩) (fun w => (w l).r32 ⟨10⟩ = u40 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k40] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u40, r34 ht (by decide) l] <;> rfl
theorem k41 : flashAttention[41]? = some (or_b32 ⟨11⟩ (.reg ⟨4⟩) 56) := rfl
theorem r41 (r : Reach c a s) (h : 41 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨11⟩ = u41 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 41) (hi := 1863) (Instr.wr32 ⟨11⟩) (fun w => (w l).r32 ⟨11⟩ = u41 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k41] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u41, r34 ht (by decide) l] <;> rfl
theorem k42 : flashAttention[42]? = some (mul_wide_s32 ⟨51⟩ (.reg ⟨164⟩) 2) := rfl
theorem r42 (r : Reach c a s) (h : 42 < a ∧ a ≤ 110) (l : Fin 32) :
    (s.warp l).r64 ⟨51⟩ = u42 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 42) (hi := 110) (wr64 ⟨51⟩) (fun w => (w l).r64 ⟨51⟩ = u42 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k42] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u42, r12 ht (by decide) l] <;> rfl
theorem k43 : flashAttention[43]? = some (add_s64 ⟨52⟩ (.reg ⟨48⟩) (.reg ⟨51⟩)) := rfl
theorem r43 (r : Reach c a s) (h : 43 < a ∧ a ≤ 58) (l : Fin 32) :
    (s.warp l).r64 ⟨52⟩ = u43 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 43) (hi := 58) (wr64 ⟨52⟩) (fun w => (w l).r64 ⟨52⟩ = u43 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k43] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u43, r42 ht (by decide) l, r3 ht (by decide) l] <;> rfl
theorem k44 : flashAttention[44]? = some (mul_lo_s32 ⟨184⟩ (.reg ⟨90⟩) (.reg ⟨4⟩)) := rfl
theorem r44 (r : Reach c a s) (h : 44 < a ∧ a ≤ 59) (l : Fin 32) :
    (s.warp l).r32 ⟨184⟩ = u44 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 44) (hi := 59) (Instr.wr32 ⟨184⟩) (fun w => (w l).r32 ⟨184⟩ = u44 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k44] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u44, r2 ht (by decide) l, r34 ht (by decide) l] <;> rfl
theorem k45 : flashAttention[45]? = some (shl_b32 ⟨185⟩ (.reg ⟨90⟩) 3) := rfl
theorem r45 (r : Reach c a s) (h : 45 < a ∧ a ≤ 46) (l : Fin 32) :
    (s.warp l).r32 ⟨185⟩ = u45 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 45) (hi := 46) (Instr.wr32 ⟨185⟩) (fun w => (w l).r32 ⟨185⟩ = u45 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k45] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u45, r2 ht (by decide) l] <;> rfl
theorem k46 : flashAttention[46]? = some (add_s32 ⟨186⟩ (.reg ⟨184⟩) (.reg ⟨185⟩)) := rfl
theorem r46 (r : Reach c a s) (h : 46 < a ∧ a ≤ 60) (l : Fin 32) :
    (s.warp l).r32 ⟨186⟩ = u46 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 46) (hi := 60) (Instr.wr32 ⟨186⟩) (fun w => (w l).r32 ⟨186⟩ = u46 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k46] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u46, r44 ht (by decide) l, r45 ht (by decide) l] <;> rfl
theorem k47 : flashAttention[47]? = some (shl_b32 ⟨187⟩ (.reg ⟨90⟩) 4) := rfl
theorem r47 (r : Reach c a s) (h : 47 < a ∧ a ≤ 48) (l : Fin 32) :
    (s.warp l).r32 ⟨187⟩ = u47 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 47) (hi := 48) (Instr.wr32 ⟨187⟩) (fun w => (w l).r32 ⟨187⟩ = u47 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k47] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u47, r2 ht (by decide) l] <;> rfl
theorem k48 : flashAttention[48]? = some (add_s32 ⟨188⟩ (.reg ⟨184⟩) (.reg ⟨187⟩)) := rfl
theorem r48 (r : Reach c a s) (h : 48 < a ∧ a ≤ 61) (l : Fin 32) :
    (s.warp l).r32 ⟨188⟩ = u48 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 48) (hi := 61) (Instr.wr32 ⟨188⟩) (fun w => (w l).r32 ⟨188⟩ = u48 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k48] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u48, r44 ht (by decide) l, r47 ht (by decide) l] <;> rfl
theorem k49 : flashAttention[49]? = some (mad_lo_s32 ⟨189⟩ (.reg ⟨90⟩) 24 (.reg ⟨184⟩)) := rfl
theorem r49 (r : Reach c a s) (h : 49 < a ∧ a ≤ 62) (l : Fin 32) :
    (s.warp l).r32 ⟨189⟩ = u49 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 49) (hi := 62) (Instr.wr32 ⟨189⟩) (fun w => (w l).r32 ⟨189⟩ = u49 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k49] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u49, r2 ht (by decide) l, r44 ht (by decide) l] <;> rfl
theorem k50 : flashAttention[50]? = some (shl_b32 ⟨190⟩ (.reg ⟨90⟩) 5) := rfl
theorem r50 (r : Reach c a s) (h : 50 < a ∧ a ≤ 51) (l : Fin 32) :
    (s.warp l).r32 ⟨190⟩ = u50 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 50) (hi := 51) (Instr.wr32 ⟨190⟩) (fun w => (w l).r32 ⟨190⟩ = u50 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k50] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u50, r2 ht (by decide) l] <;> rfl
theorem k51 : flashAttention[51]? = some (add_s32 ⟨191⟩ (.reg ⟨184⟩) (.reg ⟨190⟩)) := rfl
theorem r51 (r : Reach c a s) (h : 51 < a ∧ a ≤ 63) (l : Fin 32) :
    (s.warp l).r32 ⟨191⟩ = u51 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 51) (hi := 63) (Instr.wr32 ⟨191⟩) (fun w => (w l).r32 ⟨191⟩ = u51 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k51] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u51, r50 ht (by decide) l, r44 ht (by decide) l] <;> rfl
theorem k52 : flashAttention[52]? = some (mad_lo_s32 ⟨192⟩ (.reg ⟨90⟩) 40 (.reg ⟨184⟩)) := rfl
theorem r52 (r : Reach c a s) (h : 52 < a ∧ a ≤ 64) (l : Fin 32) :
    (s.warp l).r32 ⟨192⟩ = u52 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 52) (hi := 64) (Instr.wr32 ⟨192⟩) (fun w => (w l).r32 ⟨192⟩ = u52 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k52] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u52, r2 ht (by decide) l, r44 ht (by decide) l] <;> rfl
theorem k53 : flashAttention[53]? = some (mad_lo_s32 ⟨193⟩ (.reg ⟨90⟩) 48 (.reg ⟨184⟩)) := rfl
theorem r53 (r : Reach c a s) (h : 53 < a ∧ a ≤ 65) (l : Fin 32) :
    (s.warp l).r32 ⟨193⟩ = u53 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 53) (hi := 65) (Instr.wr32 ⟨193⟩) (fun w => (w l).r32 ⟨193⟩ = u53 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k53] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u53, r2 ht (by decide) l, r44 ht (by decide) l] <;> rfl
theorem k54 : flashAttention[54]? = some (mad_lo_s32 ⟨194⟩ (.reg ⟨90⟩) 56 (.reg ⟨184⟩)) := rfl
theorem r54 (r : Reach c a s) (h : 54 < a ∧ a ≤ 66) (l : Fin 32) :
    (s.warp l).r32 ⟨194⟩ = u54 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 54) (hi := 66) (Instr.wr32 ⟨194⟩) (fun w => (w l).r32 ⟨194⟩ = u54 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k54] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u54, r2 ht (by decide) l, r44 ht (by decide) l] <;> rfl
theorem k55 : flashAttention[55]? = some (and_b32 ⟨12⟩ (.reg ⟨3⟩) 15) := rfl
theorem r55 (r : Reach c a s) (h : 55 < a ∧ a ≤ 514) (l : Fin 32) :
    (s.warp l).r32 ⟨12⟩ = u55 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 55) (hi := 514) (Instr.wr32 ⟨12⟩) (fun w => (w l).r32 ⟨12⟩ = u55 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k55] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u55, r32 ht (by decide) l] <;> rfl
theorem k56 : flashAttention[56]? = some (shl_b32 ⟨195⟩ (.reg ⟨12⟩) 3) := rfl
theorem r56 (r : Reach c a s) (h : 56 < a ∧ a ≤ 275) (l : Fin 32) :
    (s.warp l).r32 ⟨195⟩ = u56 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 56) (hi := 275) (Instr.wr32 ⟨195⟩) (fun w => (w l).r32 ⟨195⟩ = u56 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k56] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u56, r55 ht (by decide) l] <;> rfl
theorem k57 : flashAttention[57]? = some (mul_wide_u32 ⟨53⟩ (.reg ⟨195⟩) 2) := rfl
theorem r57 (r : Reach c a s) (h : 57 < a ∧ a ≤ 144) (l : Fin 32) :
    (s.warp l).r64 ⟨53⟩ = u57 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 57) (hi := 144) (wr64 ⟨53⟩) (fun w => (w l).r64 ⟨53⟩ = u57 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k57] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u57, r56 ht (by decide) l] <;> rfl
theorem k58 : flashAttention[58]? = some (add_s64 ⟨3⟩ (.reg ⟨52⟩) (.reg ⟨53⟩)) := rfl
theorem r58 (r : Reach c a s) (h : 58 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r64 ⟨3⟩ = u58 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 58) (hi := 1863) (wr64 ⟨3⟩) (fun w => (w l).r64 ⟨3⟩ = u58 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k58] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u58, r57 ht (by decide) l, r43 ht (by decide) l] <;> rfl
theorem k59 : flashAttention[59]? = some (mad_wide_s32 ⟨8⟩ (.reg ⟨184⟩) 2 (.reg ⟨3⟩)) := rfl
theorem r59 (r : Reach c a s) (h : 59 < a ∧ a ≤ 71) (l : Fin 32) :
    (s.warp l).r64 ⟨8⟩ = u59 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 59) (hi := 71) (wr64 ⟨8⟩) (fun w => (w l).r64 ⟨8⟩ = u59 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k59] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u59, r58 ht (by decide) l, r44 ht (by decide) l] <;> rfl
theorem k60 : flashAttention[60]? = some (mad_wide_s32 ⟨9⟩ (.reg ⟨186⟩) 2 (.reg ⟨3⟩)) := rfl
theorem r60 (r : Reach c a s) (h : 60 < a ∧ a ≤ 76) (l : Fin 32) :
    (s.warp l).r64 ⟨9⟩ = u60 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 60) (hi := 76) (wr64 ⟨9⟩) (fun w => (w l).r64 ⟨9⟩ = u60 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k60] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u60, r58 ht (by decide) l, r46 ht (by decide) l] <;> rfl
theorem k61 : flashAttention[61]? = some (mad_wide_s32 ⟨10⟩ (.reg ⟨188⟩) 2 (.reg ⟨3⟩)) := rfl
theorem r61 (r : Reach c a s) (h : 61 < a ∧ a ≤ 81) (l : Fin 32) :
    (s.warp l).r64 ⟨10⟩ = u61 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 61) (hi := 81) (wr64 ⟨10⟩) (fun w => (w l).r64 ⟨10⟩ = u61 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k61] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u61, r48 ht (by decide) l, r58 ht (by decide) l] <;> rfl
theorem k62 : flashAttention[62]? = some (mad_wide_s32 ⟨11⟩ (.reg ⟨189⟩) 2 (.reg ⟨3⟩)) := rfl
theorem r62 (r : Reach c a s) (h : 62 < a ∧ a ≤ 86) (l : Fin 32) :
    (s.warp l).r64 ⟨11⟩ = u62 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 62) (hi := 86) (wr64 ⟨11⟩) (fun w => (w l).r64 ⟨11⟩ = u62 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k62] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u62, r49 ht (by decide) l, r58 ht (by decide) l] <;> rfl
theorem k63 : flashAttention[63]? = some (mad_wide_s32 ⟨12⟩ (.reg ⟨191⟩) 2 (.reg ⟨3⟩)) := rfl
theorem r63 (r : Reach c a s) (h : 63 < a ∧ a ≤ 91) (l : Fin 32) :
    (s.warp l).r64 ⟨12⟩ = u63 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 63) (hi := 91) (wr64 ⟨12⟩) (fun w => (w l).r64 ⟨12⟩ = u63 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k63] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u63, r58 ht (by decide) l, r51 ht (by decide) l] <;> rfl
theorem k64 : flashAttention[64]? = some (mad_wide_s32 ⟨13⟩ (.reg ⟨192⟩) 2 (.reg ⟨3⟩)) := rfl
theorem r64 (r : Reach c a s) (h : 64 < a ∧ a ≤ 96) (l : Fin 32) :
    (s.warp l).r64 ⟨13⟩ = u64 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 64) (hi := 96) (wr64 ⟨13⟩) (fun w => (w l).r64 ⟨13⟩ = u64 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k64] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u64, r58 ht (by decide) l, r52 ht (by decide) l] <;> rfl
theorem k65 : flashAttention[65]? = some (mad_wide_s32 ⟨14⟩ (.reg ⟨193⟩) 2 (.reg ⟨3⟩)) := rfl
theorem r65 (r : Reach c a s) (h : 65 < a ∧ a ≤ 101) (l : Fin 32) :
    (s.warp l).r64 ⟨14⟩ = u65 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 65) (hi := 101) (wr64 ⟨14⟩) (fun w => (w l).r64 ⟨14⟩ = u65 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k65] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u65, r58 ht (by decide) l, r53 ht (by decide) l] <;> rfl
theorem k66 : flashAttention[66]? = some (mad_wide_s32 ⟨15⟩ (.reg ⟨194⟩) 2 (.reg ⟨3⟩)) := rfl
theorem r66 (r : Reach c a s) (h : 66 < a ∧ a ≤ 106) (l : Fin 32) :
    (s.warp l).r64 ⟨15⟩ = u66 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 66) (hi := 106) (wr64 ⟨15⟩) (fun w => (w l).r64 ⟨15⟩ = u66 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k66] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u66, r58 ht (by decide) l, r54 ht (by decide) l] <;> rfl
theorem k109 : flashAttention[109]? = some (add_s64 ⟨54⟩ (.reg ⟨49⟩) (.reg ⟨51⟩)) := rfl
theorem r109 (r : Reach c a s) (h : 109 < a ∧ a ≤ 124) (l : Fin 32) :
    (s.warp l).r64 ⟨54⟩ = u109 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 109) (hi := 124) (wr64 ⟨54⟩) (fun w => (w l).r64 ⟨54⟩ = u109 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k109] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u109, r42 ht (by decide) l, r4 ht (by decide) l] <;> rfl
theorem k110 : flashAttention[110]? = some (add_s64 ⟨55⟩ (.reg ⟨50⟩) (.reg ⟨51⟩)) := rfl
theorem r110 (r : Reach c a s) (h : 110 < a ∧ a ≤ 144) (l : Fin 32) :
    (s.warp l).r64 ⟨55⟩ = u110 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 110) (hi := 144) (wr64 ⟨55⟩) (fun w => (w l).r64 ⟨55⟩ = u110 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k110] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u110, r42 ht (by decide) l, r6 ht (by decide) l] <;> rfl
theorem k113 : flashAttention[113]? = some (mul_lo_s32 ⟨196⟩ (.reg ⟨91⟩) (.reg ⟨4⟩)) := rfl
theorem r113 (r : Reach c a s) (h : 113 < a ∧ a ≤ 125) (l : Fin 32) :
    (s.warp l).r32 ⟨196⟩ = u113 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 113) (hi := 125) (Instr.wr32 ⟨196⟩) (fun w => (w l).r32 ⟨196⟩ = u113 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k113] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u113, r1 ht (by decide) l, r34 ht (by decide) l] <;> rfl
theorem k114 : flashAttention[114]? = some (shl_b32 ⟨197⟩ (.reg ⟨91⟩) 3) := rfl
theorem r114 (r : Reach c a s) (h : 114 < a ∧ a ≤ 115) (l : Fin 32) :
    (s.warp l).r32 ⟨197⟩ = u114 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 114) (hi := 115) (Instr.wr32 ⟨197⟩) (fun w => (w l).r32 ⟨197⟩ = u114 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k114] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u114, r1 ht (by decide) l] <;> rfl
theorem k115 : flashAttention[115]? = some (add_s32 ⟨198⟩ (.reg ⟨196⟩) (.reg ⟨197⟩)) := rfl
theorem r115 (r : Reach c a s) (h : 115 < a ∧ a ≤ 126) (l : Fin 32) :
    (s.warp l).r32 ⟨198⟩ = u115 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 115) (hi := 126) (Instr.wr32 ⟨198⟩) (fun w => (w l).r32 ⟨198⟩ = u115 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k115] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u115, r113 ht (by decide) l, r114 ht (by decide) l] <;> rfl
theorem k116 : flashAttention[116]? = some (shl_b32 ⟨199⟩ (.reg ⟨91⟩) 4) := rfl
theorem r116 (r : Reach c a s) (h : 116 < a ∧ a ≤ 117) (l : Fin 32) :
    (s.warp l).r32 ⟨199⟩ = u116 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 116) (hi := 117) (Instr.wr32 ⟨199⟩) (fun w => (w l).r32 ⟨199⟩ = u116 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k116] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u116, r1 ht (by decide) l] <;> rfl
theorem k117 : flashAttention[117]? = some (add_s32 ⟨200⟩ (.reg ⟨196⟩) (.reg ⟨199⟩)) := rfl
theorem r117 (r : Reach c a s) (h : 117 < a ∧ a ≤ 127) (l : Fin 32) :
    (s.warp l).r32 ⟨200⟩ = u117 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 117) (hi := 127) (Instr.wr32 ⟨200⟩) (fun w => (w l).r32 ⟨200⟩ = u117 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k117] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u117, r113 ht (by decide) l, r116 ht (by decide) l] <;> rfl
theorem k118 : flashAttention[118]? = some (mad_lo_s32 ⟨201⟩ (.reg ⟨91⟩) 24 (.reg ⟨196⟩)) := rfl
theorem r118 (r : Reach c a s) (h : 118 < a ∧ a ≤ 128) (l : Fin 32) :
    (s.warp l).r32 ⟨201⟩ = u118 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 118) (hi := 128) (Instr.wr32 ⟨201⟩) (fun w => (w l).r32 ⟨201⟩ = u118 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k118] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u118, r1 ht (by decide) l, r113 ht (by decide) l] <;> rfl
theorem k119 : flashAttention[119]? = some (shl_b32 ⟨202⟩ (.reg ⟨91⟩) 5) := rfl
theorem r119 (r : Reach c a s) (h : 119 < a ∧ a ≤ 120) (l : Fin 32) :
    (s.warp l).r32 ⟨202⟩ = u119 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 119) (hi := 120) (Instr.wr32 ⟨202⟩) (fun w => (w l).r32 ⟨202⟩ = u119 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k119] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u119, r1 ht (by decide) l] <;> rfl
theorem k120 : flashAttention[120]? = some (add_s32 ⟨203⟩ (.reg ⟨196⟩) (.reg ⟨202⟩)) := rfl
theorem r120 (r : Reach c a s) (h : 120 < a ∧ a ≤ 129) (l : Fin 32) :
    (s.warp l).r32 ⟨203⟩ = u120 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 120) (hi := 129) (Instr.wr32 ⟨203⟩) (fun w => (w l).r32 ⟨203⟩ = u120 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k120] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u120, r113 ht (by decide) l, r119 ht (by decide) l] <;> rfl
theorem k121 : flashAttention[121]? = some (mad_lo_s32 ⟨204⟩ (.reg ⟨91⟩) 40 (.reg ⟨196⟩)) := rfl
theorem r121 (r : Reach c a s) (h : 121 < a ∧ a ≤ 130) (l : Fin 32) :
    (s.warp l).r32 ⟨204⟩ = u121 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 121) (hi := 130) (Instr.wr32 ⟨204⟩) (fun w => (w l).r32 ⟨204⟩ = u121 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k121] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u121, r1 ht (by decide) l, r113 ht (by decide) l] <;> rfl
theorem k122 : flashAttention[122]? = some (mad_lo_s32 ⟨205⟩ (.reg ⟨91⟩) 48 (.reg ⟨196⟩)) := rfl
theorem r122 (r : Reach c a s) (h : 122 < a ∧ a ≤ 131) (l : Fin 32) :
    (s.warp l).r32 ⟨205⟩ = u122 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 122) (hi := 131) (Instr.wr32 ⟨205⟩) (fun w => (w l).r32 ⟨205⟩ = u122 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k122] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u122, r1 ht (by decide) l, r113 ht (by decide) l] <;> rfl
theorem k123 : flashAttention[123]? = some (mad_lo_s32 ⟨206⟩ (.reg ⟨91⟩) 56 (.reg ⟨196⟩)) := rfl
theorem r123 (r : Reach c a s) (h : 123 < a ∧ a ≤ 132) (l : Fin 32) :
    (s.warp l).r32 ⟨206⟩ = u123 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 123) (hi := 132) (Instr.wr32 ⟨206⟩) (fun w => (w l).r32 ⟨206⟩ = u123 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k123] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u123, r1 ht (by decide) l, r113 ht (by decide) l] <;> rfl
theorem k124 : flashAttention[124]? = some (add_s64 ⟨4⟩ (.reg ⟨54⟩) (.reg ⟨53⟩)) := rfl
theorem r124 (r : Reach c a s) (h : 124 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r64 ⟨4⟩ = u124 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 124) (hi := 1863) (wr64 ⟨4⟩) (fun w => (w l).r64 ⟨4⟩ = u124 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k124] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u124, r57 ht (by decide) l, r109 ht (by decide) l] <;> rfl
theorem k125 : flashAttention[125]? = some (mad_wide_s32 ⟨16⟩ (.reg ⟨196⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r125 (r : Reach c a s) (h : 125 < a ∧ a ≤ 159) (l : Fin 32) :
    (s.warp l).r64 ⟨16⟩ = u125 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 125) (hi := 159) (wr64 ⟨16⟩) (fun w => (w l).r64 ⟨16⟩ = u125 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k125] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u125, r113 ht (by decide) l, r124 ht (by decide) l] <;> rfl
theorem k126 : flashAttention[126]? = some (mad_wide_s32 ⟨17⟩ (.reg ⟨198⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r126 (r : Reach c a s) (h : 126 < a ∧ a ≤ 161) (l : Fin 32) :
    (s.warp l).r64 ⟨17⟩ = u126 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 126) (hi := 161) (wr64 ⟨17⟩) (fun w => (w l).r64 ⟨17⟩ = u126 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k126] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u126, r115 ht (by decide) l, r124 ht (by decide) l] <;> rfl
theorem k127 : flashAttention[127]? = some (mad_wide_s32 ⟨18⟩ (.reg ⟨200⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r127 (r : Reach c a s) (h : 127 < a ∧ a ≤ 163) (l : Fin 32) :
    (s.warp l).r64 ⟨18⟩ = u127 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 127) (hi := 163) (wr64 ⟨18⟩) (fun w => (w l).r64 ⟨18⟩ = u127 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k127] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u127, r124 ht (by decide) l, r117 ht (by decide) l] <;> rfl
theorem k128 : flashAttention[128]? = some (mad_wide_s32 ⟨19⟩ (.reg ⟨201⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r128 (r : Reach c a s) (h : 128 < a ∧ a ≤ 165) (l : Fin 32) :
    (s.warp l).r64 ⟨19⟩ = u128 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 128) (hi := 165) (wr64 ⟨19⟩) (fun w => (w l).r64 ⟨19⟩ = u128 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k128] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u128, r124 ht (by decide) l, r118 ht (by decide) l] <;> rfl
theorem k129 : flashAttention[129]? = some (mad_wide_s32 ⟨20⟩ (.reg ⟨203⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r129 (r : Reach c a s) (h : 129 < a ∧ a ≤ 167) (l : Fin 32) :
    (s.warp l).r64 ⟨20⟩ = u129 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 129) (hi := 167) (wr64 ⟨20⟩) (fun w => (w l).r64 ⟨20⟩ = u129 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k129] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u129, r120 ht (by decide) l, r124 ht (by decide) l] <;> rfl
theorem k130 : flashAttention[130]? = some (mad_wide_s32 ⟨21⟩ (.reg ⟨204⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r130 (r : Reach c a s) (h : 130 < a ∧ a ≤ 169) (l : Fin 32) :
    (s.warp l).r64 ⟨21⟩ = u130 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 130) (hi := 169) (wr64 ⟨21⟩) (fun w => (w l).r64 ⟨21⟩ = u130 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k130] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u130, r121 ht (by decide) l, r124 ht (by decide) l] <;> rfl
theorem k131 : flashAttention[131]? = some (mad_wide_s32 ⟨22⟩ (.reg ⟨205⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r131 (r : Reach c a s) (h : 131 < a ∧ a ≤ 171) (l : Fin 32) :
    (s.warp l).r64 ⟨22⟩ = u131 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 131) (hi := 171) (wr64 ⟨22⟩) (fun w => (w l).r64 ⟨22⟩ = u131 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k131] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u131, r122 ht (by decide) l, r124 ht (by decide) l] <;> rfl
theorem k132 : flashAttention[132]? = some (mad_wide_s32 ⟨23⟩ (.reg ⟨206⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r132 (r : Reach c a s) (h : 132 < a ∧ a ≤ 173) (l : Fin 32) :
    (s.warp l).r64 ⟨23⟩ = u132 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 132) (hi := 173) (wr64 ⟨23⟩) (fun w => (w l).r64 ⟨23⟩ = u132 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k132] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u132, r123 ht (by decide) l, r124 ht (by decide) l] <;> rfl
theorem k133 : flashAttention[133]? = some (mul_lo_s32 ⟨207⟩ (.reg ⟨92⟩) (.reg ⟨4⟩)) := rfl
theorem r133 (r : Reach c a s) (h : 133 < a ∧ a ≤ 145) (l : Fin 32) :
    (s.warp l).r32 ⟨207⟩ = u133 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 133) (hi := 145) (Instr.wr32 ⟨207⟩) (fun w => (w l).r32 ⟨207⟩ = u133 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k133] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u133, r0 ht (by decide) l, r34 ht (by decide) l] <;> rfl
theorem k134 : flashAttention[134]? = some (shl_b32 ⟨208⟩ (.reg ⟨92⟩) 3) := rfl
theorem r134 (r : Reach c a s) (h : 134 < a ∧ a ≤ 135) (l : Fin 32) :
    (s.warp l).r32 ⟨208⟩ = u134 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 134) (hi := 135) (Instr.wr32 ⟨208⟩) (fun w => (w l).r32 ⟨208⟩ = u134 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k134] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u134, r0 ht (by decide) l] <;> rfl
theorem k135 : flashAttention[135]? = some (add_s32 ⟨209⟩ (.reg ⟨207⟩) (.reg ⟨208⟩)) := rfl
theorem r135 (r : Reach c a s) (h : 135 < a ∧ a ≤ 146) (l : Fin 32) :
    (s.warp l).r32 ⟨209⟩ = u135 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 135) (hi := 146) (Instr.wr32 ⟨209⟩) (fun w => (w l).r32 ⟨209⟩ = u135 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k135] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u135, r133 ht (by decide) l, r134 ht (by decide) l] <;> rfl
theorem k136 : flashAttention[136]? = some (shl_b32 ⟨210⟩ (.reg ⟨92⟩) 4) := rfl
theorem r136 (r : Reach c a s) (h : 136 < a ∧ a ≤ 137) (l : Fin 32) :
    (s.warp l).r32 ⟨210⟩ = u136 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 136) (hi := 137) (Instr.wr32 ⟨210⟩) (fun w => (w l).r32 ⟨210⟩ = u136 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k136] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u136, r0 ht (by decide) l] <;> rfl
theorem k137 : flashAttention[137]? = some (add_s32 ⟨211⟩ (.reg ⟨207⟩) (.reg ⟨210⟩)) := rfl
theorem r137 (r : Reach c a s) (h : 137 < a ∧ a ≤ 147) (l : Fin 32) :
    (s.warp l).r32 ⟨211⟩ = u137 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 137) (hi := 147) (Instr.wr32 ⟨211⟩) (fun w => (w l).r32 ⟨211⟩ = u137 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k137] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u137, r136 ht (by decide) l, r133 ht (by decide) l] <;> rfl
theorem k138 : flashAttention[138]? = some (mad_lo_s32 ⟨212⟩ (.reg ⟨92⟩) 24 (.reg ⟨207⟩)) := rfl
theorem r138 (r : Reach c a s) (h : 138 < a ∧ a ≤ 148) (l : Fin 32) :
    (s.warp l).r32 ⟨212⟩ = u138 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 138) (hi := 148) (Instr.wr32 ⟨212⟩) (fun w => (w l).r32 ⟨212⟩ = u138 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k138] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u138, r0 ht (by decide) l, r133 ht (by decide) l] <;> rfl
theorem k139 : flashAttention[139]? = some (shl_b32 ⟨213⟩ (.reg ⟨92⟩) 5) := rfl
theorem r139 (r : Reach c a s) (h : 139 < a ∧ a ≤ 140) (l : Fin 32) :
    (s.warp l).r32 ⟨213⟩ = u139 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 139) (hi := 140) (Instr.wr32 ⟨213⟩) (fun w => (w l).r32 ⟨213⟩ = u139 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k139] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u139, r0 ht (by decide) l] <;> rfl
theorem k140 : flashAttention[140]? = some (add_s32 ⟨214⟩ (.reg ⟨207⟩) (.reg ⟨213⟩)) := rfl
theorem r140 (r : Reach c a s) (h : 140 < a ∧ a ≤ 149) (l : Fin 32) :
    (s.warp l).r32 ⟨214⟩ = u140 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 140) (hi := 149) (Instr.wr32 ⟨214⟩) (fun w => (w l).r32 ⟨214⟩ = u140 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k140] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u140, r139 ht (by decide) l, r133 ht (by decide) l] <;> rfl
theorem k141 : flashAttention[141]? = some (mad_lo_s32 ⟨215⟩ (.reg ⟨92⟩) 40 (.reg ⟨207⟩)) := rfl
theorem r141 (r : Reach c a s) (h : 141 < a ∧ a ≤ 150) (l : Fin 32) :
    (s.warp l).r32 ⟨215⟩ = u141 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 141) (hi := 150) (Instr.wr32 ⟨215⟩) (fun w => (w l).r32 ⟨215⟩ = u141 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k141] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u141, r0 ht (by decide) l, r133 ht (by decide) l] <;> rfl
theorem k142 : flashAttention[142]? = some (mad_lo_s32 ⟨216⟩ (.reg ⟨92⟩) 48 (.reg ⟨207⟩)) := rfl
theorem r142 (r : Reach c a s) (h : 142 < a ∧ a ≤ 151) (l : Fin 32) :
    (s.warp l).r32 ⟨216⟩ = u142 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 142) (hi := 151) (Instr.wr32 ⟨216⟩) (fun w => (w l).r32 ⟨216⟩ = u142 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k142] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u142, r0 ht (by decide) l, r133 ht (by decide) l] <;> rfl
theorem k143 : flashAttention[143]? = some (mad_lo_s32 ⟨217⟩ (.reg ⟨92⟩) 56 (.reg ⟨207⟩)) := rfl
theorem r143 (r : Reach c a s) (h : 143 < a ∧ a ≤ 152) (l : Fin 32) :
    (s.warp l).r32 ⟨217⟩ = u143 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 143) (hi := 152) (Instr.wr32 ⟨217⟩) (fun w => (w l).r32 ⟨217⟩ = u143 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k143] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u143, r0 ht (by decide) l, r133 ht (by decide) l] <;> rfl
theorem k144 : flashAttention[144]? = some (add_s64 ⟨5⟩ (.reg ⟨55⟩) (.reg ⟨53⟩)) := rfl
theorem r144 (r : Reach c a s) (h : 144 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r64 ⟨5⟩ = u144 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 144) (hi := 1863) (wr64 ⟨5⟩) (fun w => (w l).r64 ⟨5⟩ = u144 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k144] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u144, r57 ht (by decide) l, r110 ht (by decide) l] <;> rfl
theorem k145 : flashAttention[145]? = some (mad_wide_s32 ⟨24⟩ (.reg ⟨207⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r145 (r : Reach c a s) (h : 145 < a ∧ a ≤ 176) (l : Fin 32) :
    (s.warp l).r64 ⟨24⟩ = u145 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 145) (hi := 176) (wr64 ⟨24⟩) (fun w => (w l).r64 ⟨24⟩ = u145 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k145] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u145, r144 ht (by decide) l, r133 ht (by decide) l] <;> rfl
theorem k146 : flashAttention[146]? = some (mad_wide_s32 ⟨25⟩ (.reg ⟨209⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r146 (r : Reach c a s) (h : 146 < a ∧ a ≤ 178) (l : Fin 32) :
    (s.warp l).r64 ⟨25⟩ = u146 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 146) (hi := 178) (wr64 ⟨25⟩) (fun w => (w l).r64 ⟨25⟩ = u146 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k146] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u146, r144 ht (by decide) l, r135 ht (by decide) l] <;> rfl
theorem k147 : flashAttention[147]? = some (mad_wide_s32 ⟨26⟩ (.reg ⟨211⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r147 (r : Reach c a s) (h : 147 < a ∧ a ≤ 180) (l : Fin 32) :
    (s.warp l).r64 ⟨26⟩ = u147 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 147) (hi := 180) (wr64 ⟨26⟩) (fun w => (w l).r64 ⟨26⟩ = u147 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k147] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u147, r144 ht (by decide) l, r137 ht (by decide) l] <;> rfl
theorem k148 : flashAttention[148]? = some (mad_wide_s32 ⟨27⟩ (.reg ⟨212⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r148 (r : Reach c a s) (h : 148 < a ∧ a ≤ 182) (l : Fin 32) :
    (s.warp l).r64 ⟨27⟩ = u148 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 148) (hi := 182) (wr64 ⟨27⟩) (fun w => (w l).r64 ⟨27⟩ = u148 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k148] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u148, r144 ht (by decide) l, r138 ht (by decide) l] <;> rfl
theorem k149 : flashAttention[149]? = some (mad_wide_s32 ⟨28⟩ (.reg ⟨214⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r149 (r : Reach c a s) (h : 149 < a ∧ a ≤ 184) (l : Fin 32) :
    (s.warp l).r64 ⟨28⟩ = u149 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 149) (hi := 184) (wr64 ⟨28⟩) (fun w => (w l).r64 ⟨28⟩ = u149 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k149] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u149, r144 ht (by decide) l, r140 ht (by decide) l] <;> rfl
theorem k150 : flashAttention[150]? = some (mad_wide_s32 ⟨29⟩ (.reg ⟨215⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r150 (r : Reach c a s) (h : 150 < a ∧ a ≤ 186) (l : Fin 32) :
    (s.warp l).r64 ⟨29⟩ = u150 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 150) (hi := 186) (wr64 ⟨29⟩) (fun w => (w l).r64 ⟨29⟩ = u150 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k150] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u150, r144 ht (by decide) l, r141 ht (by decide) l] <;> rfl
theorem k151 : flashAttention[151]? = some (mad_wide_s32 ⟨30⟩ (.reg ⟨216⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r151 (r : Reach c a s) (h : 151 < a ∧ a ≤ 188) (l : Fin 32) :
    (s.warp l).r64 ⟨30⟩ = u151 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 151) (hi := 188) (wr64 ⟨30⟩) (fun w => (w l).r64 ⟨30⟩ = u151 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k151] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u151, r144 ht (by decide) l, r142 ht (by decide) l] <;> rfl
theorem k152 : flashAttention[152]? = some (mad_wide_s32 ⟨31⟩ (.reg ⟨217⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r152 (r : Reach c a s) (h : 152 < a ∧ a ≤ 190) (l : Fin 32) :
    (s.warp l).r64 ⟨31⟩ = u152 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 152) (hi := 190) (wr64 ⟨31⟩) (fun w => (w l).r64 ⟨31⟩ = u152 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k152] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u152, r144 ht (by decide) l, r143 ht (by decide) l] <;> rfl
theorem k153 : flashAttention[153]? = some (shl_b32 ⟨218⟩ (.reg ⟨3⟩) 4) := rfl
theorem r153 (r : Reach c a s) (h : 153 < a ∧ a ≤ 154) (l : Fin 32) :
    (s.warp l).r32 ⟨218⟩ = u153 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 153) (hi := 154) (Instr.wr32 ⟨218⟩) (fun w => (w l).r32 ⟨218⟩ = u153 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k153] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u153, r32 ht (by decide) l] <;> rfl

end FA
--- AGENT
