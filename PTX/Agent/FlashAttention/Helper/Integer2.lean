import Agent.FlashAttention.Helper.Integer1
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
theorem k154 : flashAttention[154]? = some (and_b32 ⟨219⟩ (.reg ⟨218⟩) 2032) := rfl
theorem r154 (r : Reach c a s) (h : 154 < a ∧ a ≤ 155) (l : Fin 32) :
    (s.warp l).r32 ⟨219⟩ = u154 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 154) (hi := 155) (Instr.wr32 ⟨219⟩) (fun w => (w l).r32 ⟨219⟩ = u154 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k154] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u154, r153 ht (by decide) l] <;> rfl
theorem k155 : flashAttention[155]? = some (xor_b32 ⟨16⟩ (.reg ⟨219⟩) (.reg ⟨183⟩)) := rfl
theorem r155 (r : Reach c a s) (h : 155 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨16⟩ = u155 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 155) (hi := 1863) (Instr.wr32 ⟨16⟩) (fun w => (w l).r32 ⟨16⟩ = u155 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k155] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u155, r33 ht (by decide) l, r154 ht (by decide) l] <;> rfl
theorem k156 : flashAttention[156]? = some (mov_b32_global_smem ⟨220⟩) := rfl
theorem r156 (r : Reach c a s) (h : 156 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨220⟩ = u156 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 156) (hi := 1863) (Instr.wr32 ⟨220⟩) (fun w => (w l).r32 ⟨220⟩ = u156 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k156] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u156] <;> rfl
theorem k157 : flashAttention[157]? = some (add_s32 ⟨17⟩ (.reg ⟨220⟩) (.reg ⟨16⟩)) := rfl
theorem r157 (r : Reach c a s) (h : 157 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨17⟩ = u157 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 157) (hi := 1863) (Instr.wr32 ⟨17⟩) (fun w => (w l).r32 ⟨17⟩ = u157 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k157] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u157, r155 ht (by decide) l, r156 ht (by decide) l] <;> rfl
theorem k160 : flashAttention[160]? = some (add_s32 ⟨127⟩ (.reg ⟨17⟩) 2048) := rfl
theorem r160 (r : Reach c a s) (h : 160 < a ∧ a ≤ 161) (l : Fin 32) :
    (s.warp l).r32 ⟨127⟩ = u160 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 160) (hi := 161) (Instr.wr32 ⟨127⟩) (fun w => (w l).r32 ⟨127⟩ = u160 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k160] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u160, r157 ht (by decide) l] <;> rfl
theorem k162 : flashAttention[162]? = some (add_s32 ⟨128⟩ (.reg ⟨17⟩) 4096) := rfl
theorem r162 (r : Reach c a s) (h : 162 < a ∧ a ≤ 163) (l : Fin 32) :
    (s.warp l).r32 ⟨128⟩ = u162 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 162) (hi := 163) (Instr.wr32 ⟨128⟩) (fun w => (w l).r32 ⟨128⟩ = u162 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k162] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u162, r157 ht (by decide) l] <;> rfl
theorem k164 : flashAttention[164]? = some (add_s32 ⟨129⟩ (.reg ⟨17⟩) 6144) := rfl
theorem r164 (r : Reach c a s) (h : 164 < a ∧ a ≤ 165) (l : Fin 32) :
    (s.warp l).r32 ⟨129⟩ = u164 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 164) (hi := 165) (Instr.wr32 ⟨129⟩) (fun w => (w l).r32 ⟨129⟩ = u164 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k164] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u164, r157 ht (by decide) l] <;> rfl
theorem k166 : flashAttention[166]? = some (add_s32 ⟨130⟩ (.reg ⟨17⟩) 8192) := rfl
theorem r166 (r : Reach c a s) (h : 166 < a ∧ a ≤ 167) (l : Fin 32) :
    (s.warp l).r32 ⟨130⟩ = u166 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 166) (hi := 167) (Instr.wr32 ⟨130⟩) (fun w => (w l).r32 ⟨130⟩ = u166 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k166] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u166, r157 ht (by decide) l] <;> rfl
theorem k168 : flashAttention[168]? = some (add_s32 ⟨131⟩ (.reg ⟨17⟩) 10240) := rfl
theorem r168 (r : Reach c a s) (h : 168 < a ∧ a ≤ 169) (l : Fin 32) :
    (s.warp l).r32 ⟨131⟩ = u168 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 168) (hi := 169) (Instr.wr32 ⟨131⟩) (fun w => (w l).r32 ⟨131⟩ = u168 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k168] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u168, r157 ht (by decide) l] <;> rfl
theorem k170 : flashAttention[170]? = some (add_s32 ⟨132⟩ (.reg ⟨17⟩) 12288) := rfl
theorem r170 (r : Reach c a s) (h : 170 < a ∧ a ≤ 171) (l : Fin 32) :
    (s.warp l).r32 ⟨132⟩ = u170 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 170) (hi := 171) (Instr.wr32 ⟨132⟩) (fun w => (w l).r32 ⟨132⟩ = u170 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k170] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u170, r157 ht (by decide) l] <;> rfl
theorem k172 : flashAttention[172]? = some (add_s32 ⟨133⟩ (.reg ⟨17⟩) 14336) := rfl
theorem r172 (r : Reach c a s) (h : 172 < a ∧ a ≤ 173) (l : Fin 32) :
    (s.warp l).r32 ⟨133⟩ = u172 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 172) (hi := 173) (Instr.wr32 ⟨133⟩) (fun w => (w l).r32 ⟨133⟩ = u172 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k172] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u172, r157 ht (by decide) l] <;> rfl
theorem k175 : flashAttention[175]? = some (add_s32 ⟨134⟩ (.reg ⟨17⟩) 32768) := rfl
theorem r175 (r : Reach c a s) (h : 175 < a ∧ a ≤ 176) (l : Fin 32) :
    (s.warp l).r32 ⟨134⟩ = u175 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 175) (hi := 176) (Instr.wr32 ⟨134⟩) (fun w => (w l).r32 ⟨134⟩ = u175 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k175] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u175, r157 ht (by decide) l] <;> rfl
theorem k177 : flashAttention[177]? = some (add_s32 ⟨135⟩ (.reg ⟨17⟩) 34816) := rfl
theorem r177 (r : Reach c a s) (h : 177 < a ∧ a ≤ 178) (l : Fin 32) :
    (s.warp l).r32 ⟨135⟩ = u177 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 177) (hi := 178) (Instr.wr32 ⟨135⟩) (fun w => (w l).r32 ⟨135⟩ = u177 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k177] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u177, r157 ht (by decide) l] <;> rfl
theorem k179 : flashAttention[179]? = some (add_s32 ⟨136⟩ (.reg ⟨17⟩) 36864) := rfl
theorem r179 (r : Reach c a s) (h : 179 < a ∧ a ≤ 180) (l : Fin 32) :
    (s.warp l).r32 ⟨136⟩ = u179 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 179) (hi := 180) (Instr.wr32 ⟨136⟩) (fun w => (w l).r32 ⟨136⟩ = u179 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k179] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u179, r157 ht (by decide) l] <;> rfl
theorem k181 : flashAttention[181]? = some (add_s32 ⟨137⟩ (.reg ⟨17⟩) 38912) := rfl
theorem r181 (r : Reach c a s) (h : 181 < a ∧ a ≤ 182) (l : Fin 32) :
    (s.warp l).r32 ⟨137⟩ = u181 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 181) (hi := 182) (Instr.wr32 ⟨137⟩) (fun w => (w l).r32 ⟨137⟩ = u181 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k181] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u181, r157 ht (by decide) l] <;> rfl
theorem k183 : flashAttention[183]? = some (add_s32 ⟨138⟩ (.reg ⟨17⟩) 40960) := rfl
theorem r183 (r : Reach c a s) (h : 183 < a ∧ a ≤ 184) (l : Fin 32) :
    (s.warp l).r32 ⟨138⟩ = u183 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 183) (hi := 184) (Instr.wr32 ⟨138⟩) (fun w => (w l).r32 ⟨138⟩ = u183 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k183] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u183, r157 ht (by decide) l] <;> rfl
theorem k185 : flashAttention[185]? = some (add_s32 ⟨139⟩ (.reg ⟨17⟩) 43008) := rfl
theorem r185 (r : Reach c a s) (h : 185 < a ∧ a ≤ 186) (l : Fin 32) :
    (s.warp l).r32 ⟨139⟩ = u185 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 185) (hi := 186) (Instr.wr32 ⟨139⟩) (fun w => (w l).r32 ⟨139⟩ = u185 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k185] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u185, r157 ht (by decide) l] <;> rfl
theorem k187 : flashAttention[187]? = some (add_s32 ⟨140⟩ (.reg ⟨17⟩) 45056) := rfl
theorem r187 (r : Reach c a s) (h : 187 < a ∧ a ≤ 188) (l : Fin 32) :
    (s.warp l).r32 ⟨140⟩ = u187 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 187) (hi := 188) (Instr.wr32 ⟨140⟩) (fun w => (w l).r32 ⟨140⟩ = u187 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k187] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u187, r157 ht (by decide) l] <;> rfl
theorem k189 : flashAttention[189]? = some (add_s32 ⟨141⟩ (.reg ⟨17⟩) 47104) := rfl
theorem r189 (r : Reach c a s) (h : 189 < a ∧ a ≤ 190) (l : Fin 32) :
    (s.warp l).r32 ⟨141⟩ = u189 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 189) (hi := 190) (Instr.wr32 ⟨141⟩) (fun w => (w l).r32 ⟨141⟩ = u189 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k189] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u189, r157 ht (by decide) l] <;> rfl
theorem k193 : flashAttention[193]? = some (setp_ne_b32 ⟨5⟩ (.reg ⟨15⟩) 0) := rfl
theorem r193 (r : Reach c a s) (h : 193 < a ∧ a ≤ 194) (l : Fin 32) :
    (s.warp l).pred ⟨5⟩ = u193 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 193) (hi := 194) (Instr.wrP ⟨5⟩) (fun w => (w l).pred ⟨5⟩ = u193 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [frP _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k193] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u193, r108 ht (by decide) l] <;> rfl
theorem k194 : flashAttention[194]? = some (selp_b32 ⟨221⟩ 64 0 ⟨5⟩) := rfl
theorem r194 (r : Reach c a s) (h : 194 < a ∧ a ≤ 202) (l : Fin 32) :
    (s.warp l).r32 ⟨221⟩ = u194 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 194) (hi := 202) (Instr.wr32 ⟨221⟩) (fun w => (w l).r32 ⟨221⟩ = u194 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k194] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u194, r193 ht (by decide) l] <;> rfl
theorem k195 : flashAttention[195]? = some (or_b32 ⟨222⟩ (.reg ⟨221⟩) (.reg ⟨4⟩)) := rfl
theorem r195 (r : Reach c a s) (h : 195 < a ∧ a ≤ 219) (l : Fin 32) :
    (s.warp l).r32 ⟨222⟩ = u195 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 195) (hi := 219) (Instr.wr32 ⟨222⟩) (fun w => (w l).r32 ⟨222⟩ = u195 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k195] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u195, r194 ht (by decide) l, r34 ht (by decide) l] <;> rfl
theorem k196 : flashAttention[196]? = some (or_b32 ⟨223⟩ (.reg ⟨221⟩) (.reg ⟨5⟩)) := rfl
theorem r196 (r : Reach c a s) (h : 196 < a ∧ a ≤ 220) (l : Fin 32) :
    (s.warp l).r32 ⟨223⟩ = u196 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 196) (hi := 220) (Instr.wr32 ⟨223⟩) (fun w => (w l).r32 ⟨223⟩ = u196 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k196] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u196, r194 ht (by decide) l, r35 ht (by decide) l] <;> rfl
theorem k197 : flashAttention[197]? = some (or_b32 ⟨224⟩ (.reg ⟨221⟩) (.reg ⟨6⟩)) := rfl
theorem r197 (r : Reach c a s) (h : 197 < a ∧ a ≤ 221) (l : Fin 32) :
    (s.warp l).r32 ⟨224⟩ = u197 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 197) (hi := 221) (Instr.wr32 ⟨224⟩) (fun w => (w l).r32 ⟨224⟩ = u197 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k197] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u197, r194 ht (by decide) l, r36 ht (by decide) l] <;> rfl
theorem k198 : flashAttention[198]? = some (or_b32 ⟨225⟩ (.reg ⟨221⟩) (.reg ⟨7⟩)) := rfl
theorem r198 (r : Reach c a s) (h : 198 < a ∧ a ≤ 222) (l : Fin 32) :
    (s.warp l).r32 ⟨225⟩ = u198 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 198) (hi := 222) (Instr.wr32 ⟨225⟩) (fun w => (w l).r32 ⟨225⟩ = u198 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k198] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u198, r194 ht (by decide) l, r37 ht (by decide) l] <;> rfl
theorem k199 : flashAttention[199]? = some (or_b32 ⟨226⟩ (.reg ⟨221⟩) (.reg ⟨8⟩)) := rfl
theorem r199 (r : Reach c a s) (h : 199 < a ∧ a ≤ 223) (l : Fin 32) :
    (s.warp l).r32 ⟨226⟩ = u199 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 199) (hi := 223) (Instr.wr32 ⟨226⟩) (fun w => (w l).r32 ⟨226⟩ = u199 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k199] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u199, r194 ht (by decide) l, r38 ht (by decide) l] <;> rfl
theorem k200 : flashAttention[200]? = some (or_b32 ⟨227⟩ (.reg ⟨221⟩) (.reg ⟨9⟩)) := rfl
theorem r200 (r : Reach c a s) (h : 200 < a ∧ a ≤ 224) (l : Fin 32) :
    (s.warp l).r32 ⟨227⟩ = u200 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 200) (hi := 224) (Instr.wr32 ⟨227⟩) (fun w => (w l).r32 ⟨227⟩ = u200 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k200] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u200, r194 ht (by decide) l, r39 ht (by decide) l] <;> rfl
theorem k201 : flashAttention[201]? = some (or_b32 ⟨228⟩ (.reg ⟨221⟩) (.reg ⟨10⟩)) := rfl
theorem r201 (r : Reach c a s) (h : 201 < a ∧ a ≤ 225) (l : Fin 32) :
    (s.warp l).r32 ⟨228⟩ = u201 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 201) (hi := 225) (Instr.wr32 ⟨228⟩) (fun w => (w l).r32 ⟨228⟩ = u201 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k201] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u201, r40 ht (by decide) l, r194 ht (by decide) l] <;> rfl
theorem k202 : flashAttention[202]? = some (or_b32 ⟨229⟩ (.reg ⟨221⟩) (.reg ⟨11⟩)) := rfl
theorem r202 (r : Reach c a s) (h : 202 < a ∧ a ≤ 226) (l : Fin 32) :
    (s.warp l).r32 ⟨229⟩ = u202 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 202) (hi := 226) (Instr.wr32 ⟨229⟩) (fun w => (w l).r32 ⟨229⟩ = u202 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k202] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u202, r41 ht (by decide) l, r194 ht (by decide) l] <;> rfl
theorem k203 : flashAttention[203]? = some (mul_lo_s32 ⟨230⟩ (.reg ⟨222⟩) (.reg ⟨91⟩)) := rfl
theorem r203 (r : Reach c a s) (h : 203 < a ∧ a ≤ 211) (l : Fin 32) :
    (s.warp l).r32 ⟨230⟩ = u203 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 203) (hi := 211) (Instr.wr32 ⟨230⟩) (fun w => (w l).r32 ⟨230⟩ = u203 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k203] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u203, r1 ht (by decide) l, r195 ht (by decide) l] <;> rfl
theorem k204 : flashAttention[204]? = some (mul_lo_s32 ⟨231⟩ (.reg ⟨223⟩) (.reg ⟨91⟩)) := rfl
theorem r204 (r : Reach c a s) (h : 204 < a ∧ a ≤ 212) (l : Fin 32) :
    (s.warp l).r32 ⟨231⟩ = u204 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 204) (hi := 212) (Instr.wr32 ⟨231⟩) (fun w => (w l).r32 ⟨231⟩ = u204 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k204] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u204, r1 ht (by decide) l, r196 ht (by decide) l] <;> rfl
theorem k205 : flashAttention[205]? = some (mul_lo_s32 ⟨232⟩ (.reg ⟨224⟩) (.reg ⟨91⟩)) := rfl
theorem r205 (r : Reach c a s) (h : 205 < a ∧ a ≤ 213) (l : Fin 32) :
    (s.warp l).r32 ⟨232⟩ = u205 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 205) (hi := 213) (Instr.wr32 ⟨232⟩) (fun w => (w l).r32 ⟨232⟩ = u205 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k205] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u205, r1 ht (by decide) l, r197 ht (by decide) l] <;> rfl
theorem k206 : flashAttention[206]? = some (mul_lo_s32 ⟨233⟩ (.reg ⟨225⟩) (.reg ⟨91⟩)) := rfl
theorem r206 (r : Reach c a s) (h : 206 < a ∧ a ≤ 214) (l : Fin 32) :
    (s.warp l).r32 ⟨233⟩ = u206 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 206) (hi := 214) (Instr.wr32 ⟨233⟩) (fun w => (w l).r32 ⟨233⟩ = u206 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k206] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u206, r1 ht (by decide) l, r198 ht (by decide) l] <;> rfl
theorem k207 : flashAttention[207]? = some (mul_lo_s32 ⟨234⟩ (.reg ⟨226⟩) (.reg ⟨91⟩)) := rfl
theorem r207 (r : Reach c a s) (h : 207 < a ∧ a ≤ 215) (l : Fin 32) :
    (s.warp l).r32 ⟨234⟩ = u207 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 207) (hi := 215) (Instr.wr32 ⟨234⟩) (fun w => (w l).r32 ⟨234⟩ = u207 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k207] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u207, r1 ht (by decide) l, r199 ht (by decide) l] <;> rfl
theorem k208 : flashAttention[208]? = some (mul_lo_s32 ⟨235⟩ (.reg ⟨227⟩) (.reg ⟨91⟩)) := rfl
theorem r208 (r : Reach c a s) (h : 208 < a ∧ a ≤ 216) (l : Fin 32) :
    (s.warp l).r32 ⟨235⟩ = u208 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 208) (hi := 216) (Instr.wr32 ⟨235⟩) (fun w => (w l).r32 ⟨235⟩ = u208 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k208] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u208, r200 ht (by decide) l, r1 ht (by decide) l] <;> rfl
theorem k209 : flashAttention[209]? = some (mul_lo_s32 ⟨236⟩ (.reg ⟨228⟩) (.reg ⟨91⟩)) := rfl
theorem r209 (r : Reach c a s) (h : 209 < a ∧ a ≤ 217) (l : Fin 32) :
    (s.warp l).r32 ⟨236⟩ = u209 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 209) (hi := 217) (Instr.wr32 ⟨236⟩) (fun w => (w l).r32 ⟨236⟩ = u209 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k209] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u209, r201 ht (by decide) l, r1 ht (by decide) l] <;> rfl
theorem k210 : flashAttention[210]? = some (mul_lo_s32 ⟨237⟩ (.reg ⟨229⟩) (.reg ⟨91⟩)) := rfl
theorem r210 (r : Reach c a s) (h : 210 < a ∧ a ≤ 218) (l : Fin 32) :
    (s.warp l).r32 ⟨237⟩ = u210 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 210) (hi := 218) (Instr.wr32 ⟨237⟩) (fun w => (w l).r32 ⟨237⟩ = u210 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k210] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u210, r1 ht (by decide) l, r202 ht (by decide) l] <;> rfl
theorem k211 : flashAttention[211]? = some (mad_wide_s32 ⟨32⟩ (.reg ⟨230⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r211 (r : Reach c a s) (h : 211 < a ∧ a ≤ 237) (l : Fin 32) :
    (s.warp l).r64 ⟨32⟩ = u211 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 211) (hi := 237) (wr64 ⟨32⟩) (fun w => (w l).r64 ⟨32⟩ = u211 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k211] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u211, r203 ht (by decide) l, r124 ht (by decide) l] <;> rfl
theorem k212 : flashAttention[212]? = some (mad_wide_s32 ⟨33⟩ (.reg ⟨231⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r212 (r : Reach c a s) (h : 212 < a ∧ a ≤ 239) (l : Fin 32) :
    (s.warp l).r64 ⟨33⟩ = u212 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 212) (hi := 239) (wr64 ⟨33⟩) (fun w => (w l).r64 ⟨33⟩ = u212 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k212] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u212, r124 ht (by decide) l, r204 ht (by decide) l] <;> rfl
theorem k213 : flashAttention[213]? = some (mad_wide_s32 ⟨34⟩ (.reg ⟨232⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r213 (r : Reach c a s) (h : 213 < a ∧ a ≤ 241) (l : Fin 32) :
    (s.warp l).r64 ⟨34⟩ = u213 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 213) (hi := 241) (wr64 ⟨34⟩) (fun w => (w l).r64 ⟨34⟩ = u213 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k213] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u213, r124 ht (by decide) l, r205 ht (by decide) l] <;> rfl
theorem k214 : flashAttention[214]? = some (mad_wide_s32 ⟨35⟩ (.reg ⟨233⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r214 (r : Reach c a s) (h : 214 < a ∧ a ≤ 243) (l : Fin 32) :
    (s.warp l).r64 ⟨35⟩ = u214 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 214) (hi := 243) (wr64 ⟨35⟩) (fun w => (w l).r64 ⟨35⟩ = u214 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k214] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u214, r124 ht (by decide) l, r206 ht (by decide) l] <;> rfl
theorem k215 : flashAttention[215]? = some (mad_wide_s32 ⟨36⟩ (.reg ⟨234⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r215 (r : Reach c a s) (h : 215 < a ∧ a ≤ 245) (l : Fin 32) :
    (s.warp l).r64 ⟨36⟩ = u215 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 215) (hi := 245) (wr64 ⟨36⟩) (fun w => (w l).r64 ⟨36⟩ = u215 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k215] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u215, r124 ht (by decide) l, r207 ht (by decide) l] <;> rfl
theorem k216 : flashAttention[216]? = some (mad_wide_s32 ⟨37⟩ (.reg ⟨235⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r216 (r : Reach c a s) (h : 216 < a ∧ a ≤ 247) (l : Fin 32) :
    (s.warp l).r64 ⟨37⟩ = u216 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 216) (hi := 247) (wr64 ⟨37⟩) (fun w => (w l).r64 ⟨37⟩ = u216 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k216] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u216, r208 ht (by decide) l, r124 ht (by decide) l] <;> rfl
theorem k217 : flashAttention[217]? = some (mad_wide_s32 ⟨38⟩ (.reg ⟨236⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r217 (r : Reach c a s) (h : 217 < a ∧ a ≤ 249) (l : Fin 32) :
    (s.warp l).r64 ⟨38⟩ = u217 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 217) (hi := 249) (wr64 ⟨38⟩) (fun w => (w l).r64 ⟨38⟩ = u217 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k217] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u217, r209 ht (by decide) l, r124 ht (by decide) l] <;> rfl
theorem k218 : flashAttention[218]? = some (mad_wide_s32 ⟨39⟩ (.reg ⟨237⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r218 (r : Reach c a s) (h : 218 < a ∧ a ≤ 251) (l : Fin 32) :
    (s.warp l).r64 ⟨39⟩ = u218 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 218) (hi := 251) (wr64 ⟨39⟩) (fun w => (w l).r64 ⟨39⟩ = u218 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k218] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u218, r210 ht (by decide) l, r124 ht (by decide) l] <;> rfl
theorem k219 : flashAttention[219]? = some (mul_lo_s32 ⟨238⟩ (.reg ⟨222⟩) (.reg ⟨92⟩)) := rfl
theorem r219 (r : Reach c a s) (h : 219 < a ∧ a ≤ 227) (l : Fin 32) :
    (s.warp l).r32 ⟨238⟩ = u219 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 219) (hi := 227) (Instr.wr32 ⟨238⟩) (fun w => (w l).r32 ⟨238⟩ = u219 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k219] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u219, r0 ht (by decide) l, r195 ht (by decide) l] <;> rfl
theorem k220 : flashAttention[220]? = some (mul_lo_s32 ⟨239⟩ (.reg ⟨223⟩) (.reg ⟨92⟩)) := rfl
theorem r220 (r : Reach c a s) (h : 220 < a ∧ a ≤ 228) (l : Fin 32) :
    (s.warp l).r32 ⟨239⟩ = u220 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 220) (hi := 228) (Instr.wr32 ⟨239⟩) (fun w => (w l).r32 ⟨239⟩ = u220 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k220] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u220, r0 ht (by decide) l, r196 ht (by decide) l] <;> rfl
theorem k221 : flashAttention[221]? = some (mul_lo_s32 ⟨240⟩ (.reg ⟨224⟩) (.reg ⟨92⟩)) := rfl
theorem r221 (r : Reach c a s) (h : 221 < a ∧ a ≤ 229) (l : Fin 32) :
    (s.warp l).r32 ⟨240⟩ = u221 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 221) (hi := 229) (Instr.wr32 ⟨240⟩) (fun w => (w l).r32 ⟨240⟩ = u221 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k221] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u221, r0 ht (by decide) l, r197 ht (by decide) l] <;> rfl
theorem k222 : flashAttention[222]? = some (mul_lo_s32 ⟨241⟩ (.reg ⟨225⟩) (.reg ⟨92⟩)) := rfl
theorem r222 (r : Reach c a s) (h : 222 < a ∧ a ≤ 230) (l : Fin 32) :
    (s.warp l).r32 ⟨241⟩ = u222 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 222) (hi := 230) (Instr.wr32 ⟨241⟩) (fun w => (w l).r32 ⟨241⟩ = u222 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k222] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u222, r0 ht (by decide) l, r198 ht (by decide) l] <;> rfl
theorem k223 : flashAttention[223]? = some (mul_lo_s32 ⟨242⟩ (.reg ⟨226⟩) (.reg ⟨92⟩)) := rfl
theorem r223 (r : Reach c a s) (h : 223 < a ∧ a ≤ 231) (l : Fin 32) :
    (s.warp l).r32 ⟨242⟩ = u223 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 223) (hi := 231) (Instr.wr32 ⟨242⟩) (fun w => (w l).r32 ⟨242⟩ = u223 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k223] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u223, r0 ht (by decide) l, r199 ht (by decide) l] <;> rfl
theorem k224 : flashAttention[224]? = some (mul_lo_s32 ⟨243⟩ (.reg ⟨227⟩) (.reg ⟨92⟩)) := rfl
theorem r224 (r : Reach c a s) (h : 224 < a ∧ a ≤ 232) (l : Fin 32) :
    (s.warp l).r32 ⟨243⟩ = u224 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 224) (hi := 232) (Instr.wr32 ⟨243⟩) (fun w => (w l).r32 ⟨243⟩ = u224 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k224] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u224, r200 ht (by decide) l, r0 ht (by decide) l] <;> rfl
theorem k225 : flashAttention[225]? = some (mul_lo_s32 ⟨244⟩ (.reg ⟨228⟩) (.reg ⟨92⟩)) := rfl
theorem r225 (r : Reach c a s) (h : 225 < a ∧ a ≤ 233) (l : Fin 32) :
    (s.warp l).r32 ⟨244⟩ = u225 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 225) (hi := 233) (Instr.wr32 ⟨244⟩) (fun w => (w l).r32 ⟨244⟩ = u225 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k225] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u225, r0 ht (by decide) l, r201 ht (by decide) l] <;> rfl
theorem k226 : flashAttention[226]? = some (mul_lo_s32 ⟨245⟩ (.reg ⟨229⟩) (.reg ⟨92⟩)) := rfl
theorem r226 (r : Reach c a s) (h : 226 < a ∧ a ≤ 234) (l : Fin 32) :
    (s.warp l).r32 ⟨245⟩ = u226 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 226) (hi := 234) (Instr.wr32 ⟨245⟩) (fun w => (w l).r32 ⟨245⟩ = u226 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k226] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u226, r0 ht (by decide) l, r202 ht (by decide) l] <;> rfl
theorem k227 : flashAttention[227]? = some (mad_wide_s32 ⟨40⟩ (.reg ⟨238⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r227 (r : Reach c a s) (h : 227 < a ∧ a ≤ 254) (l : Fin 32) :
    (s.warp l).r64 ⟨40⟩ = u227 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 227) (hi := 254) (wr64 ⟨40⟩) (fun w => (w l).r64 ⟨40⟩ = u227 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k227] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u227, r144 ht (by decide) l, r219 ht (by decide) l] <;> rfl
theorem k228 : flashAttention[228]? = some (mad_wide_s32 ⟨41⟩ (.reg ⟨239⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r228 (r : Reach c a s) (h : 228 < a ∧ a ≤ 256) (l : Fin 32) :
    (s.warp l).r64 ⟨41⟩ = u228 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 228) (hi := 256) (wr64 ⟨41⟩) (fun w => (w l).r64 ⟨41⟩ = u228 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k228] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u228, r144 ht (by decide) l, r220 ht (by decide) l] <;> rfl
theorem k229 : flashAttention[229]? = some (mad_wide_s32 ⟨42⟩ (.reg ⟨240⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r229 (r : Reach c a s) (h : 229 < a ∧ a ≤ 258) (l : Fin 32) :
    (s.warp l).r64 ⟨42⟩ = u229 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 229) (hi := 258) (wr64 ⟨42⟩) (fun w => (w l).r64 ⟨42⟩ = u229 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k229] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u229, r144 ht (by decide) l, r221 ht (by decide) l] <;> rfl
theorem k230 : flashAttention[230]? = some (mad_wide_s32 ⟨43⟩ (.reg ⟨241⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r230 (r : Reach c a s) (h : 230 < a ∧ a ≤ 260) (l : Fin 32) :
    (s.warp l).r64 ⟨43⟩ = u230 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 230) (hi := 260) (wr64 ⟨43⟩) (fun w => (w l).r64 ⟨43⟩ = u230 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k230] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u230, r144 ht (by decide) l, r222 ht (by decide) l] <;> rfl
theorem k231 : flashAttention[231]? = some (mad_wide_s32 ⟨44⟩ (.reg ⟨242⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r231 (r : Reach c a s) (h : 231 < a ∧ a ≤ 262) (l : Fin 32) :
    (s.warp l).r64 ⟨44⟩ = u231 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 231) (hi := 262) (wr64 ⟨44⟩) (fun w => (w l).r64 ⟨44⟩ = u231 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k231] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u231, r144 ht (by decide) l, r223 ht (by decide) l] <;> rfl
theorem k232 : flashAttention[232]? = some (mad_wide_s32 ⟨45⟩ (.reg ⟨243⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r232 (r : Reach c a s) (h : 232 < a ∧ a ≤ 264) (l : Fin 32) :
    (s.warp l).r64 ⟨45⟩ = u232 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 232) (hi := 264) (wr64 ⟨45⟩) (fun w => (w l).r64 ⟨45⟩ = u232 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k232] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u232, r224 ht (by decide) l, r144 ht (by decide) l] <;> rfl
theorem k233 : flashAttention[233]? = some (mad_wide_s32 ⟨46⟩ (.reg ⟨244⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r233 (r : Reach c a s) (h : 233 < a ∧ a ≤ 266) (l : Fin 32) :
    (s.warp l).r64 ⟨46⟩ = u233 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 233) (hi := 266) (wr64 ⟨46⟩) (fun w => (w l).r64 ⟨46⟩ = u233 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k233] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u233, r144 ht (by decide) l, r225 ht (by decide) l] <;> rfl
theorem k234 : flashAttention[234]? = some (mad_wide_s32 ⟨47⟩ (.reg ⟨245⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r234 (r : Reach c a s) (h : 234 < a ∧ a ≤ 268) (l : Fin 32) :
    (s.warp l).r64 ⟨47⟩ = u234 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 234) (hi := 268) (wr64 ⟨47⟩) (fun w => (w l).r64 ⟨47⟩ = u234 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k234] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u234, r144 ht (by decide) l, r226 ht (by decide) l] <;> rfl
theorem k235 : flashAttention[235]? = some (add_s32 ⟨142⟩ (.reg ⟨17⟩) 16384) := rfl
theorem r235 (r : Reach c a s) (h : 235 < a ∧ a ≤ 237) (l : Fin 32) :
    (s.warp l).r32 ⟨142⟩ = u235 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 235) (hi := 237) (Instr.wr32 ⟨142⟩) (fun w => (w l).r32 ⟨142⟩ = u235 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k235] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u235, r157 ht (by decide) l] <;> rfl
theorem k238 : flashAttention[238]? = some (add_s32 ⟨144⟩ (.reg ⟨17⟩) 18432) := rfl
theorem r238 (r : Reach c a s) (h : 238 < a ∧ a ≤ 239) (l : Fin 32) :
    (s.warp l).r32 ⟨144⟩ = u238 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 238) (hi := 239) (Instr.wr32 ⟨144⟩) (fun w => (w l).r32 ⟨144⟩ = u238 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k238] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u238, r157 ht (by decide) l] <;> rfl
theorem k240 : flashAttention[240]? = some (add_s32 ⟨145⟩ (.reg ⟨17⟩) 20480) := rfl
theorem r240 (r : Reach c a s) (h : 240 < a ∧ a ≤ 241) (l : Fin 32) :
    (s.warp l).r32 ⟨145⟩ = u240 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 240) (hi := 241) (Instr.wr32 ⟨145⟩) (fun w => (w l).r32 ⟨145⟩ = u240 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k240] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u240, r157 ht (by decide) l] <;> rfl
theorem k242 : flashAttention[242]? = some (add_s32 ⟨146⟩ (.reg ⟨17⟩) 22528) := rfl
theorem r242 (r : Reach c a s) (h : 242 < a ∧ a ≤ 243) (l : Fin 32) :
    (s.warp l).r32 ⟨146⟩ = u242 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 242) (hi := 243) (Instr.wr32 ⟨146⟩) (fun w => (w l).r32 ⟨146⟩ = u242 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k242] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u242, r157 ht (by decide) l] <;> rfl
theorem k244 : flashAttention[244]? = some (add_s32 ⟨147⟩ (.reg ⟨17⟩) 24576) := rfl
theorem r244 (r : Reach c a s) (h : 244 < a ∧ a ≤ 245) (l : Fin 32) :
    (s.warp l).r32 ⟨147⟩ = u244 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 244) (hi := 245) (Instr.wr32 ⟨147⟩) (fun w => (w l).r32 ⟨147⟩ = u244 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k244] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u244, r157 ht (by decide) l] <;> rfl
theorem k246 : flashAttention[246]? = some (add_s32 ⟨148⟩ (.reg ⟨17⟩) 26624) := rfl
theorem r246 (r : Reach c a s) (h : 246 < a ∧ a ≤ 247) (l : Fin 32) :
    (s.warp l).r32 ⟨148⟩ = u246 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 246) (hi := 247) (Instr.wr32 ⟨148⟩) (fun w => (w l).r32 ⟨148⟩ = u246 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k246] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u246, r157 ht (by decide) l] <;> rfl
theorem k248 : flashAttention[248]? = some (add_s32 ⟨149⟩ (.reg ⟨17⟩) 28672) := rfl
theorem r248 (r : Reach c a s) (h : 248 < a ∧ a ≤ 249) (l : Fin 32) :
    (s.warp l).r32 ⟨149⟩ = u248 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 248) (hi := 249) (Instr.wr32 ⟨149⟩) (fun w => (w l).r32 ⟨149⟩ = u248 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k248] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u248, r157 ht (by decide) l] <;> rfl
theorem k250 : flashAttention[250]? = some (add_s32 ⟨150⟩ (.reg ⟨17⟩) 30720) := rfl
theorem r250 (r : Reach c a s) (h : 250 < a ∧ a ≤ 251) (l : Fin 32) :
    (s.warp l).r32 ⟨150⟩ = u250 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 250) (hi := 251) (Instr.wr32 ⟨150⟩) (fun w => (w l).r32 ⟨150⟩ = u250 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k250] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u250, r157 ht (by decide) l] <;> rfl
theorem k253 : flashAttention[253]? = some (add_s32 ⟨151⟩ (.reg ⟨17⟩) 49152) := rfl
theorem r253 (r : Reach c a s) (h : 253 < a ∧ a ≤ 254) (l : Fin 32) :
    (s.warp l).r32 ⟨151⟩ = u253 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 253) (hi := 254) (Instr.wr32 ⟨151⟩) (fun w => (w l).r32 ⟨151⟩ = u253 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k253] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u253, r157 ht (by decide) l] <;> rfl
theorem k255 : flashAttention[255]? = some (add_s32 ⟨152⟩ (.reg ⟨17⟩) 51200) := rfl
theorem r255 (r : Reach c a s) (h : 255 < a ∧ a ≤ 256) (l : Fin 32) :
    (s.warp l).r32 ⟨152⟩ = u255 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 255) (hi := 256) (Instr.wr32 ⟨152⟩) (fun w => (w l).r32 ⟨152⟩ = u255 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k255] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u255, r157 ht (by decide) l] <;> rfl
theorem k257 : flashAttention[257]? = some (add_s32 ⟨153⟩ (.reg ⟨17⟩) 53248) := rfl
theorem r257 (r : Reach c a s) (h : 257 < a ∧ a ≤ 258) (l : Fin 32) :
    (s.warp l).r32 ⟨153⟩ = u257 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 257) (hi := 258) (Instr.wr32 ⟨153⟩) (fun w => (w l).r32 ⟨153⟩ = u257 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k257] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u257, r157 ht (by decide) l] <;> rfl
theorem k259 : flashAttention[259]? = some (add_s32 ⟨154⟩ (.reg ⟨17⟩) 55296) := rfl
theorem r259 (r : Reach c a s) (h : 259 < a ∧ a ≤ 260) (l : Fin 32) :
    (s.warp l).r32 ⟨154⟩ = u259 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 259) (hi := 260) (Instr.wr32 ⟨154⟩) (fun w => (w l).r32 ⟨154⟩ = u259 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k259] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u259, r157 ht (by decide) l] <;> rfl
theorem k261 : flashAttention[261]? = some (add_s32 ⟨155⟩ (.reg ⟨17⟩) 57344) := rfl
theorem r261 (r : Reach c a s) (h : 261 < a ∧ a ≤ 262) (l : Fin 32) :
    (s.warp l).r32 ⟨155⟩ = u261 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 261) (hi := 262) (Instr.wr32 ⟨155⟩) (fun w => (w l).r32 ⟨155⟩ = u261 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k261] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u261, r157 ht (by decide) l] <;> rfl
theorem k263 : flashAttention[263]? = some (add_s32 ⟨156⟩ (.reg ⟨17⟩) 59392) := rfl
theorem r263 (r : Reach c a s) (h : 263 < a ∧ a ≤ 264) (l : Fin 32) :
    (s.warp l).r32 ⟨156⟩ = u263 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 263) (hi := 264) (Instr.wr32 ⟨156⟩) (fun w => (w l).r32 ⟨156⟩ = u263 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k263] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u263, r157 ht (by decide) l] <;> rfl
theorem k265 : flashAttention[265]? = some (add_s32 ⟨157⟩ (.reg ⟨17⟩) 61440) := rfl
theorem r265 (r : Reach c a s) (h : 265 < a ∧ a ≤ 266) (l : Fin 32) :
    (s.warp l).r32 ⟨157⟩ = u265 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 265) (hi := 266) (Instr.wr32 ⟨157⟩) (fun w => (w l).r32 ⟨157⟩ = u265 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k265] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u265, r157 ht (by decide) l] <;> rfl
theorem k267 : flashAttention[267]? = some (add_s32 ⟨158⟩ (.reg ⟨17⟩) 63488) := rfl
theorem r267 (r : Reach c a s) (h : 267 < a ∧ a ≤ 268) (l : Fin 32) :
    (s.warp l).r32 ⟨158⟩ = u267 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 267) (hi := 268) (Instr.wr32 ⟨158⟩) (fun w => (w l).r32 ⟨158⟩ = u267 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k267] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u267, r157 ht (by decide) l] <;> rfl
theorem k271 : flashAttention[271]? = some (ld_param_b32 ⟨93⟩ 9) := rfl
theorem r271 (r : Reach c a s) (h : 271 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨93⟩ = u271 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 271) (hi := 1863) (Instr.wr32 ⟨93⟩) (fun w => (w l).r32 ⟨93⟩ = u271 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k271] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u271] <;> rfl
theorem k272 : flashAttention[272]? = some (ld_param_b64 ⟨7⟩ 3) := rfl
theorem r272 (r : Reach c a s) (h : 272 < a ∧ a ≤ 545) (l : Fin 32) :
    (s.warp l).r64 ⟨7⟩ = u272 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 272) (hi := 545) (wr64 ⟨7⟩) (fun w => (w l).r64 ⟨7⟩ = u272 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k272] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u272] <;> rfl
theorem k274 : flashAttention[274]? = some (cvt_s64_s32 ⟨1⟩ (.reg ⟨164⟩)) := rfl
theorem r274 (r : Reach c a s) (h : 274 < a ∧ a ≤ 544) (l : Fin 32) :
    (s.warp l).r64 ⟨1⟩ = u274 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 274) (hi := 544) (wr64 ⟨1⟩) (fun w => (w l).r64 ⟨1⟩ = u274 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k274] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u274, r12 ht (by decide) l] <;> rfl
theorem k275 : flashAttention[275]? = some (cvt_u64_u32 ⟨2⟩ (.reg ⟨195⟩)) := rfl
theorem r275 (r : Reach c a s) (h : 275 < a ∧ a ≤ 546) (l : Fin 32) :
    (s.warp l).r64 ⟨2⟩ = u275 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 275) (hi := 546) (wr64 ⟨2⟩) (fun w => (w l).r64 ⟨2⟩ = u275 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k275] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u275, r56 ht (by decide) l] <;> rfl
theorem k439 : flashAttention[439]? = some (and_b32 ⟨310⟩ (.reg ⟨3⟩) 7) := rfl
theorem r439 (r : Reach c a s) (h : 439 < a ∧ a ≤ 443) (l : Fin 32) :
    (s.warp l).r32 ⟨310⟩ = u439 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 439) (hi := 443) (Instr.wr32 ⟨310⟩) (fun w => (w l).r32 ⟨310⟩ = u439 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k439] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u439, r32 ht (by decide) l] <;> rfl
theorem k440 : flashAttention[440]? = some (shl_b32 ⟨311⟩ (.reg ⟨310⟩) 8) := rfl
theorem r440 (r : Reach c a s) (h : 440 < a ∧ a ≤ 446) (l : Fin 32) :
    (s.warp l).r32 ⟨311⟩ = u440 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 440) (hi := 446) (Instr.wr32 ⟨311⟩) (fun w => (w l).r32 ⟨311⟩ = u440 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k440] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u440, r439 ht (by decide) l] <;> rfl
theorem k441 : flashAttention[441]? = some (and_b32 ⟨312⟩ (.reg ⟨3⟩) 96) := rfl
theorem r441 (r : Reach c a s) (h : 441 < a ∧ a ≤ 557) (l : Fin 32) :
    (s.warp l).r32 ⟨312⟩ = u441 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 441) (hi := 557) (Instr.wr32 ⟨312⟩) (fun w => (w l).r32 ⟨312⟩ = u441 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k441] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u441, r32 ht (by decide) l] <;> rfl
theorem k442 : flashAttention[442]? = some (shl_b32 ⟨313⟩ (.reg ⟨312⟩) 6) := rfl
theorem r442 (r : Reach c a s) (h : 442 < a ∧ a ≤ 446) (l : Fin 32) :
    (s.warp l).r32 ⟨313⟩ = u442 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 442) (hi := 446) (Instr.wr32 ⟨313⟩) (fun w => (w l).r32 ⟨313⟩ = u442 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k442] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u442, r441 ht (by decide) l] <;> rfl
theorem k443 : flashAttention[443]? = some (shl_b32 ⟨314⟩ (.reg ⟨310⟩) 4) := rfl
theorem r443 (r : Reach c a s) (h : 443 < a ∧ a ≤ 561) (l : Fin 32) :
    (s.warp l).r32 ⟨314⟩ = u443 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 443) (hi := 561) (Instr.wr32 ⟨314⟩) (fun w => (w l).r32 ⟨314⟩ = u443 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k443] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u443, r439 ht (by decide) l] <;> rfl
theorem k444 : flashAttention[444]? = some (and_b32 ⟨315⟩ (.reg ⟨3⟩) 24) := rfl
theorem r444 (r : Reach c a s) (h : 444 < a ∧ a ≤ 494) (l : Fin 32) :
    (s.warp l).r32 ⟨315⟩ = u444 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 444) (hi := 494) (Instr.wr32 ⟨315⟩) (fun w => (w l).r32 ⟨315⟩ = u444 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k444] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u444, r32 ht (by decide) l] <;> rfl
theorem k445 : flashAttention[445]? = some (shl_b32 ⟨316⟩ (.reg ⟨315⟩) 1) := rfl
theorem r445 (r : Reach c a s) (h : 445 < a ∧ a ≤ 447) (l : Fin 32) :
    (s.warp l).r32 ⟨316⟩ = u445 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 445) (hi := 447) (Instr.wr32 ⟨316⟩) (fun w => (w l).r32 ⟨316⟩ = u445 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k445] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u445, r444 ht (by decide) l] <;> rfl
theorem k446 : flashAttention[446]? = some (or_b32 ⟨317⟩ (.reg ⟨311⟩) (.reg ⟨313⟩)) := rfl
theorem r446 (r : Reach c a s) (h : 446 < a ∧ a ≤ 448) (l : Fin 32) :
    (s.warp l).r32 ⟨317⟩ = u446 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 446) (hi := 448) (Instr.wr32 ⟨317⟩) (fun w => (w l).r32 ⟨317⟩ = u446 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k446] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u446, r440 ht (by decide) l, r442 ht (by decide) l] <;> rfl
theorem k447 : flashAttention[447]? = some (xor_b32 ⟨318⟩ (.reg ⟨314⟩) (.reg ⟨316⟩)) := rfl
theorem r447 (r : Reach c a s) (h : 447 < a ∧ a ≤ 448) (l : Fin 32) :
    (s.warp l).r32 ⟨318⟩ = u447 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 447) (hi := 448) (Instr.wr32 ⟨318⟩) (fun w => (w l).r32 ⟨318⟩ = u447 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k447] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u447, r443 ht (by decide) l, r445 ht (by decide) l] <;> rfl

end FA
--- AGENT
