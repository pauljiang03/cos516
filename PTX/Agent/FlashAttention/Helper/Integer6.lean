import Agent.FlashAttention.Helper.Integer5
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
theorem k1723 : flashAttention[1723]? = some (mul_lo_s32 ⟨1319⟩ (.reg ⟨1247⟩) (.reg ⟨93⟩)) := rfl
theorem r1723 (r : Reach c a s) (h : 1723 < a ∧ a ≤ 1731) (l : Fin 32) :
    (s.warp l).r32 ⟨1319⟩ = u1723 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1723) (hi := 1731) (Instr.wr32 ⟨1319⟩) (fun w => (w l).r32 ⟨1319⟩ = u1723 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1723] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1723, r1651 ht (by decide) l, r271 ht (by decide) l] <;> rfl
theorem k1724 : flashAttention[1724]? = some (mul_lo_s32 ⟨1320⟩ (.reg ⟨1248⟩) (.reg ⟨93⟩)) := rfl
theorem r1724 (r : Reach c a s) (h : 1724 < a ∧ a ≤ 1732) (l : Fin 32) :
    (s.warp l).r32 ⟨1320⟩ = u1724 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1724) (hi := 1732) (Instr.wr32 ⟨1320⟩) (fun w => (w l).r32 ⟨1320⟩ = u1724 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1724] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1724, r1652 ht (by decide) l, r271 ht (by decide) l] <;> rfl
theorem k1725 : flashAttention[1725]? = some (mul_lo_s32 ⟨1321⟩ (.reg ⟨1249⟩) (.reg ⟨93⟩)) := rfl
theorem r1725 (r : Reach c a s) (h : 1725 < a ∧ a ≤ 1733) (l : Fin 32) :
    (s.warp l).r32 ⟨1321⟩ = u1725 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1725) (hi := 1733) (Instr.wr32 ⟨1321⟩) (fun w => (w l).r32 ⟨1321⟩ = u1725 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1725] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1725, r1653 ht (by decide) l, r271 ht (by decide) l] <;> rfl
theorem k1726 : flashAttention[1726]? = some (mul_lo_s32 ⟨1322⟩ (.reg ⟨1250⟩) (.reg ⟨93⟩)) := rfl
theorem r1726 (r : Reach c a s) (h : 1726 < a ∧ a ≤ 1734) (l : Fin 32) :
    (s.warp l).r32 ⟨1322⟩ = u1726 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1726) (hi := 1734) (Instr.wr32 ⟨1322⟩) (fun w => (w l).r32 ⟨1322⟩ = u1726 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1726] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1726, r1654 ht (by decide) l, r271 ht (by decide) l] <;> rfl
theorem k1727 : flashAttention[1727]? = some (mul_lo_s32 ⟨1323⟩ (.reg ⟨1251⟩) (.reg ⟨93⟩)) := rfl
theorem r1727 (r : Reach c a s) (h : 1727 < a ∧ a ≤ 1735) (l : Fin 32) :
    (s.warp l).r32 ⟨1323⟩ = u1727 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1727) (hi := 1735) (Instr.wr32 ⟨1323⟩) (fun w => (w l).r32 ⟨1323⟩ = u1727 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1727] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1727, r271 ht (by decide) l, r1655 ht (by decide) l] <;> rfl
theorem k1728 : flashAttention[1728]? = some (mul_lo_s32 ⟨1324⟩ (.reg ⟨1252⟩) (.reg ⟨93⟩)) := rfl
theorem r1728 (r : Reach c a s) (h : 1728 < a ∧ a ≤ 1736) (l : Fin 32) :
    (s.warp l).r32 ⟨1324⟩ = u1728 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1728) (hi := 1736) (Instr.wr32 ⟨1324⟩) (fun w => (w l).r32 ⟨1324⟩ = u1728 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1728] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1728, r1656 ht (by decide) l, r271 ht (by decide) l] <;> rfl
theorem k1729 : flashAttention[1729]? = some (mul_lo_s32 ⟨1325⟩ (.reg ⟨1253⟩) (.reg ⟨93⟩)) := rfl
theorem r1729 (r : Reach c a s) (h : 1729 < a ∧ a ≤ 1737) (l : Fin 32) :
    (s.warp l).r32 ⟨1325⟩ = u1729 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1729) (hi := 1737) (Instr.wr32 ⟨1325⟩) (fun w => (w l).r32 ⟨1325⟩ = u1729 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1729] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1729, r1657 ht (by decide) l, r271 ht (by decide) l] <;> rfl
theorem k1730 : flashAttention[1730]? = some (mul_lo_s32 ⟨1326⟩ (.reg ⟨1254⟩) (.reg ⟨93⟩)) := rfl
theorem r1730 (r : Reach c a s) (h : 1730 < a ∧ a ≤ 1738) (l : Fin 32) :
    (s.warp l).r32 ⟨1326⟩ = u1730 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1730) (hi := 1738) (Instr.wr32 ⟨1326⟩) (fun w => (w l).r32 ⟨1326⟩ = u1730 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1730] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1730, r1658 ht (by decide) l, r271 ht (by decide) l] <;> rfl
theorem k1731 : flashAttention[1731]? = some (mad_wide_s32 ⟨83⟩ (.reg ⟨1319⟩) 2 (.reg ⟨6⟩)) := rfl
theorem r1731 (r : Reach c a s) (h : 1731 < a ∧ a ≤ 1791) (l : Fin 32) :
    (s.warp l).r64 ⟨83⟩ = u1731 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1731) (hi := 1791) (wr64 ⟨83⟩) (fun w => (w l).r64 ⟨83⟩ = u1731 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1731] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1731, r547 ht (by decide) l, r1723 ht (by decide) l] <;> rfl
theorem k1732 : flashAttention[1732]? = some (mad_wide_s32 ⟨84⟩ (.reg ⟨1320⟩) 2 (.reg ⟨6⟩)) := rfl
theorem r1732 (r : Reach c a s) (h : 1732 < a ∧ a ≤ 1792) (l : Fin 32) :
    (s.warp l).r64 ⟨84⟩ = u1732 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1732) (hi := 1792) (wr64 ⟨84⟩) (fun w => (w l).r64 ⟨84⟩ = u1732 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1732] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1732, r547 ht (by decide) l, r1724 ht (by decide) l] <;> rfl
theorem k1733 : flashAttention[1733]? = some (mad_wide_s32 ⟨85⟩ (.reg ⟨1321⟩) 2 (.reg ⟨6⟩)) := rfl
theorem r1733 (r : Reach c a s) (h : 1733 < a ∧ a ≤ 1793) (l : Fin 32) :
    (s.warp l).r64 ⟨85⟩ = u1733 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1733) (hi := 1793) (wr64 ⟨85⟩) (fun w => (w l).r64 ⟨85⟩ = u1733 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1733] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1733, r547 ht (by decide) l, r1725 ht (by decide) l] <;> rfl
theorem k1734 : flashAttention[1734]? = some (mad_wide_s32 ⟨86⟩ (.reg ⟨1322⟩) 2 (.reg ⟨6⟩)) := rfl
theorem r1734 (r : Reach c a s) (h : 1734 < a ∧ a ≤ 1794) (l : Fin 32) :
    (s.warp l).r64 ⟨86⟩ = u1734 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1734) (hi := 1794) (wr64 ⟨86⟩) (fun w => (w l).r64 ⟨86⟩ = u1734 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1734] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1734, r547 ht (by decide) l, r1726 ht (by decide) l] <;> rfl
theorem k1735 : flashAttention[1735]? = some (mad_wide_s32 ⟨87⟩ (.reg ⟨1323⟩) 2 (.reg ⟨6⟩)) := rfl
theorem r1735 (r : Reach c a s) (h : 1735 < a ∧ a ≤ 1795) (l : Fin 32) :
    (s.warp l).r64 ⟨87⟩ = u1735 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1735) (hi := 1795) (wr64 ⟨87⟩) (fun w => (w l).r64 ⟨87⟩ = u1735 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1735] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1735, r547 ht (by decide) l, r1727 ht (by decide) l] <;> rfl
theorem k1736 : flashAttention[1736]? = some (mad_wide_s32 ⟨88⟩ (.reg ⟨1324⟩) 2 (.reg ⟨6⟩)) := rfl
theorem r1736 (r : Reach c a s) (h : 1736 < a ∧ a ≤ 1796) (l : Fin 32) :
    (s.warp l).r64 ⟨88⟩ = u1736 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1736) (hi := 1796) (wr64 ⟨88⟩) (fun w => (w l).r64 ⟨88⟩ = u1736 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1736] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1736, r1728 ht (by decide) l, r547 ht (by decide) l] <;> rfl
theorem k1737 : flashAttention[1737]? = some (mad_wide_s32 ⟨89⟩ (.reg ⟨1325⟩) 2 (.reg ⟨6⟩)) := rfl
theorem r1737 (r : Reach c a s) (h : 1737 < a ∧ a ≤ 1797) (l : Fin 32) :
    (s.warp l).r64 ⟨89⟩ = u1737 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1737) (hi := 1797) (wr64 ⟨89⟩) (fun w => (w l).r64 ⟨89⟩ = u1737 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1737] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1737, r1729 ht (by decide) l, r547 ht (by decide) l] <;> rfl
theorem k1738 : flashAttention[1738]? = some (mad_wide_s32 ⟨90⟩ (.reg ⟨1326⟩) 2 (.reg ⟨6⟩)) := rfl
theorem r1738 (r : Reach c a s) (h : 1738 < a ∧ a ≤ 1798) (l : Fin 32) :
    (s.warp l).r64 ⟨90⟩ = u1738 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1738) (hi := 1798) (wr64 ⟨90⟩) (fun w => (w l).r64 ⟨90⟩ = u1738 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr64 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1738] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1738, r1730 ht (by decide) l, r547 ht (by decide) l] <;> rfl

end FA
--- AGENT
