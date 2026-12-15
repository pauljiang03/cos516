import Agent.FlashAttention.Helper.Carried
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
theorem k907 : flashAttention[907]? = some (shl_b32 ⟨859⟩ (.reg ⟨1360⟩) 14) := rfl
theorem r907 (r : Reach c a s) (h : 907 < a ∧ a ≤ 908) (l : Fin 32) :
    (s.warp l).r32 ⟨859⟩ = u907 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 907) (hi := 908) (fun i => Instr.wr32 ⟨859⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨859⟩ = u907 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k907] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u907, r904 ht (by decide) l] <;> rfl
theorem k908 : flashAttention[908]? = some (add_s32 ⟨860⟩ (.reg ⟨220⟩) (.reg ⟨859⟩)) := rfl
theorem r908 (r : Reach c a s) (h : 908 < a ∧ a ≤ 1391) (l : Fin 32) :
    (s.warp l).r32 ⟨860⟩ = u908 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 908) (hi := 1391) (fun i => Instr.wr32 ⟨860⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨860⟩ = u908 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k908] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u908, r907 ht (by decide) l, r156 ht (by decide) l] <;> rfl
theorem k909 : flashAttention[909]? = some (add_s32 ⟨861⟩ (.reg ⟨860⟩) (.reg ⟨19⟩)) := rfl
theorem r909 (r : Reach c a s) (h : 909 < a ∧ a ≤ 913) (l : Fin 32) :
    (s.warp l).r32 ⟨861⟩ = u909 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 909) (hi := 913) (fun i => Instr.wr32 ⟨861⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨861⟩ = u909 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k909] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u909, r448 ht (by decide) l, r908 ht (by decide) l] <;> rfl
theorem k914 : flashAttention[914]? = some (add_s32 ⟨862⟩ (.reg ⟨860⟩) (.reg ⟨20⟩)) := rfl
theorem r914 (r : Reach c a s) (h : 914 < a ∧ a ≤ 918) (l : Fin 32) :
    (s.warp l).r32 ⟨862⟩ = u914 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 914) (hi := 918) (fun i => Instr.wr32 ⟨862⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨862⟩ = u914 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k914] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u914, r449 ht (by decide) l, r908 ht (by decide) l] <;> rfl
theorem k1386 : flashAttention[1386]? = some (add_s32 ⟨1087⟩ (.reg ⟨860⟩) (.reg ⟨73⟩)) := rfl
theorem r1386 (r : Reach c a s) (h : 1386 < a ∧ a ≤ 1390) (l : Fin 32) :
    (s.warp l).r32 ⟨1087⟩ = u1386 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1386) (hi := 1390) (fun i => Instr.wr32 ⟨1087⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1087⟩ = u1386 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1386] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1386, r908 ht (by decide) l, r542 ht (by decide) l] <;> rfl
theorem k1391 : flashAttention[1391]? = some (add_s32 ⟨1088⟩ (.reg ⟨860⟩) (.reg ⟨74⟩)) := rfl
theorem r1391 (r : Reach c a s) (h : 1391 < a ∧ a ≤ 1395) (l : Fin 32) :
    (s.warp l).r32 ⟨1088⟩ = u1391 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1391) (hi := 1395) (fun i => Instr.wr32 ⟨1088⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1088⟩ = u1391 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1391] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1391, r908 ht (by decide) l, r543 ht (by decide) l] <;> rfl
theorem k1570 : flashAttention[1570]? = some (shl_b32 ⟨1187⟩ (.reg ⟨89⟩) 6) := rfl
theorem r1570 (r : Reach c a s) (h : 1570 < a ∧ a ≤ 1578) (l : Fin 32) :
    (s.warp l).r32 ⟨1187⟩ = u1570 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1570) (hi := 1578) (fun i => Instr.wr32 ⟨1187⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1187⟩ = u1570 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1570] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1570, r1569 ht (by decide) l] <;> rfl
theorem k1571 : flashAttention[1571]? = some (or_b32 ⟨1188⟩ (.reg ⟨1187⟩) (.reg ⟨4⟩)) := rfl
theorem r1571 (r : Reach c a s) (h : 1571 < a ∧ a ≤ 1595) (l : Fin 32) :
    (s.warp l).r32 ⟨1188⟩ = u1571 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1571) (hi := 1595) (fun i => Instr.wr32 ⟨1188⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1188⟩ = u1571 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1571] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1571, r1570 ht (by decide) l, r34 ht (by decide) l] <;> rfl
theorem k1572 : flashAttention[1572]? = some (or_b32 ⟨1189⟩ (.reg ⟨1187⟩) (.reg ⟨5⟩)) := rfl
theorem r1572 (r : Reach c a s) (h : 1572 < a ∧ a ≤ 1596) (l : Fin 32) :
    (s.warp l).r32 ⟨1189⟩ = u1572 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1572) (hi := 1596) (fun i => Instr.wr32 ⟨1189⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1189⟩ = u1572 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1572] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1572, r1570 ht (by decide) l, r35 ht (by decide) l] <;> rfl
theorem k1573 : flashAttention[1573]? = some (or_b32 ⟨1190⟩ (.reg ⟨1187⟩) (.reg ⟨6⟩)) := rfl
theorem r1573 (r : Reach c a s) (h : 1573 < a ∧ a ≤ 1597) (l : Fin 32) :
    (s.warp l).r32 ⟨1190⟩ = u1573 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1573) (hi := 1597) (fun i => Instr.wr32 ⟨1190⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1190⟩ = u1573 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1573] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1573, r1570 ht (by decide) l, r36 ht (by decide) l] <;> rfl
theorem k1574 : flashAttention[1574]? = some (or_b32 ⟨1191⟩ (.reg ⟨1187⟩) (.reg ⟨7⟩)) := rfl
theorem r1574 (r : Reach c a s) (h : 1574 < a ∧ a ≤ 1598) (l : Fin 32) :
    (s.warp l).r32 ⟨1191⟩ = u1574 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1574) (hi := 1598) (fun i => Instr.wr32 ⟨1191⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1191⟩ = u1574 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1574] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1574, r1570 ht (by decide) l, r37 ht (by decide) l] <;> rfl
theorem k1575 : flashAttention[1575]? = some (or_b32 ⟨1192⟩ (.reg ⟨1187⟩) (.reg ⟨8⟩)) := rfl
theorem r1575 (r : Reach c a s) (h : 1575 < a ∧ a ≤ 1599) (l : Fin 32) :
    (s.warp l).r32 ⟨1192⟩ = u1575 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1575) (hi := 1599) (fun i => Instr.wr32 ⟨1192⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1192⟩ = u1575 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1575] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1575, r1570 ht (by decide) l, r38 ht (by decide) l] <;> rfl
theorem k1576 : flashAttention[1576]? = some (or_b32 ⟨1193⟩ (.reg ⟨1187⟩) (.reg ⟨9⟩)) := rfl
theorem r1576 (r : Reach c a s) (h : 1576 < a ∧ a ≤ 1600) (l : Fin 32) :
    (s.warp l).r32 ⟨1193⟩ = u1576 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1576) (hi := 1600) (fun i => Instr.wr32 ⟨1193⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1193⟩ = u1576 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1576] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1576, r1570 ht (by decide) l, r39 ht (by decide) l] <;> rfl
theorem k1577 : flashAttention[1577]? = some (or_b32 ⟨1194⟩ (.reg ⟨1187⟩) (.reg ⟨10⟩)) := rfl
theorem r1577 (r : Reach c a s) (h : 1577 < a ∧ a ≤ 1601) (l : Fin 32) :
    (s.warp l).r32 ⟨1194⟩ = u1577 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1577) (hi := 1601) (fun i => Instr.wr32 ⟨1194⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1194⟩ = u1577 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1577] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1577, r40 ht (by decide) l, r1570 ht (by decide) l] <;> rfl
theorem k1578 : flashAttention[1578]? = some (or_b32 ⟨1195⟩ (.reg ⟨1187⟩) (.reg ⟨11⟩)) := rfl
theorem r1578 (r : Reach c a s) (h : 1578 < a ∧ a ≤ 1602) (l : Fin 32) :
    (s.warp l).r32 ⟨1195⟩ = u1578 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1578) (hi := 1602) (fun i => Instr.wr32 ⟨1195⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1195⟩ = u1578 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1578] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1578, r41 ht (by decide) l, r1570 ht (by decide) l] <;> rfl
theorem k1579 : flashAttention[1579]? = some (mul_lo_s32 ⟨1196⟩ (.reg ⟨1188⟩) (.reg ⟨91⟩)) := rfl
theorem r1579 (r : Reach c a s) (h : 1579 < a ∧ a ≤ 1587) (l : Fin 32) :
    (s.warp l).r32 ⟨1196⟩ = u1579 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1579) (hi := 1587) (fun i => Instr.wr32 ⟨1196⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1196⟩ = u1579 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1579] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1579, r1 ht (by decide) l, r1571 ht (by decide) l] <;> rfl
theorem k1580 : flashAttention[1580]? = some (mul_lo_s32 ⟨1197⟩ (.reg ⟨1189⟩) (.reg ⟨91⟩)) := rfl
theorem r1580 (r : Reach c a s) (h : 1580 < a ∧ a ≤ 1588) (l : Fin 32) :
    (s.warp l).r32 ⟨1197⟩ = u1580 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1580) (hi := 1588) (fun i => Instr.wr32 ⟨1197⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1197⟩ = u1580 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1580] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1580, r1 ht (by decide) l, r1572 ht (by decide) l] <;> rfl
theorem k1581 : flashAttention[1581]? = some (mul_lo_s32 ⟨1198⟩ (.reg ⟨1190⟩) (.reg ⟨91⟩)) := rfl
theorem r1581 (r : Reach c a s) (h : 1581 < a ∧ a ≤ 1589) (l : Fin 32) :
    (s.warp l).r32 ⟨1198⟩ = u1581 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1581) (hi := 1589) (fun i => Instr.wr32 ⟨1198⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1198⟩ = u1581 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1581] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1581, r1 ht (by decide) l, r1573 ht (by decide) l] <;> rfl
theorem k1582 : flashAttention[1582]? = some (mul_lo_s32 ⟨1199⟩ (.reg ⟨1191⟩) (.reg ⟨91⟩)) := rfl
theorem r1582 (r : Reach c a s) (h : 1582 < a ∧ a ≤ 1590) (l : Fin 32) :
    (s.warp l).r32 ⟨1199⟩ = u1582 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1582) (hi := 1590) (fun i => Instr.wr32 ⟨1199⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1199⟩ = u1582 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1582] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1582, r1 ht (by decide) l, r1574 ht (by decide) l] <;> rfl
theorem k1583 : flashAttention[1583]? = some (mul_lo_s32 ⟨1200⟩ (.reg ⟨1192⟩) (.reg ⟨91⟩)) := rfl
theorem r1583 (r : Reach c a s) (h : 1583 < a ∧ a ≤ 1591) (l : Fin 32) :
    (s.warp l).r32 ⟨1200⟩ = u1583 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1583) (hi := 1591) (fun i => Instr.wr32 ⟨1200⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1200⟩ = u1583 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1583] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1583, r1 ht (by decide) l, r1575 ht (by decide) l] <;> rfl
theorem k1584 : flashAttention[1584]? = some (mul_lo_s32 ⟨1201⟩ (.reg ⟨1193⟩) (.reg ⟨91⟩)) := rfl
theorem r1584 (r : Reach c a s) (h : 1584 < a ∧ a ≤ 1592) (l : Fin 32) :
    (s.warp l).r32 ⟨1201⟩ = u1584 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1584) (hi := 1592) (fun i => Instr.wr32 ⟨1201⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1201⟩ = u1584 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1584] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1584, r1576 ht (by decide) l, r1 ht (by decide) l] <;> rfl
theorem k1585 : flashAttention[1585]? = some (mul_lo_s32 ⟨1202⟩ (.reg ⟨1194⟩) (.reg ⟨91⟩)) := rfl
theorem r1585 (r : Reach c a s) (h : 1585 < a ∧ a ≤ 1593) (l : Fin 32) :
    (s.warp l).r32 ⟨1202⟩ = u1585 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1585) (hi := 1593) (fun i => Instr.wr32 ⟨1202⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1202⟩ = u1585 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1585] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1585, r1577 ht (by decide) l, r1 ht (by decide) l] <;> rfl
theorem k1586 : flashAttention[1586]? = some (mul_lo_s32 ⟨1203⟩ (.reg ⟨1195⟩) (.reg ⟨91⟩)) := rfl
theorem r1586 (r : Reach c a s) (h : 1586 < a ∧ a ≤ 1594) (l : Fin 32) :
    (s.warp l).r32 ⟨1203⟩ = u1586 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1586) (hi := 1594) (fun i => Instr.wr32 ⟨1203⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1203⟩ = u1586 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1586] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1586, r1 ht (by decide) l, r1578 ht (by decide) l] <;> rfl
theorem k1587 : flashAttention[1587]? = some (mad_wide_s32 ⟨67⟩ (.reg ⟨1196⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r1587 (r : Reach c a s) (h : 1587 < a ∧ a ≤ 1615) (l : Fin 32) :
    (s.warp l).r64 ⟨67⟩ = u1587 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1587) (hi := 1615) (fun i => wr64 ⟨67⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r64 ⟨67⟩ = u1587 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr64 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1587] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1587, r1579 ht (by decide) l, r124 ht (by decide) l] <;> rfl
theorem k1588 : flashAttention[1588]? = some (mad_wide_s32 ⟨68⟩ (.reg ⟨1197⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r1588 (r : Reach c a s) (h : 1588 < a ∧ a ≤ 1617) (l : Fin 32) :
    (s.warp l).r64 ⟨68⟩ = u1588 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1588) (hi := 1617) (fun i => wr64 ⟨68⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r64 ⟨68⟩ = u1588 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr64 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1588] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1588, r124 ht (by decide) l, r1580 ht (by decide) l] <;> rfl
theorem k1589 : flashAttention[1589]? = some (mad_wide_s32 ⟨69⟩ (.reg ⟨1198⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r1589 (r : Reach c a s) (h : 1589 < a ∧ a ≤ 1619) (l : Fin 32) :
    (s.warp l).r64 ⟨69⟩ = u1589 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1589) (hi := 1619) (fun i => wr64 ⟨69⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r64 ⟨69⟩ = u1589 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr64 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1589] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1589, r124 ht (by decide) l, r1581 ht (by decide) l] <;> rfl
theorem k1590 : flashAttention[1590]? = some (mad_wide_s32 ⟨70⟩ (.reg ⟨1199⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r1590 (r : Reach c a s) (h : 1590 < a ∧ a ≤ 1621) (l : Fin 32) :
    (s.warp l).r64 ⟨70⟩ = u1590 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1590) (hi := 1621) (fun i => wr64 ⟨70⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r64 ⟨70⟩ = u1590 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr64 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1590] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1590, r124 ht (by decide) l, r1582 ht (by decide) l] <;> rfl
theorem k1591 : flashAttention[1591]? = some (mad_wide_s32 ⟨71⟩ (.reg ⟨1200⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r1591 (r : Reach c a s) (h : 1591 < a ∧ a ≤ 1623) (l : Fin 32) :
    (s.warp l).r64 ⟨71⟩ = u1591 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1591) (hi := 1623) (fun i => wr64 ⟨71⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r64 ⟨71⟩ = u1591 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr64 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1591] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1591, r124 ht (by decide) l, r1583 ht (by decide) l] <;> rfl
theorem k1592 : flashAttention[1592]? = some (mad_wide_s32 ⟨72⟩ (.reg ⟨1201⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r1592 (r : Reach c a s) (h : 1592 < a ∧ a ≤ 1625) (l : Fin 32) :
    (s.warp l).r64 ⟨72⟩ = u1592 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1592) (hi := 1625) (fun i => wr64 ⟨72⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r64 ⟨72⟩ = u1592 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr64 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1592] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1592, r1584 ht (by decide) l, r124 ht (by decide) l] <;> rfl
theorem k1593 : flashAttention[1593]? = some (mad_wide_s32 ⟨73⟩ (.reg ⟨1202⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r1593 (r : Reach c a s) (h : 1593 < a ∧ a ≤ 1627) (l : Fin 32) :
    (s.warp l).r64 ⟨73⟩ = u1593 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1593) (hi := 1627) (fun i => wr64 ⟨73⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r64 ⟨73⟩ = u1593 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr64 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1593] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1593, r1585 ht (by decide) l, r124 ht (by decide) l] <;> rfl
theorem k1594 : flashAttention[1594]? = some (mad_wide_s32 ⟨74⟩ (.reg ⟨1203⟩) 2 (.reg ⟨4⟩)) := rfl
theorem r1594 (r : Reach c a s) (h : 1594 < a ∧ a ≤ 1629) (l : Fin 32) :
    (s.warp l).r64 ⟨74⟩ = u1594 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1594) (hi := 1629) (fun i => wr64 ⟨74⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r64 ⟨74⟩ = u1594 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr64 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1594] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1594, r1586 ht (by decide) l, r124 ht (by decide) l] <;> rfl
theorem k1595 : flashAttention[1595]? = some (mul_lo_s32 ⟨1204⟩ (.reg ⟨1188⟩) (.reg ⟨92⟩)) := rfl
theorem r1595 (r : Reach c a s) (h : 1595 < a ∧ a ≤ 1603) (l : Fin 32) :
    (s.warp l).r32 ⟨1204⟩ = u1595 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1595) (hi := 1603) (fun i => Instr.wr32 ⟨1204⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1204⟩ = u1595 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1595] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1595, r0 ht (by decide) l, r1571 ht (by decide) l] <;> rfl
theorem k1596 : flashAttention[1596]? = some (mul_lo_s32 ⟨1205⟩ (.reg ⟨1189⟩) (.reg ⟨92⟩)) := rfl
theorem r1596 (r : Reach c a s) (h : 1596 < a ∧ a ≤ 1604) (l : Fin 32) :
    (s.warp l).r32 ⟨1205⟩ = u1596 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1596) (hi := 1604) (fun i => Instr.wr32 ⟨1205⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1205⟩ = u1596 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1596] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1596, r0 ht (by decide) l, r1572 ht (by decide) l] <;> rfl
theorem k1597 : flashAttention[1597]? = some (mul_lo_s32 ⟨1206⟩ (.reg ⟨1190⟩) (.reg ⟨92⟩)) := rfl
theorem r1597 (r : Reach c a s) (h : 1597 < a ∧ a ≤ 1605) (l : Fin 32) :
    (s.warp l).r32 ⟨1206⟩ = u1597 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1597) (hi := 1605) (fun i => Instr.wr32 ⟨1206⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1206⟩ = u1597 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1597] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1597, r0 ht (by decide) l, r1573 ht (by decide) l] <;> rfl
theorem k1598 : flashAttention[1598]? = some (mul_lo_s32 ⟨1207⟩ (.reg ⟨1191⟩) (.reg ⟨92⟩)) := rfl
theorem r1598 (r : Reach c a s) (h : 1598 < a ∧ a ≤ 1606) (l : Fin 32) :
    (s.warp l).r32 ⟨1207⟩ = u1598 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1598) (hi := 1606) (fun i => Instr.wr32 ⟨1207⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1207⟩ = u1598 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1598] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1598, r0 ht (by decide) l, r1574 ht (by decide) l] <;> rfl
theorem k1599 : flashAttention[1599]? = some (mul_lo_s32 ⟨1208⟩ (.reg ⟨1192⟩) (.reg ⟨92⟩)) := rfl
theorem r1599 (r : Reach c a s) (h : 1599 < a ∧ a ≤ 1607) (l : Fin 32) :
    (s.warp l).r32 ⟨1208⟩ = u1599 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1599) (hi := 1607) (fun i => Instr.wr32 ⟨1208⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1208⟩ = u1599 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1599] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1599, r0 ht (by decide) l, r1575 ht (by decide) l] <;> rfl
theorem k1600 : flashAttention[1600]? = some (mul_lo_s32 ⟨1209⟩ (.reg ⟨1193⟩) (.reg ⟨92⟩)) := rfl
theorem r1600 (r : Reach c a s) (h : 1600 < a ∧ a ≤ 1608) (l : Fin 32) :
    (s.warp l).r32 ⟨1209⟩ = u1600 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1600) (hi := 1608) (fun i => Instr.wr32 ⟨1209⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1209⟩ = u1600 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1600] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1600, r1576 ht (by decide) l, r0 ht (by decide) l] <;> rfl
theorem k1601 : flashAttention[1601]? = some (mul_lo_s32 ⟨1210⟩ (.reg ⟨1194⟩) (.reg ⟨92⟩)) := rfl
theorem r1601 (r : Reach c a s) (h : 1601 < a ∧ a ≤ 1609) (l : Fin 32) :
    (s.warp l).r32 ⟨1210⟩ = u1601 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1601) (hi := 1609) (fun i => Instr.wr32 ⟨1210⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1210⟩ = u1601 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1601] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1601, r0 ht (by decide) l, r1577 ht (by decide) l] <;> rfl
theorem k1602 : flashAttention[1602]? = some (mul_lo_s32 ⟨1211⟩ (.reg ⟨1195⟩) (.reg ⟨92⟩)) := rfl
theorem r1602 (r : Reach c a s) (h : 1602 < a ∧ a ≤ 1610) (l : Fin 32) :
    (s.warp l).r32 ⟨1211⟩ = u1602 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1602) (hi := 1610) (fun i => Instr.wr32 ⟨1211⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1211⟩ = u1602 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1602] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1602, r0 ht (by decide) l, r1578 ht (by decide) l] <;> rfl
theorem k1603 : flashAttention[1603]? = some (mad_wide_s32 ⟨75⟩ (.reg ⟨1204⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r1603 (r : Reach c a s) (h : 1603 < a ∧ a ≤ 1632) (l : Fin 32) :
    (s.warp l).r64 ⟨75⟩ = u1603 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1603) (hi := 1632) (fun i => wr64 ⟨75⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r64 ⟨75⟩ = u1603 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr64 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1603] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1603, r144 ht (by decide) l, r1595 ht (by decide) l] <;> rfl
theorem k1604 : flashAttention[1604]? = some (mad_wide_s32 ⟨76⟩ (.reg ⟨1205⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r1604 (r : Reach c a s) (h : 1604 < a ∧ a ≤ 1634) (l : Fin 32) :
    (s.warp l).r64 ⟨76⟩ = u1604 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1604) (hi := 1634) (fun i => wr64 ⟨76⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r64 ⟨76⟩ = u1604 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr64 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1604] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1604, r144 ht (by decide) l, r1596 ht (by decide) l] <;> rfl
theorem k1605 : flashAttention[1605]? = some (mad_wide_s32 ⟨77⟩ (.reg ⟨1206⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r1605 (r : Reach c a s) (h : 1605 < a ∧ a ≤ 1636) (l : Fin 32) :
    (s.warp l).r64 ⟨77⟩ = u1605 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1605) (hi := 1636) (fun i => wr64 ⟨77⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r64 ⟨77⟩ = u1605 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr64 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1605] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1605, r144 ht (by decide) l, r1597 ht (by decide) l] <;> rfl
theorem k1606 : flashAttention[1606]? = some (mad_wide_s32 ⟨78⟩ (.reg ⟨1207⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r1606 (r : Reach c a s) (h : 1606 < a ∧ a ≤ 1638) (l : Fin 32) :
    (s.warp l).r64 ⟨78⟩ = u1606 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1606) (hi := 1638) (fun i => wr64 ⟨78⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r64 ⟨78⟩ = u1606 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr64 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1606] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1606, r144 ht (by decide) l, r1598 ht (by decide) l] <;> rfl
theorem k1607 : flashAttention[1607]? = some (mad_wide_s32 ⟨79⟩ (.reg ⟨1208⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r1607 (r : Reach c a s) (h : 1607 < a ∧ a ≤ 1640) (l : Fin 32) :
    (s.warp l).r64 ⟨79⟩ = u1607 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1607) (hi := 1640) (fun i => wr64 ⟨79⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r64 ⟨79⟩ = u1607 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr64 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1607] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1607, r144 ht (by decide) l, r1599 ht (by decide) l] <;> rfl
theorem k1608 : flashAttention[1608]? = some (mad_wide_s32 ⟨80⟩ (.reg ⟨1209⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r1608 (r : Reach c a s) (h : 1608 < a ∧ a ≤ 1642) (l : Fin 32) :
    (s.warp l).r64 ⟨80⟩ = u1608 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1608) (hi := 1642) (fun i => wr64 ⟨80⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r64 ⟨80⟩ = u1608 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr64 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1608] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1608, r1600 ht (by decide) l, r144 ht (by decide) l] <;> rfl
theorem k1609 : flashAttention[1609]? = some (mad_wide_s32 ⟨81⟩ (.reg ⟨1210⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r1609 (r : Reach c a s) (h : 1609 < a ∧ a ≤ 1644) (l : Fin 32) :
    (s.warp l).r64 ⟨81⟩ = u1609 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1609) (hi := 1644) (fun i => wr64 ⟨81⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r64 ⟨81⟩ = u1609 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr64 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1609] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1609, r144 ht (by decide) l, r1601 ht (by decide) l] <;> rfl
theorem k1610 : flashAttention[1610]? = some (mad_wide_s32 ⟨82⟩ (.reg ⟨1211⟩) 2 (.reg ⟨5⟩)) := rfl
theorem r1610 (r : Reach c a s) (h : 1610 < a ∧ a ≤ 1646) (l : Fin 32) :
    (s.warp l).r64 ⟨82⟩ = u1610 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1610) (hi := 1646) (fun i => wr64 ⟨82⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r64 ⟨82⟩ = u1610 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr64 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1610] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1610, r144 ht (by decide) l, r1602 ht (by decide) l] <;> rfl
theorem k1611 : flashAttention[1611]? = some (shl_b32 ⟨1212⟩ (.reg ⟨1361⟩) 14) := rfl
theorem r1611 (r : Reach c a s) (h : 1611 < a ∧ a ≤ 1612) (l : Fin 32) :
    (s.warp l).r32 ⟨1212⟩ = u1611 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1611) (hi := 1612) (fun i => Instr.wr32 ⟨1212⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1212⟩ = u1611 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1611] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1611, r1566 ht (by decide) l] <;> rfl
theorem k1612 : flashAttention[1612]? = some (add_s32 ⟨1213⟩ (.reg ⟨220⟩) (.reg ⟨1212⟩)) := rfl
theorem r1612 (r : Reach c a s) (h : 1612 < a ∧ a ≤ 1613) (l : Fin 32) :
    (s.warp l).r32 ⟨1213⟩ = u1612 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1612) (hi := 1613) (fun i => Instr.wr32 ⟨1213⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨1213⟩ = u1612 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1612] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1612, r1611 ht (by decide) l, r156 ht (by decide) l] <;> rfl
theorem k1613 : flashAttention[1613]? = some (add_s32 ⟨841⟩ (.reg ⟨1213⟩) (.reg ⟨16⟩)) := rfl
theorem r1613 (r : Reach c a s) (h : 1613 < a ∧ a ≤ 1645) (l : Fin 32) :
    (s.warp l).r32 ⟨841⟩ = u1613 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1613) (hi := 1645) (fun i => Instr.wr32 ⟨841⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨841⟩ = u1613 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1613] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1613, r155 ht (by decide) l, r1612 ht (by decide) l] <;> rfl
theorem k1616 : flashAttention[1616]? = some (add_s32 ⟨843⟩ (.reg ⟨841⟩) 2048) := rfl
theorem r1616 (r : Reach c a s) (h : 1616 < a ∧ a ≤ 1617) (l : Fin 32) :
    (s.warp l).r32 ⟨843⟩ = u1616 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1616) (hi := 1617) (fun i => Instr.wr32 ⟨843⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨843⟩ = u1616 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1616] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1616, r1613 ht (by decide) l] <;> rfl
theorem k1618 : flashAttention[1618]? = some (add_s32 ⟨844⟩ (.reg ⟨841⟩) 4096) := rfl
theorem r1618 (r : Reach c a s) (h : 1618 < a ∧ a ≤ 1619) (l : Fin 32) :
    (s.warp l).r32 ⟨844⟩ = u1618 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1618) (hi := 1619) (fun i => Instr.wr32 ⟨844⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨844⟩ = u1618 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1618] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1618, r1613 ht (by decide) l] <;> rfl
theorem k1620 : flashAttention[1620]? = some (add_s32 ⟨845⟩ (.reg ⟨841⟩) 6144) := rfl
theorem r1620 (r : Reach c a s) (h : 1620 < a ∧ a ≤ 1621) (l : Fin 32) :
    (s.warp l).r32 ⟨845⟩ = u1620 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1620) (hi := 1621) (fun i => Instr.wr32 ⟨845⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨845⟩ = u1620 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1620] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1620, r1613 ht (by decide) l] <;> rfl
theorem k1622 : flashAttention[1622]? = some (add_s32 ⟨846⟩ (.reg ⟨841⟩) 8192) := rfl
theorem r1622 (r : Reach c a s) (h : 1622 < a ∧ a ≤ 1623) (l : Fin 32) :
    (s.warp l).r32 ⟨846⟩ = u1622 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1622) (hi := 1623) (fun i => Instr.wr32 ⟨846⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨846⟩ = u1622 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1622] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1622, r1613 ht (by decide) l] <;> rfl
theorem k1624 : flashAttention[1624]? = some (add_s32 ⟨847⟩ (.reg ⟨841⟩) 10240) := rfl
theorem r1624 (r : Reach c a s) (h : 1624 < a ∧ a ≤ 1625) (l : Fin 32) :
    (s.warp l).r32 ⟨847⟩ = u1624 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1624) (hi := 1625) (fun i => Instr.wr32 ⟨847⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨847⟩ = u1624 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1624] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1624, r1613 ht (by decide) l] <;> rfl
theorem k1626 : flashAttention[1626]? = some (add_s32 ⟨848⟩ (.reg ⟨841⟩) 12288) := rfl
theorem r1626 (r : Reach c a s) (h : 1626 < a ∧ a ≤ 1627) (l : Fin 32) :
    (s.warp l).r32 ⟨848⟩ = u1626 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1626) (hi := 1627) (fun i => Instr.wr32 ⟨848⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨848⟩ = u1626 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1626] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1626, r1613 ht (by decide) l] <;> rfl
theorem k1628 : flashAttention[1628]? = some (add_s32 ⟨849⟩ (.reg ⟨841⟩) 14336) := rfl
theorem r1628 (r : Reach c a s) (h : 1628 < a ∧ a ≤ 1629) (l : Fin 32) :
    (s.warp l).r32 ⟨849⟩ = u1628 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1628) (hi := 1629) (fun i => Instr.wr32 ⟨849⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨849⟩ = u1628 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1628] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1628, r1613 ht (by decide) l] <;> rfl
theorem k1631 : flashAttention[1631]? = some (add_s32 ⟨850⟩ (.reg ⟨841⟩) 32768) := rfl
theorem r1631 (r : Reach c a s) (h : 1631 < a ∧ a ≤ 1632) (l : Fin 32) :
    (s.warp l).r32 ⟨850⟩ = u1631 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1631) (hi := 1632) (fun i => Instr.wr32 ⟨850⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨850⟩ = u1631 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1631] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1631, r1613 ht (by decide) l] <;> rfl
theorem k1633 : flashAttention[1633]? = some (add_s32 ⟨851⟩ (.reg ⟨841⟩) 34816) := rfl
theorem r1633 (r : Reach c a s) (h : 1633 < a ∧ a ≤ 1634) (l : Fin 32) :
    (s.warp l).r32 ⟨851⟩ = u1633 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1633) (hi := 1634) (fun i => Instr.wr32 ⟨851⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨851⟩ = u1633 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1633] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1633, r1613 ht (by decide) l] <;> rfl
theorem k1635 : flashAttention[1635]? = some (add_s32 ⟨852⟩ (.reg ⟨841⟩) 36864) := rfl
theorem r1635 (r : Reach c a s) (h : 1635 < a ∧ a ≤ 1636) (l : Fin 32) :
    (s.warp l).r32 ⟨852⟩ = u1635 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1635) (hi := 1636) (fun i => Instr.wr32 ⟨852⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨852⟩ = u1635 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1635] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1635, r1613 ht (by decide) l] <;> rfl
theorem k1637 : flashAttention[1637]? = some (add_s32 ⟨853⟩ (.reg ⟨841⟩) 38912) := rfl
theorem r1637 (r : Reach c a s) (h : 1637 < a ∧ a ≤ 1638) (l : Fin 32) :
    (s.warp l).r32 ⟨853⟩ = u1637 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1637) (hi := 1638) (fun i => Instr.wr32 ⟨853⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨853⟩ = u1637 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1637] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1637, r1613 ht (by decide) l] <;> rfl
theorem k1639 : flashAttention[1639]? = some (add_s32 ⟨854⟩ (.reg ⟨841⟩) 40960) := rfl
theorem r1639 (r : Reach c a s) (h : 1639 < a ∧ a ≤ 1640) (l : Fin 32) :
    (s.warp l).r32 ⟨854⟩ = u1639 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1639) (hi := 1640) (fun i => Instr.wr32 ⟨854⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨854⟩ = u1639 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1639] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1639, r1613 ht (by decide) l] <;> rfl
theorem k1641 : flashAttention[1641]? = some (add_s32 ⟨855⟩ (.reg ⟨841⟩) 43008) := rfl
theorem r1641 (r : Reach c a s) (h : 1641 < a ∧ a ≤ 1642) (l : Fin 32) :
    (s.warp l).r32 ⟨855⟩ = u1641 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1641) (hi := 1642) (fun i => Instr.wr32 ⟨855⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨855⟩ = u1641 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1641] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1641, r1613 ht (by decide) l] <;> rfl
theorem k1643 : flashAttention[1643]? = some (add_s32 ⟨856⟩ (.reg ⟨841⟩) 45056) := rfl
theorem r1643 (r : Reach c a s) (h : 1643 < a ∧ a ≤ 1644) (l : Fin 32) :
    (s.warp l).r32 ⟨856⟩ = u1643 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1643) (hi := 1644) (fun i => Instr.wr32 ⟨856⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨856⟩ = u1643 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1643] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1643, r1613 ht (by decide) l] <;> rfl
theorem k1645 : flashAttention[1645]? = some (add_s32 ⟨857⟩ (.reg ⟨841⟩) 47104) := rfl
theorem r1645 (r : Reach c a s) (h : 1645 < a ∧ a ≤ 1646) (l : Fin 32) :
    (s.warp l).r32 ⟨857⟩ = u1645 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  refine keep (lo := 1645) (hi := 1646) (fun i => Instr.wr32 ⟨857⟩ i || i.wr32 ⟨1379⟩) (fun w => (w l).r32 ⟨857⟩ = u1645 c.p c.x c.y c.z (tid c.w l) ((w 0).r32 ⟨1379⟩).toNat) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    simp only [Bool.or_eq_false_iff] at hw
    rw [fr32 _ _ _ hw.1, fr32 _ _ _ hw.2]
    exact h
  · intro t i ht hk
    rw [k1645] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1645, r1613 ht (by decide) l] <;> rfl
theorem k1650 : flashAttention[1650]? = some (shl_b32 ⟨1246⟩ (.reg ⟨1380⟩) 6) := rfl
theorem r1650 (r : Reach c a s) (h : 1650 < a ∧ a ≤ 1658) (l : Fin 32) :
    (s.warp l).r32 ⟨1246⟩ = u1650 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1650) (hi := 1658) (Instr.wr32 ⟨1246⟩) (fun w => (w l).r32 ⟨1246⟩ = u1650 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1650] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1650, r900 ht (by decide) l] <;> rfl
theorem k1651 : flashAttention[1651]? = some (or_b32 ⟨1247⟩ (.reg ⟨1246⟩) (.reg ⟨4⟩)) := rfl
theorem r1651 (r : Reach c a s) (h : 1651 < a ∧ a ≤ 1723) (l : Fin 32) :
    (s.warp l).r32 ⟨1247⟩ = u1651 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1651) (hi := 1723) (Instr.wr32 ⟨1247⟩) (fun w => (w l).r32 ⟨1247⟩ = u1651 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1651] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1651, r1650 ht (by decide) l, r34 ht (by decide) l] <;> rfl
theorem k1652 : flashAttention[1652]? = some (or_b32 ⟨1248⟩ (.reg ⟨1246⟩) (.reg ⟨5⟩)) := rfl
theorem r1652 (r : Reach c a s) (h : 1652 < a ∧ a ≤ 1724) (l : Fin 32) :
    (s.warp l).r32 ⟨1248⟩ = u1652 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1652) (hi := 1724) (Instr.wr32 ⟨1248⟩) (fun w => (w l).r32 ⟨1248⟩ = u1652 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1652] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1652, r1650 ht (by decide) l, r35 ht (by decide) l] <;> rfl
theorem k1653 : flashAttention[1653]? = some (or_b32 ⟨1249⟩ (.reg ⟨1246⟩) (.reg ⟨6⟩)) := rfl
theorem r1653 (r : Reach c a s) (h : 1653 < a ∧ a ≤ 1725) (l : Fin 32) :
    (s.warp l).r32 ⟨1249⟩ = u1653 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1653) (hi := 1725) (Instr.wr32 ⟨1249⟩) (fun w => (w l).r32 ⟨1249⟩ = u1653 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1653] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1653, r1650 ht (by decide) l, r36 ht (by decide) l] <;> rfl
theorem k1654 : flashAttention[1654]? = some (or_b32 ⟨1250⟩ (.reg ⟨1246⟩) (.reg ⟨7⟩)) := rfl
theorem r1654 (r : Reach c a s) (h : 1654 < a ∧ a ≤ 1726) (l : Fin 32) :
    (s.warp l).r32 ⟨1250⟩ = u1654 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1654) (hi := 1726) (Instr.wr32 ⟨1250⟩) (fun w => (w l).r32 ⟨1250⟩ = u1654 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1654] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1654, r1650 ht (by decide) l, r37 ht (by decide) l] <;> rfl
theorem k1655 : flashAttention[1655]? = some (or_b32 ⟨1251⟩ (.reg ⟨1246⟩) (.reg ⟨8⟩)) := rfl
theorem r1655 (r : Reach c a s) (h : 1655 < a ∧ a ≤ 1727) (l : Fin 32) :
    (s.warp l).r32 ⟨1251⟩ = u1655 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1655) (hi := 1727) (Instr.wr32 ⟨1251⟩) (fun w => (w l).r32 ⟨1251⟩ = u1655 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1655] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1655, r1650 ht (by decide) l, r38 ht (by decide) l] <;> rfl
theorem k1656 : flashAttention[1656]? = some (or_b32 ⟨1252⟩ (.reg ⟨1246⟩) (.reg ⟨9⟩)) := rfl
theorem r1656 (r : Reach c a s) (h : 1656 < a ∧ a ≤ 1728) (l : Fin 32) :
    (s.warp l).r32 ⟨1252⟩ = u1656 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1656) (hi := 1728) (Instr.wr32 ⟨1252⟩) (fun w => (w l).r32 ⟨1252⟩ = u1656 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1656] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1656, r1650 ht (by decide) l, r39 ht (by decide) l] <;> rfl
theorem k1657 : flashAttention[1657]? = some (or_b32 ⟨1253⟩ (.reg ⟨1246⟩) (.reg ⟨10⟩)) := rfl
theorem r1657 (r : Reach c a s) (h : 1657 < a ∧ a ≤ 1729) (l : Fin 32) :
    (s.warp l).r32 ⟨1253⟩ = u1657 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1657) (hi := 1729) (Instr.wr32 ⟨1253⟩) (fun w => (w l).r32 ⟨1253⟩ = u1657 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1657] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1657, r40 ht (by decide) l, r1650 ht (by decide) l] <;> rfl
theorem k1658 : flashAttention[1658]? = some (or_b32 ⟨1254⟩ (.reg ⟨1246⟩) (.reg ⟨11⟩)) := rfl
theorem r1658 (r : Reach c a s) (h : 1658 < a ∧ a ≤ 1730) (l : Fin 32) :
    (s.warp l).r32 ⟨1254⟩ = u1658 c.p c.x c.y c.z (tid c.w l) 0 := by
  refine keep (lo := 1658) (hi := 1730) (Instr.wr32 ⟨1254⟩) (fun w => (w l).r32 ⟨1254⟩ = u1658 c.p c.x c.y c.z (tid c.w l) 0) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h
    rw [fr32 _ _ _ hw]
    exact h
  · intro t i ht hk
    rw [k1658] at hk
    cases hk
    simp only [step, stepActive, onActive, ite_true, set32_r32, set64_r64, setPred_pred, Src.read,
      MovSrc32.read, ite_eq_left rfl, ht.env.1, u1658, r41 ht (by decide) l, r1650 ht (by decide) l] <;> rfl

end FA
--- AGENT
