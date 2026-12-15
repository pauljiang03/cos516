import Agent.FlashAttention.Helper.Carried
--- AGENT
namespace FA
open Instr
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {c : Ctx} {a : Nat} {s : State}

def flipL (l : Fin 32) := shflBflyLane l 1 31
def flipH (l : Fin 32) := shflBflyLane l 2 31
theorem high : ∀ l, flipH (flipH l) = l := by decide +kernel
theorem group : ∀ l m : Fin 32, l.val / 4 = m.val / 4 →
    (m = l ∨ m = flipH l) ∧ (flipL m = flipL l ∨ flipL m = flipH (flipL l)) ∨
    (m = flipL l ∨ m = flipH (flipL l)) ∧ (flipL m = l ∨ flipL m = flipH l) := by decide +kernel

abbrev Word := BitVec 32
theorem add_comm (ar : Arith) (x y : Word) : ar.addF32 x y = ar.addF32 y x := by
  unfold Arith.addF32
  by_cases h : x.toNat = y.toNat
  · rw [BitVec.eq_of_toNat_eq h]
  (repeat' split) <;> first | rfl | omega

def red (op : Word → Word → Word) (f : Fin 32 → Word) (l : Fin 32) :=
  op (op (f l) (f (flipH l))) (op (f (flipL l)) (f (flipH (flipL l))))

theorem red_eq (op : Word → Word → Word) (hc : ∀ x y, op x y = op y x)
    (f : Fin 32 → Word) (l m : Fin 32) (h : l.val / 4 = m.val / 4) : red op f l = red op f m := by
  have hp (a b : Fin 32) (ha : b = a ∨ b = flipH a) : op (f b) (f (flipH b)) = op (f a) (f (flipH a)) := by
    rcases ha with rfl | rfl
    · rfl
    · rw [high,hc]
  unfold red
  rcases group l m h with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [hp _ _ h1,hp _ _ h2]
  · rw [hp _ _ h1,hp _ _ h2]; apply hc

theorem k1113 : flashAttention[1113]? = some (shfl_sync_bfly_b32 ⟨919⟩ (.reg ⟨897⟩) 2 31 4294967295) := rfl
theorem k1114 : flashAttention[1114]? = some (max_f32 ⟨920⟩ (.reg ⟨897⟩) (.reg ⟨919⟩)) := rfl
theorem k1115 : flashAttention[1115]? = some (shfl_sync_bfly_b32 ⟨921⟩ (.reg ⟨920⟩) 1 31 4294967295) := rfl
theorem k1116 : flashAttention[1116]? = some (max_f32 ⟨922⟩ (.reg ⟨920⟩) (.reg ⟨921⟩)) := rfl
theorem equal922 (r : Reach c 1145 s) (l m : Fin 32) (h : l.val/4 = m.val/4) :
    (s.warp l).r32 ⟨922⟩ = (s.warp m).r32 ⟨922⟩ := by
  refine keep (lo := 1116) (hi := 1145) (Instr.wr32 ⟨922⟩)
    (fun w => (w l).r32 ⟨922⟩ = (w m).r32 ⟨922⟩) ?_ (by decide +kernel) ?_ r (by decide)
  · intro i t hw hf;rw [fr32 _ _ _ hw,fr32 _ _ _ hw]; exact hf
  · intro t i rt hk
    rw [k1116] at hk;cases hk
    obtain ⟨u,ru,hu⟩ := prev k1115 (by decide) rt
    obtain ⟨v,rv,hv⟩ := prev k1114 (by decide) ru
    obtain ⟨w,_,hw⟩ := prev k1113 (by decide) rv
    simp only [step,stepActive,onActive,ite_true,hu,hv,hw,stepShflBfly,Src.read]
    exact red_eq c.ar.maxF32 c.ar.maxComm (fun k => (w.warp k).r32 ⟨897⟩) l m h
theorem k1117 : flashAttention[1117]? = some (shfl_sync_bfly_b32 ⟨923⟩ (.reg ⟨900⟩) 2 31 4294967295) := rfl
theorem k1118 : flashAttention[1118]? = some (max_f32 ⟨924⟩ (.reg ⟨900⟩) (.reg ⟨923⟩)) := rfl
theorem k1119 : flashAttention[1119]? = some (shfl_sync_bfly_b32 ⟨925⟩ (.reg ⟨924⟩) 1 31 4294967295) := rfl
theorem k1120 : flashAttention[1120]? = some (max_f32 ⟨926⟩ (.reg ⟨924⟩) (.reg ⟨925⟩)) := rfl
theorem equal926 (r : Reach c 1145 s) (l m : Fin 32) (h : l.val/4 = m.val/4) :
    (s.warp l).r32 ⟨926⟩ = (s.warp m).r32 ⟨926⟩ := by
  refine keep (lo := 1120) (hi := 1145) (Instr.wr32 ⟨926⟩)
    (fun w => (w l).r32 ⟨926⟩ = (w m).r32 ⟨926⟩) ?_ (by decide +kernel) ?_ r (by decide)
  · intro i t hw hf;rw [fr32 _ _ _ hw,fr32 _ _ _ hw]; exact hf
  · intro t i rt hk
    rw [k1120] at hk;cases hk
    obtain ⟨u,ru,hu⟩ := prev k1119 (by decide) rt
    obtain ⟨v,rv,hv⟩ := prev k1118 (by decide) ru
    obtain ⟨w,_,hw⟩ := prev k1117 (by decide) rv
    simp only [step,stepActive,onActive,ite_true,hu,hv,hw,stepShflBfly,Src.read]
    exact red_eq c.ar.maxF32 c.ar.maxComm (fun k => (w.warp k).r32 ⟨900⟩) l m h
theorem k1121 : flashAttention[1121]? = some (shfl_sync_bfly_b32 ⟨927⟩ (.reg ⟨903⟩) 2 31 4294967295) := rfl
theorem k1122 : flashAttention[1122]? = some (max_f32 ⟨928⟩ (.reg ⟨903⟩) (.reg ⟨927⟩)) := rfl
theorem k1123 : flashAttention[1123]? = some (shfl_sync_bfly_b32 ⟨929⟩ (.reg ⟨928⟩) 1 31 4294967295) := rfl
theorem k1124 : flashAttention[1124]? = some (max_f32 ⟨930⟩ (.reg ⟨928⟩) (.reg ⟨929⟩)) := rfl
theorem equal930 (r : Reach c 1145 s) (l m : Fin 32) (h : l.val/4 = m.val/4) :
    (s.warp l).r32 ⟨930⟩ = (s.warp m).r32 ⟨930⟩ := by
  refine keep (lo := 1124) (hi := 1145) (Instr.wr32 ⟨930⟩)
    (fun w => (w l).r32 ⟨930⟩ = (w m).r32 ⟨930⟩) ?_ (by decide +kernel) ?_ r (by decide)
  · intro i t hw hf;rw [fr32 _ _ _ hw,fr32 _ _ _ hw]; exact hf
  · intro t i rt hk
    rw [k1124] at hk;cases hk
    obtain ⟨u,ru,hu⟩ := prev k1123 (by decide) rt
    obtain ⟨v,rv,hv⟩ := prev k1122 (by decide) ru
    obtain ⟨w,_,hw⟩ := prev k1121 (by decide) rv
    simp only [step,stepActive,onActive,ite_true,hu,hv,hw,stepShflBfly,Src.read]
    exact red_eq c.ar.maxF32 c.ar.maxComm (fun k => (w.warp k).r32 ⟨903⟩) l m h
theorem k1125 : flashAttention[1125]? = some (shfl_sync_bfly_b32 ⟨931⟩ (.reg ⟨906⟩) 2 31 4294967295) := rfl
theorem k1126 : flashAttention[1126]? = some (max_f32 ⟨932⟩ (.reg ⟨906⟩) (.reg ⟨931⟩)) := rfl
theorem k1127 : flashAttention[1127]? = some (shfl_sync_bfly_b32 ⟨933⟩ (.reg ⟨932⟩) 1 31 4294967295) := rfl
theorem k1128 : flashAttention[1128]? = some (max_f32 ⟨934⟩ (.reg ⟨932⟩) (.reg ⟨933⟩)) := rfl
theorem equal934 (r : Reach c 1145 s) (l m : Fin 32) (h : l.val/4 = m.val/4) :
    (s.warp l).r32 ⟨934⟩ = (s.warp m).r32 ⟨934⟩ := by
  refine keep (lo := 1128) (hi := 1145) (Instr.wr32 ⟨934⟩)
    (fun w => (w l).r32 ⟨934⟩ = (w m).r32 ⟨934⟩) ?_ (by decide +kernel) ?_ r (by decide)
  · intro i t hw hf;rw [fr32 _ _ _ hw,fr32 _ _ _ hw]; exact hf
  · intro t i rt hk
    rw [k1128] at hk;cases hk
    obtain ⟨u,ru,hu⟩ := prev k1127 (by decide) rt
    obtain ⟨v,rv,hv⟩ := prev k1126 (by decide) ru
    obtain ⟨w,_,hw⟩ := prev k1125 (by decide) rv
    simp only [step,stepActive,onActive,ite_true,hu,hv,hw,stepShflBfly,Src.read]
    exact red_eq c.ar.maxF32 c.ar.maxComm (fun k => (w.warp k).r32 ⟨906⟩) l m h
theorem k1129 : flashAttention[1129]? = some (shfl_sync_bfly_b32 ⟨935⟩ (.reg ⟨909⟩) 2 31 4294967295) := rfl
theorem k1130 : flashAttention[1130]? = some (max_f32 ⟨936⟩ (.reg ⟨909⟩) (.reg ⟨935⟩)) := rfl
theorem k1131 : flashAttention[1131]? = some (shfl_sync_bfly_b32 ⟨937⟩ (.reg ⟨936⟩) 1 31 4294967295) := rfl
theorem k1132 : flashAttention[1132]? = some (max_f32 ⟨938⟩ (.reg ⟨936⟩) (.reg ⟨937⟩)) := rfl
theorem equal938 (r : Reach c 1149 s) (l m : Fin 32) (h : l.val/4 = m.val/4) :
    (s.warp l).r32 ⟨938⟩ = (s.warp m).r32 ⟨938⟩ := by
  refine keep (lo := 1132) (hi := 1149) (Instr.wr32 ⟨938⟩)
    (fun w => (w l).r32 ⟨938⟩ = (w m).r32 ⟨938⟩) ?_ (by decide +kernel) ?_ r (by decide)
  · intro i t hw hf;rw [fr32 _ _ _ hw,fr32 _ _ _ hw]; exact hf
  · intro t i rt hk
    rw [k1132] at hk;cases hk
    obtain ⟨u,ru,hu⟩ := prev k1131 (by decide) rt
    obtain ⟨v,rv,hv⟩ := prev k1130 (by decide) ru
    obtain ⟨w,_,hw⟩ := prev k1129 (by decide) rv
    simp only [step,stepActive,onActive,ite_true,hu,hv,hw,stepShflBfly,Src.read]
    exact red_eq c.ar.maxF32 c.ar.maxComm (fun k => (w.warp k).r32 ⟨909⟩) l m h
theorem k1133 : flashAttention[1133]? = some (shfl_sync_bfly_b32 ⟨939⟩ (.reg ⟨912⟩) 2 31 4294967295) := rfl
theorem k1134 : flashAttention[1134]? = some (max_f32 ⟨940⟩ (.reg ⟨912⟩) (.reg ⟨939⟩)) := rfl
theorem k1135 : flashAttention[1135]? = some (shfl_sync_bfly_b32 ⟨941⟩ (.reg ⟨940⟩) 1 31 4294967295) := rfl
theorem k1136 : flashAttention[1136]? = some (max_f32 ⟨942⟩ (.reg ⟨940⟩) (.reg ⟨941⟩)) := rfl
theorem equal942 (r : Reach c 1149 s) (l m : Fin 32) (h : l.val/4 = m.val/4) :
    (s.warp l).r32 ⟨942⟩ = (s.warp m).r32 ⟨942⟩ := by
  refine keep (lo := 1136) (hi := 1149) (Instr.wr32 ⟨942⟩)
    (fun w => (w l).r32 ⟨942⟩ = (w m).r32 ⟨942⟩) ?_ (by decide +kernel) ?_ r (by decide)
  · intro i t hw hf;rw [fr32 _ _ _ hw,fr32 _ _ _ hw]; exact hf
  · intro t i rt hk
    rw [k1136] at hk;cases hk
    obtain ⟨u,ru,hu⟩ := prev k1135 (by decide) rt
    obtain ⟨v,rv,hv⟩ := prev k1134 (by decide) ru
    obtain ⟨w,_,hw⟩ := prev k1133 (by decide) rv
    simp only [step,stepActive,onActive,ite_true,hu,hv,hw,stepShflBfly,Src.read]
    exact red_eq c.ar.maxF32 c.ar.maxComm (fun k => (w.warp k).r32 ⟨912⟩) l m h
theorem k1137 : flashAttention[1137]? = some (shfl_sync_bfly_b32 ⟨943⟩ (.reg ⟨915⟩) 2 31 4294967295) := rfl
theorem k1138 : flashAttention[1138]? = some (max_f32 ⟨944⟩ (.reg ⟨915⟩) (.reg ⟨943⟩)) := rfl
theorem k1139 : flashAttention[1139]? = some (shfl_sync_bfly_b32 ⟨945⟩ (.reg ⟨944⟩) 1 31 4294967295) := rfl
theorem k1140 : flashAttention[1140]? = some (max_f32 ⟨946⟩ (.reg ⟨944⟩) (.reg ⟨945⟩)) := rfl
theorem equal946 (r : Reach c 1149 s) (l m : Fin 32) (h : l.val/4 = m.val/4) :
    (s.warp l).r32 ⟨946⟩ = (s.warp m).r32 ⟨946⟩ := by
  refine keep (lo := 1140) (hi := 1149) (Instr.wr32 ⟨946⟩)
    (fun w => (w l).r32 ⟨946⟩ = (w m).r32 ⟨946⟩) ?_ (by decide +kernel) ?_ r (by decide)
  · intro i t hw hf;rw [fr32 _ _ _ hw,fr32 _ _ _ hw]; exact hf
  · intro t i rt hk
    rw [k1140] at hk;cases hk
    obtain ⟨u,ru,hu⟩ := prev k1139 (by decide) rt
    obtain ⟨v,rv,hv⟩ := prev k1138 (by decide) ru
    obtain ⟨w,_,hw⟩ := prev k1137 (by decide) rv
    simp only [step,stepActive,onActive,ite_true,hu,hv,hw,stepShflBfly,Src.read]
    exact red_eq c.ar.maxF32 c.ar.maxComm (fun k => (w.warp k).r32 ⟨915⟩) l m h
theorem k1141 : flashAttention[1141]? = some (shfl_sync_bfly_b32 ⟨947⟩ (.reg ⟨918⟩) 2 31 4294967295) := rfl
theorem k1142 : flashAttention[1142]? = some (max_f32 ⟨948⟩ (.reg ⟨918⟩) (.reg ⟨947⟩)) := rfl
theorem k1143 : flashAttention[1143]? = some (shfl_sync_bfly_b32 ⟨949⟩ (.reg ⟨948⟩) 1 31 4294967295) := rfl
theorem k1144 : flashAttention[1144]? = some (max_f32 ⟨950⟩ (.reg ⟨948⟩) (.reg ⟨949⟩)) := rfl
theorem equal950 (r : Reach c 1149 s) (l m : Fin 32) (h : l.val/4 = m.val/4) :
    (s.warp l).r32 ⟨950⟩ = (s.warp m).r32 ⟨950⟩ := by
  refine keep (lo := 1144) (hi := 1149) (Instr.wr32 ⟨950⟩)
    (fun w => (w l).r32 ⟨950⟩ = (w m).r32 ⟨950⟩) ?_ (by decide +kernel) ?_ r (by decide)
  · intro i t hw hf;rw [fr32 _ _ _ hw,fr32 _ _ _ hw]; exact hf
  · intro t i rt hk
    rw [k1144] at hk;cases hk
    obtain ⟨u,ru,hu⟩ := prev k1143 (by decide) rt
    obtain ⟨v,rv,hv⟩ := prev k1142 (by decide) ru
    obtain ⟨w,_,hw⟩ := prev k1141 (by decide) rv
    simp only [step,stepActive,onActive,ite_true,hu,hv,hw,stepShflBfly,Src.read]
    exact red_eq c.ar.maxF32 c.ar.maxComm (fun k => (w.warp k).r32 ⟨918⟩) l m h
theorem equalStore1145 (r : Reach c 1145 s) (l m : Fin 32) (h : l.val/4 = m.val/4) :
    ((#v[⟨922⟩, ⟨926⟩, ⟨930⟩, ⟨934⟩] : Vector Reg32 4).toList.flatMap fun x => bytes32 ((s.warp l).r32 x)) =
    ((#v[⟨922⟩, ⟨926⟩, ⟨930⟩, ⟨934⟩] : Vector Reg32 4).toList.flatMap fun x => bytes32 ((s.warp m).r32 x)) := by
  change (([⟨922⟩, ⟨926⟩, ⟨930⟩, ⟨934⟩] : List Reg32).flatMap fun x => bytes32 ((s.warp l).r32 x)) =
    (([⟨922⟩, ⟨926⟩, ⟨930⟩, ⟨934⟩] : List Reg32).flatMap fun x => bytes32 ((s.warp m).r32 x))
  simp only [List.flatMap_cons, List.flatMap_nil, equal922 r l m h, equal926 r l m h, equal930 r l m h, equal934 r l m h]
theorem equalStore1149 (r : Reach c 1149 s) (l m : Fin 32) (h : l.val/4 = m.val/4) :
    ((#v[⟨938⟩, ⟨942⟩, ⟨946⟩, ⟨950⟩] : Vector Reg32 4).toList.flatMap fun x => bytes32 ((s.warp l).r32 x)) =
    ((#v[⟨938⟩, ⟨942⟩, ⟨946⟩, ⟨950⟩] : Vector Reg32 4).toList.flatMap fun x => bytes32 ((s.warp m).r32 x)) := by
  change (([⟨938⟩, ⟨942⟩, ⟨946⟩, ⟨950⟩] : List Reg32).flatMap fun x => bytes32 ((s.warp l).r32 x)) =
    (([⟨938⟩, ⟨942⟩, ⟨946⟩, ⟨950⟩] : List Reg32).flatMap fun x => bytes32 ((s.warp m).r32 x))
  simp only [List.flatMap_cons, List.flatMap_nil, equal938 r l m h, equal942 r l m h, equal946 r l m h, equal950 r l m h]
theorem k1485 : flashAttention[1485]? = some (shfl_sync_bfly_b32 ⟨1113⟩ (.reg ⟨1091⟩) 2 31 4294967295) := rfl
theorem k1486 : flashAttention[1486]? = some (add_f32 ⟨1114⟩ (.reg ⟨1091⟩) (.reg ⟨1113⟩)) := rfl
theorem k1487 : flashAttention[1487]? = some (shfl_sync_bfly_b32 ⟨1115⟩ (.reg ⟨1114⟩) 1 31 4294967295) := rfl
theorem k1488 : flashAttention[1488]? = some (add_f32 ⟨1116⟩ (.reg ⟨1114⟩) (.reg ⟨1115⟩)) := rfl
theorem equal1116 (r : Reach c 1517 s) (l m : Fin 32) (h : l.val/4 = m.val/4) :
    (s.warp l).r32 ⟨1116⟩ = (s.warp m).r32 ⟨1116⟩ := by
  refine keep (lo := 1488) (hi := 1517) (Instr.wr32 ⟨1116⟩)
    (fun w => (w l).r32 ⟨1116⟩ = (w m).r32 ⟨1116⟩) ?_ (by decide +kernel) ?_ r (by decide)
  · intro i t hw hf;rw [fr32 _ _ _ hw,fr32 _ _ _ hw]; exact hf
  · intro t i rt hk
    rw [k1488] at hk;cases hk
    obtain ⟨u,ru,hu⟩ := prev k1487 (by decide) rt
    obtain ⟨v,rv,hv⟩ := prev k1486 (by decide) ru
    obtain ⟨w,_,hw⟩ := prev k1485 (by decide) rv
    simp only [step,stepActive,onActive,ite_true,hu,hv,hw,stepShflBfly,Src.read]
    exact red_eq c.ar.addF32 (add_comm c.ar) (fun k => (w.warp k).r32 ⟨1091⟩) l m h
theorem k1489 : flashAttention[1489]? = some (shfl_sync_bfly_b32 ⟨1117⟩ (.reg ⟨1094⟩) 2 31 4294967295) := rfl
theorem k1490 : flashAttention[1490]? = some (add_f32 ⟨1118⟩ (.reg ⟨1094⟩) (.reg ⟨1117⟩)) := rfl
theorem k1491 : flashAttention[1491]? = some (shfl_sync_bfly_b32 ⟨1119⟩ (.reg ⟨1118⟩) 1 31 4294967295) := rfl
theorem k1492 : flashAttention[1492]? = some (add_f32 ⟨1120⟩ (.reg ⟨1118⟩) (.reg ⟨1119⟩)) := rfl
theorem equal1120 (r : Reach c 1517 s) (l m : Fin 32) (h : l.val/4 = m.val/4) :
    (s.warp l).r32 ⟨1120⟩ = (s.warp m).r32 ⟨1120⟩ := by
  refine keep (lo := 1492) (hi := 1517) (Instr.wr32 ⟨1120⟩)
    (fun w => (w l).r32 ⟨1120⟩ = (w m).r32 ⟨1120⟩) ?_ (by decide +kernel) ?_ r (by decide)
  · intro i t hw hf;rw [fr32 _ _ _ hw,fr32 _ _ _ hw]; exact hf
  · intro t i rt hk
    rw [k1492] at hk;cases hk
    obtain ⟨u,ru,hu⟩ := prev k1491 (by decide) rt
    obtain ⟨v,rv,hv⟩ := prev k1490 (by decide) ru
    obtain ⟨w,_,hw⟩ := prev k1489 (by decide) rv
    simp only [step,stepActive,onActive,ite_true,hu,hv,hw,stepShflBfly,Src.read]
    exact red_eq c.ar.addF32 (add_comm c.ar) (fun k => (w.warp k).r32 ⟨1094⟩) l m h
theorem k1493 : flashAttention[1493]? = some (shfl_sync_bfly_b32 ⟨1121⟩ (.reg ⟨1097⟩) 2 31 4294967295) := rfl
theorem k1494 : flashAttention[1494]? = some (add_f32 ⟨1122⟩ (.reg ⟨1097⟩) (.reg ⟨1121⟩)) := rfl
theorem k1495 : flashAttention[1495]? = some (shfl_sync_bfly_b32 ⟨1123⟩ (.reg ⟨1122⟩) 1 31 4294967295) := rfl
theorem k1496 : flashAttention[1496]? = some (add_f32 ⟨1124⟩ (.reg ⟨1122⟩) (.reg ⟨1123⟩)) := rfl
theorem equal1124 (r : Reach c 1517 s) (l m : Fin 32) (h : l.val/4 = m.val/4) :
    (s.warp l).r32 ⟨1124⟩ = (s.warp m).r32 ⟨1124⟩ := by
  refine keep (lo := 1496) (hi := 1517) (Instr.wr32 ⟨1124⟩)
    (fun w => (w l).r32 ⟨1124⟩ = (w m).r32 ⟨1124⟩) ?_ (by decide +kernel) ?_ r (by decide)
  · intro i t hw hf;rw [fr32 _ _ _ hw,fr32 _ _ _ hw]; exact hf
  · intro t i rt hk
    rw [k1496] at hk;cases hk
    obtain ⟨u,ru,hu⟩ := prev k1495 (by decide) rt
    obtain ⟨v,rv,hv⟩ := prev k1494 (by decide) ru
    obtain ⟨w,_,hw⟩ := prev k1493 (by decide) rv
    simp only [step,stepActive,onActive,ite_true,hu,hv,hw,stepShflBfly,Src.read]
    exact red_eq c.ar.addF32 (add_comm c.ar) (fun k => (w.warp k).r32 ⟨1097⟩) l m h
theorem k1497 : flashAttention[1497]? = some (shfl_sync_bfly_b32 ⟨1125⟩ (.reg ⟨1100⟩) 2 31 4294967295) := rfl
theorem k1498 : flashAttention[1498]? = some (add_f32 ⟨1126⟩ (.reg ⟨1100⟩) (.reg ⟨1125⟩)) := rfl
theorem k1499 : flashAttention[1499]? = some (shfl_sync_bfly_b32 ⟨1127⟩ (.reg ⟨1126⟩) 1 31 4294967295) := rfl
theorem k1500 : flashAttention[1500]? = some (add_f32 ⟨1128⟩ (.reg ⟨1126⟩) (.reg ⟨1127⟩)) := rfl
theorem equal1128 (r : Reach c 1517 s) (l m : Fin 32) (h : l.val/4 = m.val/4) :
    (s.warp l).r32 ⟨1128⟩ = (s.warp m).r32 ⟨1128⟩ := by
  refine keep (lo := 1500) (hi := 1517) (Instr.wr32 ⟨1128⟩)
    (fun w => (w l).r32 ⟨1128⟩ = (w m).r32 ⟨1128⟩) ?_ (by decide +kernel) ?_ r (by decide)
  · intro i t hw hf;rw [fr32 _ _ _ hw,fr32 _ _ _ hw]; exact hf
  · intro t i rt hk
    rw [k1500] at hk;cases hk
    obtain ⟨u,ru,hu⟩ := prev k1499 (by decide) rt
    obtain ⟨v,rv,hv⟩ := prev k1498 (by decide) ru
    obtain ⟨w,_,hw⟩ := prev k1497 (by decide) rv
    simp only [step,stepActive,onActive,ite_true,hu,hv,hw,stepShflBfly,Src.read]
    exact red_eq c.ar.addF32 (add_comm c.ar) (fun k => (w.warp k).r32 ⟨1100⟩) l m h
theorem k1501 : flashAttention[1501]? = some (shfl_sync_bfly_b32 ⟨1129⟩ (.reg ⟨1103⟩) 2 31 4294967295) := rfl
theorem k1502 : flashAttention[1502]? = some (add_f32 ⟨1130⟩ (.reg ⟨1103⟩) (.reg ⟨1129⟩)) := rfl
theorem k1503 : flashAttention[1503]? = some (shfl_sync_bfly_b32 ⟨1131⟩ (.reg ⟨1130⟩) 1 31 4294967295) := rfl
theorem k1504 : flashAttention[1504]? = some (add_f32 ⟨1132⟩ (.reg ⟨1130⟩) (.reg ⟨1131⟩)) := rfl
theorem equal1132 (r : Reach c 1521 s) (l m : Fin 32) (h : l.val/4 = m.val/4) :
    (s.warp l).r32 ⟨1132⟩ = (s.warp m).r32 ⟨1132⟩ := by
  refine keep (lo := 1504) (hi := 1521) (Instr.wr32 ⟨1132⟩)
    (fun w => (w l).r32 ⟨1132⟩ = (w m).r32 ⟨1132⟩) ?_ (by decide +kernel) ?_ r (by decide)
  · intro i t hw hf;rw [fr32 _ _ _ hw,fr32 _ _ _ hw]; exact hf
  · intro t i rt hk
    rw [k1504] at hk;cases hk
    obtain ⟨u,ru,hu⟩ := prev k1503 (by decide) rt
    obtain ⟨v,rv,hv⟩ := prev k1502 (by decide) ru
    obtain ⟨w,_,hw⟩ := prev k1501 (by decide) rv
    simp only [step,stepActive,onActive,ite_true,hu,hv,hw,stepShflBfly,Src.read]
    exact red_eq c.ar.addF32 (add_comm c.ar) (fun k => (w.warp k).r32 ⟨1103⟩) l m h
theorem k1505 : flashAttention[1505]? = some (shfl_sync_bfly_b32 ⟨1133⟩ (.reg ⟨1106⟩) 2 31 4294967295) := rfl
theorem k1506 : flashAttention[1506]? = some (add_f32 ⟨1134⟩ (.reg ⟨1106⟩) (.reg ⟨1133⟩)) := rfl
theorem k1507 : flashAttention[1507]? = some (shfl_sync_bfly_b32 ⟨1135⟩ (.reg ⟨1134⟩) 1 31 4294967295) := rfl
theorem k1508 : flashAttention[1508]? = some (add_f32 ⟨1136⟩ (.reg ⟨1134⟩) (.reg ⟨1135⟩)) := rfl
theorem equal1136 (r : Reach c 1521 s) (l m : Fin 32) (h : l.val/4 = m.val/4) :
    (s.warp l).r32 ⟨1136⟩ = (s.warp m).r32 ⟨1136⟩ := by
  refine keep (lo := 1508) (hi := 1521) (Instr.wr32 ⟨1136⟩)
    (fun w => (w l).r32 ⟨1136⟩ = (w m).r32 ⟨1136⟩) ?_ (by decide +kernel) ?_ r (by decide)
  · intro i t hw hf;rw [fr32 _ _ _ hw,fr32 _ _ _ hw]; exact hf
  · intro t i rt hk
    rw [k1508] at hk;cases hk
    obtain ⟨u,ru,hu⟩ := prev k1507 (by decide) rt
    obtain ⟨v,rv,hv⟩ := prev k1506 (by decide) ru
    obtain ⟨w,_,hw⟩ := prev k1505 (by decide) rv
    simp only [step,stepActive,onActive,ite_true,hu,hv,hw,stepShflBfly,Src.read]
    exact red_eq c.ar.addF32 (add_comm c.ar) (fun k => (w.warp k).r32 ⟨1106⟩) l m h
theorem k1509 : flashAttention[1509]? = some (shfl_sync_bfly_b32 ⟨1137⟩ (.reg ⟨1109⟩) 2 31 4294967295) := rfl
theorem k1510 : flashAttention[1510]? = some (add_f32 ⟨1138⟩ (.reg ⟨1109⟩) (.reg ⟨1137⟩)) := rfl
theorem k1511 : flashAttention[1511]? = some (shfl_sync_bfly_b32 ⟨1139⟩ (.reg ⟨1138⟩) 1 31 4294967295) := rfl
theorem k1512 : flashAttention[1512]? = some (add_f32 ⟨1140⟩ (.reg ⟨1138⟩) (.reg ⟨1139⟩)) := rfl
theorem equal1140 (r : Reach c 1521 s) (l m : Fin 32) (h : l.val/4 = m.val/4) :
    (s.warp l).r32 ⟨1140⟩ = (s.warp m).r32 ⟨1140⟩ := by
  refine keep (lo := 1512) (hi := 1521) (Instr.wr32 ⟨1140⟩)
    (fun w => (w l).r32 ⟨1140⟩ = (w m).r32 ⟨1140⟩) ?_ (by decide +kernel) ?_ r (by decide)
  · intro i t hw hf;rw [fr32 _ _ _ hw,fr32 _ _ _ hw]; exact hf
  · intro t i rt hk
    rw [k1512] at hk;cases hk
    obtain ⟨u,ru,hu⟩ := prev k1511 (by decide) rt
    obtain ⟨v,rv,hv⟩ := prev k1510 (by decide) ru
    obtain ⟨w,_,hw⟩ := prev k1509 (by decide) rv
    simp only [step,stepActive,onActive,ite_true,hu,hv,hw,stepShflBfly,Src.read]
    exact red_eq c.ar.addF32 (add_comm c.ar) (fun k => (w.warp k).r32 ⟨1109⟩) l m h
theorem k1513 : flashAttention[1513]? = some (shfl_sync_bfly_b32 ⟨1141⟩ (.reg ⟨1112⟩) 2 31 4294967295) := rfl
theorem k1514 : flashAttention[1514]? = some (add_f32 ⟨1142⟩ (.reg ⟨1112⟩) (.reg ⟨1141⟩)) := rfl
theorem k1515 : flashAttention[1515]? = some (shfl_sync_bfly_b32 ⟨1143⟩ (.reg ⟨1142⟩) 1 31 4294967295) := rfl
theorem k1516 : flashAttention[1516]? = some (add_f32 ⟨1144⟩ (.reg ⟨1142⟩) (.reg ⟨1143⟩)) := rfl
theorem equal1144 (r : Reach c 1521 s) (l m : Fin 32) (h : l.val/4 = m.val/4) :
    (s.warp l).r32 ⟨1144⟩ = (s.warp m).r32 ⟨1144⟩ := by
  refine keep (lo := 1516) (hi := 1521) (Instr.wr32 ⟨1144⟩)
    (fun w => (w l).r32 ⟨1144⟩ = (w m).r32 ⟨1144⟩) ?_ (by decide +kernel) ?_ r (by decide)
  · intro i t hw hf;rw [fr32 _ _ _ hw,fr32 _ _ _ hw]; exact hf
  · intro t i rt hk
    rw [k1516] at hk;cases hk
    obtain ⟨u,ru,hu⟩ := prev k1515 (by decide) rt
    obtain ⟨v,rv,hv⟩ := prev k1514 (by decide) ru
    obtain ⟨w,_,hw⟩ := prev k1513 (by decide) rv
    simp only [step,stepActive,onActive,ite_true,hu,hv,hw,stepShflBfly,Src.read]
    exact red_eq c.ar.addF32 (add_comm c.ar) (fun k => (w.warp k).r32 ⟨1112⟩) l m h
theorem equalStore1517 (r : Reach c 1517 s) (l m : Fin 32) (h : l.val/4 = m.val/4) :
    ((#v[⟨1116⟩, ⟨1120⟩, ⟨1124⟩, ⟨1128⟩] : Vector Reg32 4).toList.flatMap fun x => bytes32 ((s.warp l).r32 x)) =
    ((#v[⟨1116⟩, ⟨1120⟩, ⟨1124⟩, ⟨1128⟩] : Vector Reg32 4).toList.flatMap fun x => bytes32 ((s.warp m).r32 x)) := by
  change (([⟨1116⟩, ⟨1120⟩, ⟨1124⟩, ⟨1128⟩] : List Reg32).flatMap fun x => bytes32 ((s.warp l).r32 x)) =
    (([⟨1116⟩, ⟨1120⟩, ⟨1124⟩, ⟨1128⟩] : List Reg32).flatMap fun x => bytes32 ((s.warp m).r32 x))
  simp only [List.flatMap_cons, List.flatMap_nil, equal1116 r l m h, equal1120 r l m h, equal1124 r l m h, equal1128 r l m h]
theorem equalStore1521 (r : Reach c 1521 s) (l m : Fin 32) (h : l.val/4 = m.val/4) :
    ((#v[⟨1132⟩, ⟨1136⟩, ⟨1140⟩, ⟨1144⟩] : Vector Reg32 4).toList.flatMap fun x => bytes32 ((s.warp l).r32 x)) =
    ((#v[⟨1132⟩, ⟨1136⟩, ⟨1140⟩, ⟨1144⟩] : Vector Reg32 4).toList.flatMap fun x => bytes32 ((s.warp m).r32 x)) := by
  change (([⟨1132⟩, ⟨1136⟩, ⟨1140⟩, ⟨1144⟩] : List Reg32).flatMap fun x => bytes32 ((s.warp l).r32 x)) =
    (([⟨1132⟩, ⟨1136⟩, ⟨1140⟩, ⟨1144⟩] : List Reg32).flatMap fun x => bytes32 ((s.warp m).r32 x))
  simp only [List.flatMap_cons, List.flatMap_nil, equal1132 r l m h, equal1136 r l m h, equal1140 r l m h, equal1144 r l m h]
end FA
--- AGENT
