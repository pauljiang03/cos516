--- AGENT
import Agent.Moe2.Helper.Offset

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
open Instr
namespace Offset
open Parity (staged)


theorem at225 (ar : Arith) (s t : State) (h : Rel 225 s t) : One ar 225 s t := by
  have ka : staged[225]? = some (add_s32 ⟨297⟩ (.reg ⟨106⟩) 8192) := rfl
  left
  refine ⟨step ar _ s,warpStep_next ka (control_plain _ _ rfl),f_drop rfl,?_⟩
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact LaneEq.set32_left (h.eq.lane l) ((s.warp l).r32 ⟨106⟩ + 8192) (d := ⟨297⟩) rfl
  · change ((s.warp l).r32 ⟨106⟩ + 8192) = (s.warp l).r32 ⟨106⟩ + 8192
    rfl

theorem at227 (ar : Arith) (s t : State) (h : Rel 227 s t) : One ar 227 s t := by
  have ka : staged[227]? = some (mov_b32 ⟨300⟩ 1) := rfl
  have kb : moeGemm2B[f 227]? = some (mov_b32 ⟨300⟩ 0) := B_get ka rfl
  right; right
  refine ⟨⟨227+1,.running⟩,step ar (mov_b32 ⟨300⟩ 1) s,step ar (mov_b32 ⟨300⟩ 0) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 227) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact LaneEq.set32_right (LaneEq.set32_left (h.eq.lane l) (1 : BitVec 32) (d := ⟨300⟩) rfl) (0 : BitVec 32) (d := ⟨300⟩) rfl
  · change (s.warp l).r32 ⟨297⟩ = (s.warp l).r32 ⟨106⟩ + 8192 ∧
      (1 : BitVec 32) = 1 ∧
      (0 : BitVec 32) = (((1 : BitVec 32) <<< (12 : Nat)) ^^^ 4096)
    have hl := h.inv l
    change (s.warp l).r32 ⟨297⟩ = (s.warp l).r32 ⟨106⟩ + 8192 at hl
    exact ⟨hl, rfl, rfl⟩

theorem at228 (ar : Arith) (s t : State) (h : Rel 228 s t) : One ar 228 s t := by
  have ka : staged[228]? = some (mov_b32 ⟨298⟩ (.reg ⟨106⟩)) := rfl
  have kb : moeGemm2B[f 228]? = some (mov_b32 ⟨298⟩ (.reg ⟨106⟩)) := B_get ka rfl
  right; right
  refine ⟨⟨228+1,.running⟩,step ar (mov_b32 ⟨298⟩ (.reg ⟨106⟩)) s,step ar (mov_b32 ⟨298⟩ (.reg ⟨106⟩)) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 228) rfl]
  refine ⟨?_,fun l => ?_⟩
  · exact stepActive_congr ar (mov_b32 ⟨298⟩ (.reg ⟨106⟩)) (fun _ => true) s t rfl h.eq
  · change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨106⟩ = (s.warp l).r32 ⟨106⟩ + (t.warp l).r32 ⟨300⟩ ∧
      (s.warp l).r32 ⟨297⟩ = (s.warp l).r32 ⟨106⟩ + 8192
    have hl := h.inv l
    change (s.warp l).r32 ⟨297⟩ = (s.warp l).r32 ⟨106⟩ + 8192 ∧
      (s.warp l).r32 ⟨300⟩ = 1 ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) at hl
    obtain ⟨hbase, hinit, hopposite⟩ := hl
    refine ⟨Or.inr hinit,hopposite,?_,hbase⟩
    rw [hopposite,hinit,show ((1 : BitVec 32) <<< (12 : Nat)) ^^^ 4096 = 0 by decide]
    exact (BitVec.add_zero _).symm

theorem at230 (ar : Arith) (s t : State) (h : Rel 230 s t) : One ar 230 s t := by
  have ka : staged[230]? = some (setp_lt_s32 ⟨9⟩ (.reg ⟨333⟩) (.reg ⟨32⟩)) := rfl
  have kb : moeGemm2B[f 230]? = some (setp_lt_s32 ⟨9⟩ (.reg ⟨333⟩) (.reg ⟨32⟩)) := B_get ka rfl
  right; right
  refine ⟨⟨230+1,.running⟩,step ar (setp_lt_s32 ⟨9⟩ (.reg ⟨333⟩) (.reg ⟨32⟩)) s,step ar (setp_lt_s32 ⟨9⟩ (.reg ⟨333⟩) (.reg ⟨32⟩)) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 230) rfl]
  refine ⟨?_,fun l => ?_⟩
  · exact stepActive_congr ar (setp_lt_s32 ⟨9⟩ (.reg ⟨333⟩) (.reg ⟨32⟩)) (fun _ => true) s t rfl h.eq
  · change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨298⟩ = (s.warp l).r32 ⟨106⟩ + (t.warp l).r32 ⟨300⟩ ∧
      (s.warp l).r32 ⟨297⟩ = (s.warp l).r32 ⟨298⟩ + 8192
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨298⟩ = (s.warp l).r32 ⟨106⟩ + (t.warp l).r32 ⟨300⟩ ∧
      (s.warp l).r32 ⟨297⟩ = (s.warp l).r32 ⟨298⟩ + 8192 at hl
    obtain ⟨hvalid, hopposite, hread, hright⟩ := hl
    exact ⟨hvalid,hopposite,hread,hright⟩

theorem at234 (ar : Arith) (s t : State) (h : Rel 234 s t) : One ar 234 s t := by
  have ka : staged[234]? = some (add_s32 ⟨170⟩ (.reg ⟨297⟩) (.reg ⟨34⟩)) := rfl
  have kb : moeGemm2B[f 234]? = some (add_s32 ⟨170⟩ (.reg ⟨298⟩) (.reg ⟨34⟩)) := B_get ka rfl
  right; right
  refine ⟨⟨234+1,.running⟩,step ar (add_s32 ⟨170⟩ (.reg ⟨297⟩) (.reg ⟨34⟩)) s,step ar (add_s32 ⟨170⟩ (.reg ⟨298⟩) (.reg ⟨34⟩)) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 234) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact LaneEq.set32_right (LaneEq.set32_left (h.eq.lane l) ((s.warp l).r32 ⟨297⟩ + (s.warp l).r32 ⟨34⟩) (d := ⟨170⟩) rfl) ((t.warp l).r32 ⟨298⟩ + (t.warp l).r32 ⟨34⟩) (d := ⟨170⟩) rfl
  · change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨298⟩ = (s.warp l).r32 ⟨106⟩ + (t.warp l).r32 ⟨300⟩ ∧
      (s.warp l).r32 ⟨297⟩ = (s.warp l).r32 ⟨298⟩ + 8192 ∧
      ((s.warp l).r32 ⟨297⟩ + (s.warp l).r32 ⟨34⟩) = ((t.warp l).r32 ⟨298⟩ + (t.warp l).r32 ⟨34⟩) + 8192
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨298⟩ = (s.warp l).r32 ⟨106⟩ + (t.warp l).r32 ⟨300⟩ ∧
      (s.warp l).r32 ⟨297⟩ = (s.warp l).r32 ⟨298⟩ + 8192 at hl
    obtain ⟨hvalid, hopposite, hread, hright⟩ := hl
    refine ⟨hvalid,hopposite,hread,hright,?_⟩
    rw [hright,(h.eq.lane l).r32 ⟨298⟩ rfl,(h.eq.lane l).r32 ⟨34⟩ rfl,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_comm (8192 : BitVec 32)]

theorem at235 (ar : Arith) (s t : State) (h : Rel 235 s t) : One ar 235 s t := by
  have ka : staged[235]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨156⟩, ⟨157⟩, ⟨158⟩, ⟨159⟩] ⟨⟨170⟩, 0⟩) := rfl
  have kb : moeGemm2B[f 235]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨156⟩, ⟨157⟩, ⟨158⟩, ⟨159⟩] ⟨⟨170⟩, 8192⟩) := B_get ka rfl
  right; right
  refine ⟨⟨235+1,.running⟩,step ar (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨156⟩, ⟨157⟩, ⟨158⟩, ⟨159⟩] ⟨⟨170⟩, 0⟩) s,step ar (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨156⟩, ⟨157⟩, ⟨158⟩, ⟨159⟩] ⟨⟨170⟩, 8192⟩) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 235) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine matrix ar h.eq _ _ _ (fun l => ?_)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨298⟩ = (s.warp l).r32 ⟨106⟩ + (t.warp l).r32 ⟨300⟩ ∧
      (s.warp l).r32 ⟨297⟩ = (s.warp l).r32 ⟨298⟩ + 8192 ∧
      (s.warp l).r32 ⟨170⟩ = (t.warp l).r32 ⟨170⟩ + 8192 at hl
    obtain ⟨hvalid, hopposite, hread, hright, hldm⟩ := hl
    simp only [Addr.read,hldm,BitVec.add_assoc]
    rfl
  · rw [unchanged ar (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨156⟩, ⟨157⟩, ⟨158⟩, ⟨159⟩] ⟨⟨170⟩, 0⟩) rfl s l,unchanged ar (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨156⟩, ⟨157⟩, ⟨158⟩, ⟨159⟩] ⟨⟨170⟩, 8192⟩) rfl t l]
    exact h.inv l

theorem at236 (ar : Arith) (s t : State) (h : Rel 236 s t) : One ar 236 s t := by
  have ka : staged[236]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨160⟩, ⟨161⟩, ⟨162⟩, ⟨163⟩] ⟨⟨170⟩, 2048⟩) := rfl
  have kb : moeGemm2B[f 236]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨160⟩, ⟨161⟩, ⟨162⟩, ⟨163⟩] ⟨⟨170⟩, 10240⟩) := B_get ka rfl
  right; right
  refine ⟨⟨236+1,.running⟩,step ar (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨160⟩, ⟨161⟩, ⟨162⟩, ⟨163⟩] ⟨⟨170⟩, 2048⟩) s,step ar (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨160⟩, ⟨161⟩, ⟨162⟩, ⟨163⟩] ⟨⟨170⟩, 10240⟩) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 236) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine matrix ar h.eq _ _ _ (fun l => ?_)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨298⟩ = (s.warp l).r32 ⟨106⟩ + (t.warp l).r32 ⟨300⟩ ∧
      (s.warp l).r32 ⟨297⟩ = (s.warp l).r32 ⟨298⟩ + 8192 ∧
      (s.warp l).r32 ⟨170⟩ = (t.warp l).r32 ⟨170⟩ + 8192 at hl
    obtain ⟨hvalid, hopposite, hread, hright, hldm⟩ := hl
    simp only [Addr.read,hldm,BitVec.add_assoc]
    rfl
  · rw [unchanged ar (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨160⟩, ⟨161⟩, ⟨162⟩, ⟨163⟩] ⟨⟨170⟩, 2048⟩) rfl s l,unchanged ar (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨160⟩, ⟨161⟩, ⟨162⟩, ⟨163⟩] ⟨⟨170⟩, 10240⟩) rfl t l]
    exact h.inv l

theorem at245 (ar : Arith) (s t : State) (h : Rel 245 s t) : One ar 245 s t := by
  have ka : staged[245]? = some (xor_b32 ⟨300⟩ (.reg ⟨300⟩) 1) := rfl
  have kb : moeGemm2B[f 245]? = some (xor_b32 ⟨300⟩ (.reg ⟨300⟩) 4096) := B_get ka rfl
  right; right
  refine ⟨⟨245+1,.running⟩,step ar (xor_b32 ⟨300⟩ (.reg ⟨300⟩) 1) s,step ar (xor_b32 ⟨300⟩ (.reg ⟨300⟩) 4096) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 245) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact LaneEq.set32_right (LaneEq.set32_left (h.eq.lane l) ((s.warp l).r32 ⟨300⟩ ^^^ 1) (d := ⟨300⟩) rfl) ((t.warp l).r32 ⟨300⟩ ^^^ 4096) (d := ⟨300⟩) rfl
  · change (((s.warp l).r32 ⟨300⟩ ^^^ 1) = 0 ∨ ((s.warp l).r32 ⟨300⟩ ^^^ 1) = 1) ∧
      ((t.warp l).r32 ⟨300⟩ ^^^ 4096) = ((((s.warp l).r32 ⟨300⟩ ^^^ 1) <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨298⟩ = (s.warp l).r32 ⟨106⟩ + (((s.warp l).r32 ⟨300⟩ ^^^ 1) <<< (12 : Nat))
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨298⟩ = (s.warp l).r32 ⟨106⟩ + (t.warp l).r32 ⟨300⟩ ∧
      (s.warp l).r32 ⟨297⟩ = (s.warp l).r32 ⟨298⟩ + 8192 ∧
      (s.warp l).r32 ⟨170⟩ = (t.warp l).r32 ⟨170⟩ + 8192 at hl
    obtain ⟨hvalid, hopposite, hread, hright, hldm⟩ := hl
    rw [hread,hopposite]
    rcases hvalid with hz|hz <;> rw [hz] <;> exact ⟨by decide,by decide,rfl⟩

theorem at246 (ar : Arith) (s t : State) (h : Rel 246 s t) : One ar 246 s t := by
  have ka : staged[246]? = some (setp_lt_s32 ⟨12⟩ (.reg ⟨8⟩) (.reg ⟨296⟩)) := rfl
  have kb : moeGemm2B[f 246]? = some (setp_lt_s32 ⟨12⟩ (.reg ⟨8⟩) (.reg ⟨296⟩)) := B_get ka rfl
  right; right
  refine ⟨⟨246+1,.running⟩,step ar (setp_lt_s32 ⟨12⟩ (.reg ⟨8⟩) (.reg ⟨296⟩)) s,step ar (setp_lt_s32 ⟨12⟩ (.reg ⟨8⟩) (.reg ⟨296⟩)) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 246) rfl]
  refine ⟨?_,fun l => ?_⟩
  · exact stepActive_congr ar (setp_lt_s32 ⟨12⟩ (.reg ⟨8⟩) (.reg ⟨296⟩)) (fun _ => true) s t rfl h.eq
  · change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨298⟩ = (s.warp l).r32 ⟨106⟩ + ((s.warp l).r32 ⟨300⟩ <<< (12 : Nat))
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨298⟩ = (s.warp l).r32 ⟨106⟩ + ((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) at hl
    obtain ⟨hvalid, hopposite, hwrite⟩ := hl
    exact ⟨hvalid,hopposite,hwrite⟩

theorem at247 (ar : Arith) (s t : State) (h : Rel 247 s t) : One ar 247 s t := by
  have ka : staged[247]? = some (shl_b32 ⟨172⟩ (.reg ⟨300⟩) 12) := rfl
  left
  refine ⟨step ar _ s,warpStep_next ka (control_plain _ _ rfl),f_drop rfl,?_⟩
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact LaneEq.set32_left (h.eq.lane l) ((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) (d := ⟨172⟩) rfl
  · change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      ((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨298⟩ = (s.warp l).r32 ⟨106⟩ + ((s.warp l).r32 ⟨300⟩ <<< (12 : Nat))
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨298⟩ = (s.warp l).r32 ⟨106⟩ + ((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) at hl
    obtain ⟨hvalid, hopposite, hwrite⟩ := hl
    exact ⟨hvalid,hopposite,rfl,hwrite⟩

theorem at248 (ar : Arith) (s t : State) (h : Rel 248 s t) : One ar 248 s t := by
  have ka : staged[248]? = some (add_s32 ⟨173⟩ (.reg ⟨106⟩) (.reg ⟨172⟩)) := rfl
  left
  refine ⟨step ar _ s,warpStep_next ka (control_plain _ _ rfl),f_drop rfl,?_⟩
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact LaneEq.set32_left (h.eq.lane l) ((s.warp l).r32 ⟨106⟩ + (s.warp l).r32 ⟨172⟩) (d := ⟨173⟩) rfl
  · change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) ∧
      ((s.warp l).r32 ⟨106⟩ + (s.warp l).r32 ⟨172⟩) = (s.warp l).r32 ⟨298⟩
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨298⟩ = (s.warp l).r32 ⟨106⟩ + ((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) at hl
    obtain ⟨hvalid, hopposite, hoffset, hwrite⟩ := hl
    exact ⟨hvalid,hopposite,hoffset,by rw [hoffset,hwrite]⟩

theorem at250 (ar : Arith) (s t : State) (h : Rel 250 s t) : One ar 250 s t := by
  have ka : staged[250]? = some (add_s32 ⟨145⟩ (.reg ⟨173⟩) (.reg ⟨10⟩)) := rfl
  have kb : moeGemm2B[f 250]? = some (add_s32 ⟨145⟩ (.reg ⟨298⟩) (.reg ⟨10⟩)) := B_get ka rfl
  right; right
  refine ⟨⟨250+1,.running⟩,step ar (add_s32 ⟨145⟩ (.reg ⟨173⟩) (.reg ⟨10⟩)) s,step ar (add_s32 ⟨145⟩ (.reg ⟨298⟩) (.reg ⟨10⟩)) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 250) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    refine LaneEq.set32 (h.eq.lane l) (d := ⟨145⟩) (va := ((s.warp l).r32 ⟨173⟩ + (s.warp l).r32 ⟨10⟩)) (vb := ((t.warp l).r32 ⟨298⟩ + (t.warp l).r32 ⟨10⟩)) ?_
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨173⟩ = (s.warp l).r32 ⟨298⟩ at hl
    obtain ⟨hvalid, hopposite, hoffset, hreuse⟩ := hl
    rw [hreuse,(h.eq.lane l).r32 ⟨298⟩ rfl,(h.eq.lane l).r32 ⟨10⟩ rfl]
  · change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨173⟩ = (s.warp l).r32 ⟨298⟩ at hl
    obtain ⟨hvalid, hopposite, hoffset, hreuse⟩ := hl
    exact ⟨hvalid,hopposite,hoffset⟩

theorem at251 (ar : Arith) (s t : State) (h : Rel 251 s t) : One ar 251 s t := by
  have ka : staged[251]? = some (selp_b32 ⟨174⟩ 16 0 ⟨12⟩) := rfl
  have kb : moeGemm2B[f 251]? = some (and_pred ⟨13⟩ ⟨9⟩ ⟨12⟩) := B_get ka rfl
  right; right
  refine ⟨⟨251+1,.running⟩,step ar (selp_b32 ⟨174⟩ 16 0 ⟨12⟩) s,step ar (and_pred ⟨13⟩ ⟨9⟩ ⟨12⟩) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 251) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact rightP (LaneEq.set32_left (h.eq.lane l) (if (s.warp l).pred ⟨12⟩ then (16 : BitVec 32) else 0) (d := ⟨174⟩) rfl) ((t.warp l).pred ⟨9⟩ && (t.warp l).pred ⟨12⟩) (p := ⟨13⟩) rfl
  · change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) ∧
      (if (s.warp l).pred ⟨12⟩ then (16 : BitVec 32) else 0) = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      ((t.warp l).pred ⟨9⟩ && (t.warp l).pred ⟨12⟩) = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) at hl
    obtain ⟨hvalid, hopposite, hoffset⟩ := hl
    exact ⟨hvalid,hopposite,hoffset,rfl,by rw [(h.eq.lane l).pred ⟨9⟩ rfl,(h.eq.lane l).pred ⟨12⟩ rfl]⟩

theorem at252 (ar : Arith) (s t : State) (h : Rel 252 s t) : One ar 252 s t := by
  have ka : staged[252]? = some (selp_b32 ⟨175⟩ (.reg ⟨174⟩) 0 ⟨2⟩) := rfl
  have kb : moeGemm2B[f 252]? = some (and_pred ⟨10⟩ ⟨13⟩ ⟨2⟩) := B_get ka rfl
  right; right
  refine ⟨⟨252+1,.running⟩,step ar (selp_b32 ⟨175⟩ (.reg ⟨174⟩) 0 ⟨2⟩) s,step ar (and_pred ⟨10⟩ ⟨13⟩ ⟨2⟩) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 252) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact rightP (LaneEq.set32_left (h.eq.lane l) (if (s.warp l).pred ⟨2⟩ then (s.warp l).r32 ⟨174⟩ else 0) (d := ⟨175⟩) rfl) ((t.warp l).pred ⟨13⟩ && (t.warp l).pred ⟨2⟩) (p := ⟨10⟩) rfl
  · change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨174⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩) ∧
      (if (s.warp l).pred ⟨2⟩ then (s.warp l).r32 ⟨174⟩ else 0) = (if (s.warp l).pred ⟨2⟩ then (s.warp l).r32 ⟨174⟩ else 0) ∧
      ((t.warp l).pred ⟨13⟩ && (t.warp l).pred ⟨2⟩) = ((t.warp l).pred ⟨13⟩ && (s.warp l).pred ⟨2⟩)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨174⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩) at hl
    obtain ⟨hvalid, hopposite, hoffset, hmask, hpred⟩ := hl
    exact ⟨hvalid,hopposite,hoffset,hmask,hpred,rfl,by rw [(h.eq.lane l).pred ⟨2⟩ rfl]⟩

theorem at253 (ar : Arith) (s t : State) (h : Rel 253 s t) : One ar 253 s t := by
  have ka : staged[253]? = some (selp_b32 ⟨146⟩ (.reg ⟨175⟩) 0 ⟨9⟩) := rfl
  have kb : moeGemm2B[f 253]? = some (selp_b32 ⟨146⟩ 16 0 ⟨10⟩) := B_get ka rfl
  right; right
  refine ⟨⟨253+1,.running⟩,step ar (selp_b32 ⟨146⟩ (.reg ⟨175⟩) 0 ⟨9⟩) s,step ar (selp_b32 ⟨146⟩ 16 0 ⟨10⟩) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 253) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    refine LaneEq.set32 (h.eq.lane l) (d := ⟨146⟩) (va := (if (s.warp l).pred ⟨9⟩ then (s.warp l).r32 ⟨175⟩ else 0)) (vb := (if (t.warp l).pred ⟨10⟩ then (16 : BitVec 32) else 0)) ?_
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨174⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩) ∧
      (s.warp l).r32 ⟨175⟩ = (if (s.warp l).pred ⟨2⟩ then (s.warp l).r32 ⟨174⟩ else 0) ∧
      (t.warp l).pred ⟨10⟩ = ((t.warp l).pred ⟨13⟩ && (s.warp l).pred ⟨2⟩) at hl
    obtain ⟨hvalid, hopposite, hoffset, hmask, hpred, hone, hrowA⟩ := hl
    rw [hone,hrowA,hpred,hmask]
    cases (s.warp l).pred ⟨9⟩ <;> cases (s.warp l).pred ⟨2⟩ <;> simp
  · change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨174⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨174⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩) ∧
      (s.warp l).r32 ⟨175⟩ = (if (s.warp l).pred ⟨2⟩ then (s.warp l).r32 ⟨174⟩ else 0) ∧
      (t.warp l).pred ⟨10⟩ = ((t.warp l).pred ⟨13⟩ && (s.warp l).pred ⟨2⟩) at hl
    obtain ⟨hvalid, hopposite, hoffset, hmask, hpred, hone, hrowA⟩ := hl
    exact ⟨hvalid,hopposite,hoffset,hmask,hpred⟩

theorem at256 (ar : Arith) (s t : State) (h : Rel 256 s t) : One ar 256 s t := by
  have ka : staged[256]? = some (selp_b32 ⟨176⟩ (.reg ⟨174⟩) 0 ⟨3⟩) := rfl
  have kb : moeGemm2B[f 256]? = some (and_pred ⟨11⟩ ⟨13⟩ ⟨3⟩) := B_get ka rfl
  right; right
  refine ⟨⟨256+1,.running⟩,step ar (selp_b32 ⟨176⟩ (.reg ⟨174⟩) 0 ⟨3⟩) s,step ar (and_pred ⟨11⟩ ⟨13⟩ ⟨3⟩) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 256) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact rightP (LaneEq.set32_left (h.eq.lane l) (if (s.warp l).pred ⟨3⟩ then (s.warp l).r32 ⟨174⟩ else 0) (d := ⟨176⟩) rfl) ((t.warp l).pred ⟨13⟩ && (t.warp l).pred ⟨3⟩) (p := ⟨11⟩) rfl
  · change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨174⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩) ∧
      (if (s.warp l).pred ⟨3⟩ then (s.warp l).r32 ⟨174⟩ else 0) = (if (s.warp l).pred ⟨3⟩ then (s.warp l).r32 ⟨174⟩ else 0) ∧
      ((t.warp l).pred ⟨13⟩ && (t.warp l).pred ⟨3⟩) = ((t.warp l).pred ⟨13⟩ && (s.warp l).pred ⟨3⟩)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨174⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩) at hl
    obtain ⟨hvalid, hopposite, hoffset, hmask, hpred⟩ := hl
    exact ⟨hvalid,hopposite,hoffset,hmask,hpred,rfl,by rw [(h.eq.lane l).pred ⟨3⟩ rfl]⟩

theorem at257 (ar : Arith) (s t : State) (h : Rel 257 s t) : One ar 257 s t := by
  have ka : staged[257]? = some (selp_b32 ⟨148⟩ (.reg ⟨176⟩) 0 ⟨9⟩) := rfl
  have kb : moeGemm2B[f 257]? = some (selp_b32 ⟨148⟩ 16 0 ⟨11⟩) := B_get ka rfl
  right; right
  refine ⟨⟨257+1,.running⟩,step ar (selp_b32 ⟨148⟩ (.reg ⟨176⟩) 0 ⟨9⟩) s,step ar (selp_b32 ⟨148⟩ 16 0 ⟨11⟩) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 257) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    refine LaneEq.set32 (h.eq.lane l) (d := ⟨148⟩) (va := (if (s.warp l).pred ⟨9⟩ then (s.warp l).r32 ⟨176⟩ else 0)) (vb := (if (t.warp l).pred ⟨11⟩ then (16 : BitVec 32) else 0)) ?_
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨174⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩) ∧
      (s.warp l).r32 ⟨176⟩ = (if (s.warp l).pred ⟨3⟩ then (s.warp l).r32 ⟨174⟩ else 0) ∧
      (t.warp l).pred ⟨11⟩ = ((t.warp l).pred ⟨13⟩ && (s.warp l).pred ⟨3⟩) at hl
    obtain ⟨hvalid, hopposite, hoffset, hmask, hpred, htwo, hrowB⟩ := hl
    rw [htwo,hrowB,hpred,hmask]
    cases (s.warp l).pred ⟨9⟩ <;> cases (s.warp l).pred ⟨3⟩ <;> simp
  · change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨174⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨174⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩) ∧
      (s.warp l).r32 ⟨176⟩ = (if (s.warp l).pred ⟨3⟩ then (s.warp l).r32 ⟨174⟩ else 0) ∧
      (t.warp l).pred ⟨11⟩ = ((t.warp l).pred ⟨13⟩ && (s.warp l).pred ⟨3⟩) at hl
    obtain ⟨hvalid, hopposite, hoffset, hmask, hpred, htwo, hrowB⟩ := hl
    exact ⟨hvalid,hopposite,hoffset,hmask,hpred⟩

theorem at261 (ar : Arith) (s t : State) (h : Rel 261 s t) : One ar 261 s t := by
  have ka : staged[261]? = some (selp_b32 ⟨151⟩ (.reg ⟨174⟩) 0 ⟨9⟩) := rfl
  have kb : moeGemm2B[f 261]? = some (selp_b32 ⟨151⟩ 16 0 ⟨13⟩) := B_get ka rfl
  right; right
  refine ⟨⟨261+1,.running⟩,step ar (selp_b32 ⟨151⟩ (.reg ⟨174⟩) 0 ⟨9⟩) s,step ar (selp_b32 ⟨151⟩ 16 0 ⟨13⟩) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 261) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact LaneEq.set32_right (LaneEq.set32_left (h.eq.lane l) (if (s.warp l).pred ⟨9⟩ then (s.warp l).r32 ⟨174⟩ else 0) (d := ⟨151⟩) rfl) (if (t.warp l).pred ⟨13⟩ then (16 : BitVec 32) else 0) (d := ⟨151⟩) rfl
  · change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) ∧
      (if (s.warp l).pred ⟨9⟩ then (s.warp l).r32 ⟨174⟩ else 0) = (if (t.warp l).pred ⟨13⟩ then (16 : BitVec 32) else 0)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨174⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩) at hl
    obtain ⟨hvalid, hopposite, hoffset, hmask, hpred⟩ := hl
    refine ⟨hvalid,hopposite,hoffset,?_⟩
    rw [hpred,hmask]
    cases (s.warp l).pred ⟨9⟩ <;> simp

theorem at262 (ar : Arith) (s t : State) (h : Rel 262 s t) : One ar 262 s t := by
  have ka : staged[262]? = some (cp_async_cg_shared_global ⟨⟨149⟩, 0⟩ ⟨⟨64⟩, 0⟩ (.reg ⟨151⟩)) := rfl
  have kb : moeGemm2B[f 262]? = some (cp_async_cg_shared_global ⟨⟨149⟩, 0⟩ ⟨⟨64⟩, 0⟩ (.reg ⟨151⟩)) := B_get ka rfl
  right; right
  refine ⟨⟨262+1,.running⟩,step ar (cp_async_cg_shared_global ⟨⟨149⟩, 0⟩ ⟨⟨64⟩, 0⟩ (.reg ⟨151⟩)) s,step ar (cp_async_cg_shared_global ⟨⟨149⟩, 0⟩ ⟨⟨64⟩, 0⟩ (.reg ⟨151⟩)) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 262) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine copy ar h.eq _ _ rfl (fun l => ?_)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨151⟩ = (t.warp l).r32 ⟨151⟩ at hl
    obtain ⟨hvalid, hopposite, hoffset, hcopy⟩ := hl
    exact hcopy
  · rw [unchanged ar (cp_async_cg_shared_global ⟨⟨149⟩, 0⟩ ⟨⟨64⟩, 0⟩ (.reg ⟨151⟩)) rfl s l,unchanged ar (cp_async_cg_shared_global ⟨⟨149⟩, 0⟩ ⟨⟨64⟩, 0⟩ (.reg ⟨151⟩)) rfl t l]
    exact h.inv l

theorem at264 (ar : Arith) (s t : State) (h : Rel 264 s t) : One ar 264 s t := by
  have ka : staged[264]? = some (cp_async_cg_shared_global ⟨⟨150⟩, 0⟩ ⟨⟨65⟩, 0⟩ (.reg ⟨151⟩)) := rfl
  have kb : moeGemm2B[f 264]? = some (cp_async_cg_shared_global ⟨⟨150⟩, 0⟩ ⟨⟨65⟩, 0⟩ (.reg ⟨151⟩)) := B_get ka rfl
  right; right
  refine ⟨⟨264+1,.running⟩,step ar (cp_async_cg_shared_global ⟨⟨150⟩, 0⟩ ⟨⟨65⟩, 0⟩ (.reg ⟨151⟩)) s,step ar (cp_async_cg_shared_global ⟨⟨150⟩, 0⟩ ⟨⟨65⟩, 0⟩ (.reg ⟨151⟩)) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 264) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine copy ar h.eq _ _ rfl (fun l => ?_)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨151⟩ = (t.warp l).r32 ⟨151⟩ at hl
    obtain ⟨hvalid, hopposite, hoffset, hcopy⟩ := hl
    exact hcopy
  · rw [unchanged ar (cp_async_cg_shared_global ⟨⟨150⟩, 0⟩ ⟨⟨65⟩, 0⟩ (.reg ⟨151⟩)) rfl s l,unchanged ar (cp_async_cg_shared_global ⟨⟨150⟩, 0⟩ ⟨⟨65⟩, 0⟩ (.reg ⟨151⟩)) rfl t l]
    exact h.inv l

theorem at266 (ar : Arith) (s t : State) (h : Rel 266 s t) : One ar 266 s t := by
  have ka : staged[266]? = some (xor_b32 ⟨180⟩ (.reg ⟨172⟩) 4096) := rfl
  left
  refine ⟨step ar _ s,warpStep_next ka (control_plain _ _ rfl),f_drop rfl,?_⟩
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact LaneEq.set32_left (h.eq.lane l) ((s.warp l).r32 ⟨172⟩ ^^^ 4096) (d := ⟨180⟩) rfl
  · change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      ((s.warp l).r32 ⟨172⟩ ^^^ 4096) = (t.warp l).r32 ⟨300⟩
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨300⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨151⟩ = (t.warp l).r32 ⟨151⟩ at hl
    obtain ⟨hvalid, hopposite, hoffset, hcopy⟩ := hl
    exact ⟨hvalid,hopposite,by rw [hoffset,hopposite]⟩

theorem at267 (ar : Arith) (s t : State) (h : Rel 267 s t) : One ar 267 s t := by
  have ka : staged[267]? = some (add_s32 ⟨298⟩ (.reg ⟨106⟩) (.reg ⟨180⟩)) := rfl
  have kb : moeGemm2B[f 267]? = some (add_s32 ⟨298⟩ (.reg ⟨106⟩) (.reg ⟨300⟩)) := B_get ka rfl
  right; right
  refine ⟨⟨267+1,.running⟩,step ar (add_s32 ⟨298⟩ (.reg ⟨106⟩) (.reg ⟨180⟩)) s,step ar (add_s32 ⟨298⟩ (.reg ⟨106⟩) (.reg ⟨300⟩)) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 267) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    refine LaneEq.set32 (h.eq.lane l) (d := ⟨298⟩) (va := ((s.warp l).r32 ⟨106⟩ + (s.warp l).r32 ⟨180⟩)) (vb := ((t.warp l).r32 ⟨106⟩ + (t.warp l).r32 ⟨300⟩)) ?_
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨180⟩ = (t.warp l).r32 ⟨300⟩ at hl
    obtain ⟨hvalid, hopposite, hnext⟩ := hl
    rw [hnext,(h.eq.lane l).r32 ⟨106⟩ rfl]
  · change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      ((s.warp l).r32 ⟨106⟩ + (s.warp l).r32 ⟨180⟩) = (s.warp l).r32 ⟨106⟩ + (t.warp l).r32 ⟨300⟩
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨180⟩ = (t.warp l).r32 ⟨300⟩ at hl
    obtain ⟨hvalid, hopposite, hnext⟩ := hl
    exact ⟨hvalid,hopposite,by rw [hnext]⟩

theorem at268 (ar : Arith) (s t : State) (h : Rel 268 s t) : One ar 268 s t := by
  have ka : staged[268]? = some (add_s32 ⟨297⟩ (.reg ⟨298⟩) 8192) := rfl
  left
  refine ⟨step ar _ s,warpStep_next ka (control_plain _ _ rfl),f_drop rfl,?_⟩
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact LaneEq.set32_left (h.eq.lane l) ((s.warp l).r32 ⟨298⟩ + 8192) (d := ⟨297⟩) rfl
  · change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨298⟩ = (s.warp l).r32 ⟨106⟩ + (t.warp l).r32 ⟨300⟩ ∧
      ((s.warp l).r32 ⟨298⟩ + 8192) = (s.warp l).r32 ⟨298⟩ + 8192
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 0 ∨ (s.warp l).r32 ⟨300⟩ = 1) ∧
      (t.warp l).r32 ⟨300⟩ = (((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨298⟩ = (s.warp l).r32 ⟨106⟩ + (t.warp l).r32 ⟨300⟩ at hl
    obtain ⟨hvalid, hopposite, hread⟩ := hl
    exact ⟨hvalid,hopposite,hread,rfl⟩

end Offset
--- AGENT
