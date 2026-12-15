--- AGENT
import Agent.Moe1.Helper.Offset

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
open Instr
namespace Offset
open Parity (staged)


theorem at219 (ar : Arith) (s t : State) (h : Rel 219 s t) : One ar 219 s t := by
  have ka : staged[219]? = some (add_s32 ⟨244⟩ (.reg ⟨105⟩) 8192) := rfl
  left
  refine ⟨step ar _ s,warpStep_next ka (control_plain _ _ rfl),f_drop rfl,?_⟩
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact LaneEq.set32_left (h.eq.lane l) ((s.warp l).r32 ⟨105⟩ + 8192) (d := ⟨244⟩) rfl
  · change ((s.warp l).r32 ⟨105⟩ + 8192) = (s.warp l).r32 ⟨105⟩ + 8192
    rfl

theorem at222 (ar : Arith) (s t : State) (h : Rel 222 s t) : One ar 222 s t := by
  have ka : staged[222]? = some (mov_b32 ⟨247⟩ 1) := rfl
  have kb : moeGemm1B[f 222]? = some (mov_b32 ⟨247⟩ 0) := B_get ka rfl
  right; right
  refine ⟨⟨222+1,.running⟩,step ar (mov_b32 ⟨247⟩ 1) s,step ar (mov_b32 ⟨247⟩ 0) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 222) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact LaneEq.set32_right (LaneEq.set32_left (h.eq.lane l) (1 : BitVec 32) (d := ⟨247⟩) rfl) (0 : BitVec 32) (d := ⟨247⟩) rfl
  · change (s.warp l).r32 ⟨244⟩ = (s.warp l).r32 ⟨105⟩ + 8192 ∧
      (1 : BitVec 32) = 1 ∧
      (0 : BitVec 32) = (((1 : BitVec 32) <<< (12 : Nat)) ^^^ 4096)
    have hl := h.inv l
    change (s.warp l).r32 ⟨244⟩ = (s.warp l).r32 ⟨105⟩ + 8192 at hl
    exact ⟨hl, rfl, rfl⟩

theorem at223 (ar : Arith) (s t : State) (h : Rel 223 s t) : One ar 223 s t := by
  have ka : staged[223]? = some (mov_b32 ⟨245⟩ (.reg ⟨105⟩)) := rfl
  have kb : moeGemm1B[f 223]? = some (mov_b32 ⟨245⟩ (.reg ⟨105⟩)) := B_get ka rfl
  right; right
  refine ⟨⟨223+1,.running⟩,step ar (mov_b32 ⟨245⟩ (.reg ⟨105⟩)) s,step ar (mov_b32 ⟨245⟩ (.reg ⟨105⟩)) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 223) rfl]
  refine ⟨?_,fun l => ?_⟩
  · exact stepActive_congr ar (mov_b32 ⟨245⟩ (.reg ⟨105⟩)) (fun _ => true) s t rfl h.eq
  · change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨105⟩ = (s.warp l).r32 ⟨105⟩ + (t.warp l).r32 ⟨247⟩ ∧
      (s.warp l).r32 ⟨244⟩ = (s.warp l).r32 ⟨105⟩ + 8192
    have hl := h.inv l
    change (s.warp l).r32 ⟨244⟩ = (s.warp l).r32 ⟨105⟩ + 8192 ∧
      (s.warp l).r32 ⟨247⟩ = 1 ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) at hl
    obtain ⟨hbase, hinit, hopposite⟩ := hl
    refine ⟨Or.inr hinit,hopposite,?_,hbase⟩
    rw [hopposite,hinit,show ((1 : BitVec 32) <<< (12 : Nat)) ^^^ 4096 = 0 by decide]
    exact (BitVec.add_zero _).symm

theorem at256 (ar : Arith) (s t : State) (h : Rel 256 s t) : One ar 256 s t := by
  have ka : staged[256]? = some (setp_lt_s32 ⟨9⟩ (.reg ⟨280⟩) (.reg ⟨32⟩)) := rfl
  have kb : moeGemm1B[f 256]? = some (setp_lt_s32 ⟨9⟩ (.reg ⟨280⟩) (.reg ⟨32⟩)) := B_get ka rfl
  right; right
  refine ⟨⟨256+1,.running⟩,step ar (setp_lt_s32 ⟨9⟩ (.reg ⟨280⟩) (.reg ⟨32⟩)) s,step ar (setp_lt_s32 ⟨9⟩ (.reg ⟨280⟩) (.reg ⟨32⟩)) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 256) rfl]
  refine ⟨?_,fun l => ?_⟩
  · exact stepActive_congr ar (setp_lt_s32 ⟨9⟩ (.reg ⟨280⟩) (.reg ⟨32⟩)) (fun _ => true) s t rfl h.eq
  · change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨245⟩ = (s.warp l).r32 ⟨105⟩ + (t.warp l).r32 ⟨247⟩ ∧
      (s.warp l).r32 ⟨244⟩ = (s.warp l).r32 ⟨245⟩ + 8192
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨245⟩ = (s.warp l).r32 ⟨105⟩ + (t.warp l).r32 ⟨247⟩ ∧
      (s.warp l).r32 ⟨244⟩ = (s.warp l).r32 ⟨245⟩ + 8192 at hl
    obtain ⟨hvalid, hopposite, hread, hright⟩ := hl
    exact ⟨hvalid,hopposite,hread,hright⟩

theorem at260 (ar : Arith) (s t : State) (h : Rel 260 s t) : One ar 260 s t := by
  have ka : staged[260]? = some (add_s32 ⟨169⟩ (.reg ⟨244⟩) (.reg ⟨34⟩)) := rfl
  have kb : moeGemm1B[f 260]? = some (add_s32 ⟨169⟩ (.reg ⟨245⟩) (.reg ⟨34⟩)) := B_get ka rfl
  right; right
  refine ⟨⟨260+1,.running⟩,step ar (add_s32 ⟨169⟩ (.reg ⟨244⟩) (.reg ⟨34⟩)) s,step ar (add_s32 ⟨169⟩ (.reg ⟨245⟩) (.reg ⟨34⟩)) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 260) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact LaneEq.set32_right (LaneEq.set32_left (h.eq.lane l) ((s.warp l).r32 ⟨244⟩ + (s.warp l).r32 ⟨34⟩) (d := ⟨169⟩) rfl) ((t.warp l).r32 ⟨245⟩ + (t.warp l).r32 ⟨34⟩) (d := ⟨169⟩) rfl
  · change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨245⟩ = (s.warp l).r32 ⟨105⟩ + (t.warp l).r32 ⟨247⟩ ∧
      (s.warp l).r32 ⟨244⟩ = (s.warp l).r32 ⟨245⟩ + 8192 ∧
      ((s.warp l).r32 ⟨244⟩ + (s.warp l).r32 ⟨34⟩) = ((t.warp l).r32 ⟨245⟩ + (t.warp l).r32 ⟨34⟩) + 8192
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨245⟩ = (s.warp l).r32 ⟨105⟩ + (t.warp l).r32 ⟨247⟩ ∧
      (s.warp l).r32 ⟨244⟩ = (s.warp l).r32 ⟨245⟩ + 8192 at hl
    obtain ⟨hvalid, hopposite, hread, hright⟩ := hl
    refine ⟨hvalid,hopposite,hread,hright,?_⟩
    rw [hright,(h.eq.lane l).r32 ⟨245⟩ rfl,(h.eq.lane l).r32 ⟨34⟩ rfl,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_comm (8192 : BitVec 32)]

theorem at261 (ar : Arith) (s t : State) (h : Rel 261 s t) : One ar 261 s t := by
  have ka : staged[261]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨155⟩, ⟨156⟩, ⟨157⟩, ⟨158⟩] ⟨⟨169⟩, 0⟩) := rfl
  have kb : moeGemm1B[f 261]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨155⟩, ⟨156⟩, ⟨157⟩, ⟨158⟩] ⟨⟨169⟩, 8192⟩) := B_get ka rfl
  right; right
  refine ⟨⟨261+1,.running⟩,step ar (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨155⟩, ⟨156⟩, ⟨157⟩, ⟨158⟩] ⟨⟨169⟩, 0⟩) s,step ar (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨155⟩, ⟨156⟩, ⟨157⟩, ⟨158⟩] ⟨⟨169⟩, 8192⟩) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 261) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine matrix ar h.eq _ _ _ (fun l => ?_)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨245⟩ = (s.warp l).r32 ⟨105⟩ + (t.warp l).r32 ⟨247⟩ ∧
      (s.warp l).r32 ⟨244⟩ = (s.warp l).r32 ⟨245⟩ + 8192 ∧
      (s.warp l).r32 ⟨169⟩ = (t.warp l).r32 ⟨169⟩ + 8192 at hl
    obtain ⟨hvalid, hopposite, hread, hright, hldm⟩ := hl
    simp only [Addr.read,hldm,BitVec.add_assoc]
    rfl
  · rw [unchanged ar (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨155⟩, ⟨156⟩, ⟨157⟩, ⟨158⟩] ⟨⟨169⟩, 0⟩) rfl s l,unchanged ar (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨155⟩, ⟨156⟩, ⟨157⟩, ⟨158⟩] ⟨⟨169⟩, 8192⟩) rfl t l]
    exact h.inv l

theorem at262 (ar : Arith) (s t : State) (h : Rel 262 s t) : One ar 262 s t := by
  have ka : staged[262]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨159⟩, ⟨160⟩, ⟨161⟩, ⟨162⟩] ⟨⟨169⟩, 2048⟩) := rfl
  have kb : moeGemm1B[f 262]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨159⟩, ⟨160⟩, ⟨161⟩, ⟨162⟩] ⟨⟨169⟩, 10240⟩) := B_get ka rfl
  right; right
  refine ⟨⟨262+1,.running⟩,step ar (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨159⟩, ⟨160⟩, ⟨161⟩, ⟨162⟩] ⟨⟨169⟩, 2048⟩) s,step ar (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨159⟩, ⟨160⟩, ⟨161⟩, ⟨162⟩] ⟨⟨169⟩, 10240⟩) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 262) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine matrix ar h.eq _ _ _ (fun l => ?_)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨245⟩ = (s.warp l).r32 ⟨105⟩ + (t.warp l).r32 ⟨247⟩ ∧
      (s.warp l).r32 ⟨244⟩ = (s.warp l).r32 ⟨245⟩ + 8192 ∧
      (s.warp l).r32 ⟨169⟩ = (t.warp l).r32 ⟨169⟩ + 8192 at hl
    obtain ⟨hvalid, hopposite, hread, hright, hldm⟩ := hl
    simp only [Addr.read,hldm,BitVec.add_assoc]
    rfl
  · rw [unchanged ar (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨159⟩, ⟨160⟩, ⟨161⟩, ⟨162⟩] ⟨⟨169⟩, 2048⟩) rfl s l,unchanged ar (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨159⟩, ⟨160⟩, ⟨161⟩, ⟨162⟩] ⟨⟨169⟩, 10240⟩) rfl t l]
    exact h.inv l

theorem at271 (ar : Arith) (s t : State) (h : Rel 271 s t) : One ar 271 s t := by
  have ka : staged[271]? = some (xor_b32 ⟨247⟩ (.reg ⟨247⟩) 1) := rfl
  have kb : moeGemm1B[f 271]? = some (xor_b32 ⟨247⟩ (.reg ⟨247⟩) 4096) := B_get ka rfl
  right; right
  refine ⟨⟨271+1,.running⟩,step ar (xor_b32 ⟨247⟩ (.reg ⟨247⟩) 1) s,step ar (xor_b32 ⟨247⟩ (.reg ⟨247⟩) 4096) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 271) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact LaneEq.set32_right (LaneEq.set32_left (h.eq.lane l) ((s.warp l).r32 ⟨247⟩ ^^^ 1) (d := ⟨247⟩) rfl) ((t.warp l).r32 ⟨247⟩ ^^^ 4096) (d := ⟨247⟩) rfl
  · change (((s.warp l).r32 ⟨247⟩ ^^^ 1) = 0 ∨ ((s.warp l).r32 ⟨247⟩ ^^^ 1) = 1) ∧
      ((t.warp l).r32 ⟨247⟩ ^^^ 4096) = ((((s.warp l).r32 ⟨247⟩ ^^^ 1) <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨245⟩ = (s.warp l).r32 ⟨105⟩ + (((s.warp l).r32 ⟨247⟩ ^^^ 1) <<< (12 : Nat))
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨245⟩ = (s.warp l).r32 ⟨105⟩ + (t.warp l).r32 ⟨247⟩ ∧
      (s.warp l).r32 ⟨244⟩ = (s.warp l).r32 ⟨245⟩ + 8192 ∧
      (s.warp l).r32 ⟨169⟩ = (t.warp l).r32 ⟨169⟩ + 8192 at hl
    obtain ⟨hvalid, hopposite, hread, hright, hldm⟩ := hl
    rw [hread,hopposite]
    rcases hvalid with hz|hz <;> rw [hz] <;> exact ⟨by decide,by decide,rfl⟩

theorem at272 (ar : Arith) (s t : State) (h : Rel 272 s t) : One ar 272 s t := by
  have ka : staged[272]? = some (setp_lt_s32 ⟨12⟩ (.reg ⟨8⟩) (.reg ⟨243⟩)) := rfl
  have kb : moeGemm1B[f 272]? = some (setp_lt_s32 ⟨12⟩ (.reg ⟨8⟩) (.reg ⟨243⟩)) := B_get ka rfl
  right; right
  refine ⟨⟨272+1,.running⟩,step ar (setp_lt_s32 ⟨12⟩ (.reg ⟨8⟩) (.reg ⟨243⟩)) s,step ar (setp_lt_s32 ⟨12⟩ (.reg ⟨8⟩) (.reg ⟨243⟩)) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 272) rfl]
  refine ⟨?_,fun l => ?_⟩
  · exact stepActive_congr ar (setp_lt_s32 ⟨12⟩ (.reg ⟨8⟩) (.reg ⟨243⟩)) (fun _ => true) s t rfl h.eq
  · change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨245⟩ = (s.warp l).r32 ⟨105⟩ + ((s.warp l).r32 ⟨247⟩ <<< (12 : Nat))
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨245⟩ = (s.warp l).r32 ⟨105⟩ + ((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) at hl
    obtain ⟨hvalid, hopposite, hwrite⟩ := hl
    exact ⟨hvalid,hopposite,hwrite⟩

theorem at273 (ar : Arith) (s t : State) (h : Rel 273 s t) : One ar 273 s t := by
  have ka : staged[273]? = some (shl_b32 ⟨171⟩ (.reg ⟨247⟩) 12) := rfl
  left
  refine ⟨step ar _ s,warpStep_next ka (control_plain _ _ rfl),f_drop rfl,?_⟩
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact LaneEq.set32_left (h.eq.lane l) ((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) (d := ⟨171⟩) rfl
  · change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      ((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨245⟩ = (s.warp l).r32 ⟨105⟩ + ((s.warp l).r32 ⟨247⟩ <<< (12 : Nat))
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨245⟩ = (s.warp l).r32 ⟨105⟩ + ((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) at hl
    obtain ⟨hvalid, hopposite, hwrite⟩ := hl
    exact ⟨hvalid,hopposite,rfl,hwrite⟩

theorem at274 (ar : Arith) (s t : State) (h : Rel 274 s t) : One ar 274 s t := by
  have ka : staged[274]? = some (add_s32 ⟨172⟩ (.reg ⟨105⟩) (.reg ⟨171⟩)) := rfl
  left
  refine ⟨step ar _ s,warpStep_next ka (control_plain _ _ rfl),f_drop rfl,?_⟩
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact LaneEq.set32_left (h.eq.lane l) ((s.warp l).r32 ⟨105⟩ + (s.warp l).r32 ⟨171⟩) (d := ⟨172⟩) rfl
  · change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) ∧
      ((s.warp l).r32 ⟨105⟩ + (s.warp l).r32 ⟨171⟩) = (s.warp l).r32 ⟨245⟩
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨245⟩ = (s.warp l).r32 ⟨105⟩ + ((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) at hl
    obtain ⟨hvalid, hopposite, hoffset, hwrite⟩ := hl
    exact ⟨hvalid,hopposite,hoffset,by rw [hoffset,hwrite]⟩

theorem at276 (ar : Arith) (s t : State) (h : Rel 276 s t) : One ar 276 s t := by
  have ka : staged[276]? = some (add_s32 ⟨144⟩ (.reg ⟨172⟩) (.reg ⟨10⟩)) := rfl
  have kb : moeGemm1B[f 276]? = some (add_s32 ⟨144⟩ (.reg ⟨245⟩) (.reg ⟨10⟩)) := B_get ka rfl
  right; right
  refine ⟨⟨276+1,.running⟩,step ar (add_s32 ⟨144⟩ (.reg ⟨172⟩) (.reg ⟨10⟩)) s,step ar (add_s32 ⟨144⟩ (.reg ⟨245⟩) (.reg ⟨10⟩)) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 276) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    refine LaneEq.set32 (h.eq.lane l) (d := ⟨144⟩) (va := ((s.warp l).r32 ⟨172⟩ + (s.warp l).r32 ⟨10⟩)) (vb := ((t.warp l).r32 ⟨245⟩ + (t.warp l).r32 ⟨10⟩)) ?_
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨245⟩ at hl
    obtain ⟨hvalid, hopposite, hoffset, hreuse⟩ := hl
    rw [hreuse,(h.eq.lane l).r32 ⟨245⟩ rfl,(h.eq.lane l).r32 ⟨10⟩ rfl]
  · change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨172⟩ = (s.warp l).r32 ⟨245⟩ at hl
    obtain ⟨hvalid, hopposite, hoffset, hreuse⟩ := hl
    exact ⟨hvalid,hopposite,hoffset⟩

theorem at277 (ar : Arith) (s t : State) (h : Rel 277 s t) : One ar 277 s t := by
  have ka : staged[277]? = some (selp_b32 ⟨173⟩ 16 0 ⟨12⟩) := rfl
  have kb : moeGemm1B[f 277]? = some (and_pred ⟨13⟩ ⟨9⟩ ⟨12⟩) := B_get ka rfl
  right; right
  refine ⟨⟨277+1,.running⟩,step ar (selp_b32 ⟨173⟩ 16 0 ⟨12⟩) s,step ar (and_pred ⟨13⟩ ⟨9⟩ ⟨12⟩) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 277) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact rightP (LaneEq.set32_left (h.eq.lane l) (if (s.warp l).pred ⟨12⟩ then (16 : BitVec 32) else 0) (d := ⟨173⟩) rfl) ((t.warp l).pred ⟨9⟩ && (t.warp l).pred ⟨12⟩) (p := ⟨13⟩) rfl
  · change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) ∧
      (if (s.warp l).pred ⟨12⟩ then (16 : BitVec 32) else 0) = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      ((t.warp l).pred ⟨9⟩ && (t.warp l).pred ⟨12⟩) = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) at hl
    obtain ⟨hvalid, hopposite, hoffset⟩ := hl
    exact ⟨hvalid,hopposite,hoffset,rfl,by rw [(h.eq.lane l).pred ⟨9⟩ rfl,(h.eq.lane l).pred ⟨12⟩ rfl]⟩

theorem at278 (ar : Arith) (s t : State) (h : Rel 278 s t) : One ar 278 s t := by
  have ka : staged[278]? = some (selp_b32 ⟨174⟩ (.reg ⟨173⟩) 0 ⟨2⟩) := rfl
  have kb : moeGemm1B[f 278]? = some (and_pred ⟨10⟩ ⟨13⟩ ⟨2⟩) := B_get ka rfl
  right; right
  refine ⟨⟨278+1,.running⟩,step ar (selp_b32 ⟨174⟩ (.reg ⟨173⟩) 0 ⟨2⟩) s,step ar (and_pred ⟨10⟩ ⟨13⟩ ⟨2⟩) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 278) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact rightP (LaneEq.set32_left (h.eq.lane l) (if (s.warp l).pred ⟨2⟩ then (s.warp l).r32 ⟨173⟩ else 0) (d := ⟨174⟩) rfl) ((t.warp l).pred ⟨13⟩ && (t.warp l).pred ⟨2⟩) (p := ⟨10⟩) rfl
  · change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨173⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩) ∧
      (if (s.warp l).pred ⟨2⟩ then (s.warp l).r32 ⟨173⟩ else 0) = (if (s.warp l).pred ⟨2⟩ then (s.warp l).r32 ⟨173⟩ else 0) ∧
      ((t.warp l).pred ⟨13⟩ && (t.warp l).pred ⟨2⟩) = ((t.warp l).pred ⟨13⟩ && (s.warp l).pred ⟨2⟩)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨173⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩) at hl
    obtain ⟨hvalid, hopposite, hoffset, hmask, hpred⟩ := hl
    exact ⟨hvalid,hopposite,hoffset,hmask,hpred,rfl,by rw [(h.eq.lane l).pred ⟨2⟩ rfl]⟩

theorem at279 (ar : Arith) (s t : State) (h : Rel 279 s t) : One ar 279 s t := by
  have ka : staged[279]? = some (selp_b32 ⟨145⟩ (.reg ⟨174⟩) 0 ⟨9⟩) := rfl
  have kb : moeGemm1B[f 279]? = some (selp_b32 ⟨145⟩ 16 0 ⟨10⟩) := B_get ka rfl
  right; right
  refine ⟨⟨279+1,.running⟩,step ar (selp_b32 ⟨145⟩ (.reg ⟨174⟩) 0 ⟨9⟩) s,step ar (selp_b32 ⟨145⟩ 16 0 ⟨10⟩) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 279) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    refine LaneEq.set32 (h.eq.lane l) (d := ⟨145⟩) (va := (if (s.warp l).pred ⟨9⟩ then (s.warp l).r32 ⟨174⟩ else 0)) (vb := (if (t.warp l).pred ⟨10⟩ then (16 : BitVec 32) else 0)) ?_
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨173⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩) ∧
      (s.warp l).r32 ⟨174⟩ = (if (s.warp l).pred ⟨2⟩ then (s.warp l).r32 ⟨173⟩ else 0) ∧
      (t.warp l).pred ⟨10⟩ = ((t.warp l).pred ⟨13⟩ && (s.warp l).pred ⟨2⟩) at hl
    obtain ⟨hvalid, hopposite, hoffset, hmask, hpred, hone, hrow1⟩ := hl
    rw [hone,hrow1,hpred,hmask]
    cases (s.warp l).pred ⟨9⟩ <;> cases (s.warp l).pred ⟨12⟩ <;> simp
  · change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨173⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨173⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩) ∧
      (s.warp l).r32 ⟨174⟩ = (if (s.warp l).pred ⟨2⟩ then (s.warp l).r32 ⟨173⟩ else 0) ∧
      (t.warp l).pred ⟨10⟩ = ((t.warp l).pred ⟨13⟩ && (s.warp l).pred ⟨2⟩) at hl
    obtain ⟨hvalid, hopposite, hoffset, hmask, hpred, hone, hrow1⟩ := hl
    exact ⟨hvalid,hopposite,hoffset,hmask,hpred⟩

theorem at282 (ar : Arith) (s t : State) (h : Rel 282 s t) : One ar 282 s t := by
  have ka : staged[282]? = some (selp_b32 ⟨175⟩ (.reg ⟨173⟩) 0 ⟨3⟩) := rfl
  have kb : moeGemm1B[f 282]? = some (and_pred ⟨11⟩ ⟨13⟩ ⟨3⟩) := B_get ka rfl
  right; right
  refine ⟨⟨282+1,.running⟩,step ar (selp_b32 ⟨175⟩ (.reg ⟨173⟩) 0 ⟨3⟩) s,step ar (and_pred ⟨11⟩ ⟨13⟩ ⟨3⟩) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 282) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact rightP (LaneEq.set32_left (h.eq.lane l) (if (s.warp l).pred ⟨3⟩ then (s.warp l).r32 ⟨173⟩ else 0) (d := ⟨175⟩) rfl) ((t.warp l).pred ⟨13⟩ && (t.warp l).pred ⟨3⟩) (p := ⟨11⟩) rfl
  · change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨173⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩) ∧
      (if (s.warp l).pred ⟨3⟩ then (s.warp l).r32 ⟨173⟩ else 0) = (if (s.warp l).pred ⟨3⟩ then (s.warp l).r32 ⟨173⟩ else 0) ∧
      ((t.warp l).pred ⟨13⟩ && (t.warp l).pred ⟨3⟩) = ((t.warp l).pred ⟨13⟩ && (s.warp l).pred ⟨3⟩)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨173⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩) at hl
    obtain ⟨hvalid, hopposite, hoffset, hmask, hpred⟩ := hl
    exact ⟨hvalid,hopposite,hoffset,hmask,hpred,rfl,by rw [(h.eq.lane l).pred ⟨3⟩ rfl]⟩

theorem at283 (ar : Arith) (s t : State) (h : Rel 283 s t) : One ar 283 s t := by
  have ka : staged[283]? = some (selp_b32 ⟨147⟩ (.reg ⟨175⟩) 0 ⟨9⟩) := rfl
  have kb : moeGemm1B[f 283]? = some (selp_b32 ⟨147⟩ 16 0 ⟨11⟩) := B_get ka rfl
  right; right
  refine ⟨⟨283+1,.running⟩,step ar (selp_b32 ⟨147⟩ (.reg ⟨175⟩) 0 ⟨9⟩) s,step ar (selp_b32 ⟨147⟩ 16 0 ⟨11⟩) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 283) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    refine LaneEq.set32 (h.eq.lane l) (d := ⟨147⟩) (va := (if (s.warp l).pred ⟨9⟩ then (s.warp l).r32 ⟨175⟩ else 0)) (vb := (if (t.warp l).pred ⟨11⟩ then (16 : BitVec 32) else 0)) ?_
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨173⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩) ∧
      (s.warp l).r32 ⟨175⟩ = (if (s.warp l).pred ⟨3⟩ then (s.warp l).r32 ⟨173⟩ else 0) ∧
      (t.warp l).pred ⟨11⟩ = ((t.warp l).pred ⟨13⟩ && (s.warp l).pred ⟨3⟩) at hl
    obtain ⟨hvalid, hopposite, hoffset, hmask, hpred, htwo, hrow2⟩ := hl
    rw [htwo,hrow2,hpred,hmask]
    cases (s.warp l).pred ⟨9⟩ <;> cases (s.warp l).pred ⟨12⟩ <;> simp
  · change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨173⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨173⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩) ∧
      (s.warp l).r32 ⟨175⟩ = (if (s.warp l).pred ⟨3⟩ then (s.warp l).r32 ⟨173⟩ else 0) ∧
      (t.warp l).pred ⟨11⟩ = ((t.warp l).pred ⟨13⟩ && (s.warp l).pred ⟨3⟩) at hl
    obtain ⟨hvalid, hopposite, hoffset, hmask, hpred, htwo, hrow2⟩ := hl
    exact ⟨hvalid,hopposite,hoffset,hmask,hpred⟩

theorem at287 (ar : Arith) (s t : State) (h : Rel 287 s t) : One ar 287 s t := by
  have ka : staged[287]? = some (selp_b32 ⟨150⟩ (.reg ⟨173⟩) 0 ⟨9⟩) := rfl
  have kb : moeGemm1B[f 287]? = some (selp_b32 ⟨150⟩ 16 0 ⟨13⟩) := B_get ka rfl
  right; right
  refine ⟨⟨287+1,.running⟩,step ar (selp_b32 ⟨150⟩ (.reg ⟨173⟩) 0 ⟨9⟩) s,step ar (selp_b32 ⟨150⟩ 16 0 ⟨13⟩) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 287) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact LaneEq.set32_right (LaneEq.set32_left (h.eq.lane l) (if (s.warp l).pred ⟨9⟩ then (s.warp l).r32 ⟨173⟩ else 0) (d := ⟨150⟩) rfl) (if (t.warp l).pred ⟨13⟩ then (16 : BitVec 32) else 0) (d := ⟨150⟩) rfl
  · change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) ∧
      (if (s.warp l).pred ⟨9⟩ then (s.warp l).r32 ⟨173⟩ else 0) = (if (t.warp l).pred ⟨13⟩ then (16 : BitVec 32) else 0)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨173⟩ = (if (s.warp l).pred ⟨12⟩ then 16 else 0) ∧
      (t.warp l).pred ⟨13⟩ = ((s.warp l).pred ⟨9⟩ && (s.warp l).pred ⟨12⟩) at hl
    obtain ⟨hvalid, hopposite, hoffset, hmask, hpred⟩ := hl
    refine ⟨hvalid,hopposite,hoffset,?_⟩
    rw [hpred,hmask]
    cases (s.warp l).pred ⟨9⟩ <;> simp

theorem at288 (ar : Arith) (s t : State) (h : Rel 288 s t) : One ar 288 s t := by
  have ka : staged[288]? = some (cp_async_cg_shared_global ⟨⟨148⟩, 0⟩ ⟨⟨55⟩, 0⟩ (.reg ⟨150⟩)) := rfl
  have kb : moeGemm1B[f 288]? = some (cp_async_cg_shared_global ⟨⟨148⟩, 0⟩ ⟨⟨55⟩, 0⟩ (.reg ⟨150⟩)) := B_get ka rfl
  right; right
  refine ⟨⟨288+1,.running⟩,step ar (cp_async_cg_shared_global ⟨⟨148⟩, 0⟩ ⟨⟨55⟩, 0⟩ (.reg ⟨150⟩)) s,step ar (cp_async_cg_shared_global ⟨⟨148⟩, 0⟩ ⟨⟨55⟩, 0⟩ (.reg ⟨150⟩)) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 288) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine copy ar h.eq _ _ rfl (fun l => ?_)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨150⟩ = (t.warp l).r32 ⟨150⟩ at hl
    obtain ⟨hvalid, hopposite, hoffset, hcopy⟩ := hl
    exact hcopy
  · rw [unchanged ar (cp_async_cg_shared_global ⟨⟨148⟩, 0⟩ ⟨⟨55⟩, 0⟩ (.reg ⟨150⟩)) rfl s l,unchanged ar (cp_async_cg_shared_global ⟨⟨148⟩, 0⟩ ⟨⟨55⟩, 0⟩ (.reg ⟨150⟩)) rfl t l]
    exact h.inv l

theorem at290 (ar : Arith) (s t : State) (h : Rel 290 s t) : One ar 290 s t := by
  have ka : staged[290]? = some (cp_async_cg_shared_global ⟨⟨149⟩, 0⟩ ⟨⟨56⟩, 0⟩ (.reg ⟨150⟩)) := rfl
  have kb : moeGemm1B[f 290]? = some (cp_async_cg_shared_global ⟨⟨149⟩, 0⟩ ⟨⟨56⟩, 0⟩ (.reg ⟨150⟩)) := B_get ka rfl
  right; right
  refine ⟨⟨290+1,.running⟩,step ar (cp_async_cg_shared_global ⟨⟨149⟩, 0⟩ ⟨⟨56⟩, 0⟩ (.reg ⟨150⟩)) s,step ar (cp_async_cg_shared_global ⟨⟨149⟩, 0⟩ ⟨⟨56⟩, 0⟩ (.reg ⟨150⟩)) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 290) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine copy ar h.eq _ _ rfl (fun l => ?_)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨150⟩ = (t.warp l).r32 ⟨150⟩ at hl
    obtain ⟨hvalid, hopposite, hoffset, hcopy⟩ := hl
    exact hcopy
  · rw [unchanged ar (cp_async_cg_shared_global ⟨⟨149⟩, 0⟩ ⟨⟨56⟩, 0⟩ (.reg ⟨150⟩)) rfl s l,unchanged ar (cp_async_cg_shared_global ⟨⟨149⟩, 0⟩ ⟨⟨56⟩, 0⟩ (.reg ⟨150⟩)) rfl t l]
    exact h.inv l

theorem at292 (ar : Arith) (s t : State) (h : Rel 292 s t) : One ar 292 s t := by
  have ka : staged[292]? = some (xor_b32 ⟨179⟩ (.reg ⟨171⟩) 4096) := rfl
  left
  refine ⟨step ar _ s,warpStep_next ka (control_plain _ _ rfl),f_drop rfl,?_⟩
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact LaneEq.set32_left (h.eq.lane l) ((s.warp l).r32 ⟨171⟩ ^^^ 4096) (d := ⟨179⟩) rfl
  · change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      ((s.warp l).r32 ⟨171⟩ ^^^ 4096) = (t.warp l).r32 ⟨247⟩
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨171⟩ = (s.warp l).r32 ⟨247⟩ <<< (12 : Nat) ∧
      (s.warp l).r32 ⟨150⟩ = (t.warp l).r32 ⟨150⟩ at hl
    obtain ⟨hvalid, hopposite, hoffset, hcopy⟩ := hl
    exact ⟨hvalid,hopposite,by rw [hoffset,hopposite]⟩

theorem at293 (ar : Arith) (s t : State) (h : Rel 293 s t) : One ar 293 s t := by
  have ka : staged[293]? = some (add_s32 ⟨245⟩ (.reg ⟨105⟩) (.reg ⟨179⟩)) := rfl
  have kb : moeGemm1B[f 293]? = some (add_s32 ⟨245⟩ (.reg ⟨105⟩) (.reg ⟨247⟩)) := B_get ka rfl
  right; right
  refine ⟨⟨293+1,.running⟩,step ar (add_s32 ⟨245⟩ (.reg ⟨105⟩) (.reg ⟨179⟩)) s,step ar (add_s32 ⟨245⟩ (.reg ⟨105⟩) (.reg ⟨247⟩)) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl),f_keep (a := 293) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    refine LaneEq.set32 (h.eq.lane l) (d := ⟨245⟩) (va := ((s.warp l).r32 ⟨105⟩ + (s.warp l).r32 ⟨179⟩)) (vb := ((t.warp l).r32 ⟨105⟩ + (t.warp l).r32 ⟨247⟩)) ?_
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨179⟩ = (t.warp l).r32 ⟨247⟩ at hl
    obtain ⟨hvalid, hopposite, hnext⟩ := hl
    rw [hnext,(h.eq.lane l).r32 ⟨105⟩ rfl]
  · change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      ((s.warp l).r32 ⟨105⟩ + (s.warp l).r32 ⟨179⟩) = (s.warp l).r32 ⟨105⟩ + (t.warp l).r32 ⟨247⟩
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨179⟩ = (t.warp l).r32 ⟨247⟩ at hl
    obtain ⟨hvalid, hopposite, hnext⟩ := hl
    exact ⟨hvalid,hopposite,by rw [hnext]⟩

theorem at294 (ar : Arith) (s t : State) (h : Rel 294 s t) : One ar 294 s t := by
  have ka : staged[294]? = some (add_s32 ⟨244⟩ (.reg ⟨245⟩) 8192) := rfl
  left
  refine ⟨step ar _ s,warpStep_next ka (control_plain _ _ rfl),f_drop rfl,?_⟩
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    exact LaneEq.set32_left (h.eq.lane l) ((s.warp l).r32 ⟨245⟩ + 8192) (d := ⟨244⟩) rfl
  · change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨245⟩ = (s.warp l).r32 ⟨105⟩ + (t.warp l).r32 ⟨247⟩ ∧
      ((s.warp l).r32 ⟨245⟩ + 8192) = (s.warp l).r32 ⟨245⟩ + 8192
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 0 ∨ (s.warp l).r32 ⟨247⟩ = 1) ∧
      (t.warp l).r32 ⟨247⟩ = (((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) ^^^ 4096) ∧
      (s.warp l).r32 ⟨245⟩ = (s.warp l).r32 ⟨105⟩ + (t.warp l).r32 ⟨247⟩ at hl
    obtain ⟨hvalid, hopposite, hread⟩ := hl
    exact ⟨hvalid,hopposite,hread,rfl⟩

end Offset
--- AGENT
