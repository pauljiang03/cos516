--- AGENT
import Agent.Moe1.Helper.Parity

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
open Instr
namespace Parity
open OPT (packed)

def One (ar : Arith) (a : Nat) (sA sB : State) : Prop :=
    (∃ sA', warpStep ar packed a sA = some (⟨a + 1, Status.running⟩, sA') ∧ f (a + 1) = f a ∧
       Rel (a + 1) sA' sB) ∨
    (warpStep ar packed a sA = none ∧ warpStep ar staged (f a) sB = none) ∨
    (∃ pA sA' sB', warpStep ar packed a sA = some (pA, sA') ∧
       warpStep ar staged (f a) sB = some (⟨f pA.pc, pA.status⟩, sB') ∧
       sA'.shared = sB'.shared ∧ sA'.global = sB'.global ∧
       match pA.status with
       | Status.running => Rel pA.pc sA' sB'
       | Status.waiting => f (a + 1) = f a + 1 ∧ Rel (a + 1) sA' sB'
       | Status.done => True)

theorem at222 (ar : Arith) (s t : State) (h : Rel 222 s t) : One ar 222 s t := by
  have ka : packed[222]? = some (mov_b32 ⟨247⟩ 1) := rfl
  have kb : staged[f 222]? = some (mov_b32 ⟨247⟩ 1) := B_get ka rfl
  right; right
  refine ⟨⟨222+1,.running⟩,step ar (mov_b32 ⟨247⟩ 1) s,step ar (mov_b32 ⟨247⟩ 1) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl), f_keep (a := 222) rfl]
  refine ⟨?_,fun l => ?_⟩
  · exact stepActive_congr ar (mov_b32 ⟨247⟩ 1) (fun _ => true) s t rfl h.eq
  · change ((1 : BitVec 32) = 1)
    decide

theorem at223 (ar : Arith) (s t : State) (h : Rel 223 s t) : One ar 223 s t := by
  have ka : packed[223]? = some (mov_b32 ⟨246⟩ 4294967295) := rfl
  left
  refine ⟨step ar _ s, warpStep_next ka (control_plain _ _ rfl), f_drop rfl, ?_⟩
  refine ⟨⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩,fun l => ?_⟩
  · exact LaneEq.set32_left (h.eq.lane l) (((4294967295 : BitVec 32))) (d := ⟨246⟩) rfl
  · change ((4294967295 : BitVec 32) = 4294967295 ∧ (s.warp l).r32 ⟨247⟩ = 1) ∨
      ((4294967295 : BitVec 32) = 0 ∧ (s.warp l).r32 ⟨247⟩ = 0) ∨
      ((4294967295 : BitVec 32) = 1 ∧ (s.warp l).r32 ⟨247⟩ = 1)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨247⟩ = 1) at hl
    have z247 := hl
    all_goals simp only [z247] <;> decide

theorem at258 (ar : Arith) (s t : State) (h : Rel 258 s t) : One ar 258 s t := by
  have ka : packed[258]? = some (add_s32 ⟨167⟩ (.reg ⟨246⟩) 1) := rfl
  left
  refine ⟨step ar _ s, warpStep_next ka (control_plain _ _ rfl), f_drop rfl, ?_⟩
  refine ⟨⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩,fun l => ?_⟩
  · exact LaneEq.set32_left (h.eq.lane l) ((((s.warp l).r32 ⟨246⟩ + 1))) (d := ⟨167⟩) rfl
  · change ((s.warp l).r32 ⟨246⟩ = 4294967295 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ ((s.warp l).r32 ⟨246⟩ + 1) = 0) ∨
      ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 0 ∧ ((s.warp l).r32 ⟨246⟩ + 1) = 1) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ ((s.warp l).r32 ⟨246⟩ + 1) = 2)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨246⟩ = 4294967295 ∧ (s.warp l).r32 ⟨247⟩ = 1) ∨
      ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 0) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 1) at hl
    rcases hl with ⟨z246, z247⟩ | ⟨z246, z247⟩ | ⟨z246, z247⟩
    all_goals simp only [z246, z247] <;> decide

theorem at259 (ar : Arith) (s t : State) (h : Rel 259 s t) : One ar 259 s t := by
  have ka : packed[259]? = some (setp_gt_s32 ⟨10⟩ (.reg ⟨167⟩) 1) := rfl
  left
  refine ⟨step ar _ s, warpStep_next ka (control_plain _ _ rfl), f_drop rfl, ?_⟩
  refine ⟨⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩,fun l => ?_⟩
  · exact skipPred (h.eq.lane l) (((BitVec.slt 1 ((s.warp l).r32 ⟨167⟩)))) (p := ⟨10⟩) rfl
  · change ((s.warp l).r32 ⟨246⟩ = 4294967295 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ (s.warp l).r32 ⟨167⟩ = 0 ∧ (BitVec.slt 1 ((s.warp l).r32 ⟨167⟩)) = false) ∨
      ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 0 ∧ (s.warp l).r32 ⟨167⟩ = 1 ∧ (BitVec.slt 1 ((s.warp l).r32 ⟨167⟩)) = false) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ (s.warp l).r32 ⟨167⟩ = 2 ∧ (BitVec.slt 1 ((s.warp l).r32 ⟨167⟩)) = true)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨246⟩ = 4294967295 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ (s.warp l).r32 ⟨167⟩ = 0) ∨
      ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 0 ∧ (s.warp l).r32 ⟨167⟩ = 1) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ (s.warp l).r32 ⟨167⟩ = 2) at hl
    rcases hl with ⟨z246, z247, z167⟩ | ⟨z246, z247, z167⟩ | ⟨z246, z247, z167⟩
    all_goals simp only [z246, z247, z167] <;> decide

theorem at260 (ar : Arith) (s t : State) (h : Rel 260 s t) : One ar 260 s t := by
  have ka : packed[260]? = some (selp_b32 ⟨246⟩ 0 (.reg ⟨167⟩) ⟨10⟩) := rfl
  left
  refine ⟨step ar _ s, warpStep_next ka (control_plain _ _ rfl), f_drop rfl, ?_⟩
  refine ⟨⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩,fun l => ?_⟩
  · exact LaneEq.set32_left (h.eq.lane l) (((if (s.warp l).pred ⟨10⟩ then 0 else (s.warp l).r32 ⟨167⟩))) (d := ⟨246⟩) rfl
  · change ((if (s.warp l).pred ⟨10⟩ then 0 else (s.warp l).r32 ⟨167⟩) = 0 ∧ (s.warp l).r32 ⟨247⟩ = 1) ∨
      ((if (s.warp l).pred ⟨10⟩ then 0 else (s.warp l).r32 ⟨167⟩) = 1 ∧ (s.warp l).r32 ⟨247⟩ = 0)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨246⟩ = 4294967295 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ (s.warp l).r32 ⟨167⟩ = 0 ∧ (s.warp l).pred ⟨10⟩ = false) ∨
      ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 0 ∧ (s.warp l).r32 ⟨167⟩ = 1 ∧ (s.warp l).pred ⟨10⟩ = false) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ (s.warp l).r32 ⟨167⟩ = 2 ∧ (s.warp l).pred ⟨10⟩ = true) at hl
    rcases hl with ⟨z246, z247, z167, z10⟩ | ⟨z246, z247, z167, z10⟩ | ⟨z246, z247, z167, z10⟩
    all_goals simp only [z247, z167, z10] <;> decide

theorem at275 (ar : Arith) (s t : State) (h : Rel 275 s t) : One ar 275 s t := by
  have ka : packed[275]? = some (add_s32 ⟨170⟩ (.reg ⟨247⟩) 1) := rfl
  left
  refine ⟨step ar _ s, warpStep_next ka (control_plain _ _ rfl), f_drop rfl, ?_⟩
  refine ⟨⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩,fun l => ?_⟩
  · exact LaneEq.set32_left (h.eq.lane l) ((((s.warp l).r32 ⟨247⟩ + 1))) (d := ⟨170⟩) rfl
  · change ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ ((s.warp l).r32 ⟨247⟩ + 1) = 2) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 0 ∧ ((s.warp l).r32 ⟨247⟩ + 1) = 1)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 1) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 0) at hl
    rcases hl with ⟨z246, z247⟩ | ⟨z246, z247⟩
    all_goals simp only [z246, z247] <;> decide

theorem at276 (ar : Arith) (s t : State) (h : Rel 276 s t) : One ar 276 s t := by
  have ka : packed[276]? = some (setp_gt_s32 ⟨11⟩ (.reg ⟨170⟩) 1) := rfl
  left
  refine ⟨step ar _ s, warpStep_next ka (control_plain _ _ rfl), f_drop rfl, ?_⟩
  refine ⟨⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩,fun l => ?_⟩
  · exact skipPred (h.eq.lane l) (((BitVec.slt 1 ((s.warp l).r32 ⟨170⟩)))) (p := ⟨11⟩) rfl
  · change ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ (s.warp l).r32 ⟨170⟩ = 2 ∧ (BitVec.slt 1 ((s.warp l).r32 ⟨170⟩)) = true) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 0 ∧ (s.warp l).r32 ⟨170⟩ = 1 ∧ (BitVec.slt 1 ((s.warp l).r32 ⟨170⟩)) = false)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ (s.warp l).r32 ⟨170⟩ = 2) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 0 ∧ (s.warp l).r32 ⟨170⟩ = 1) at hl
    rcases hl with ⟨z246, z247, z170⟩ | ⟨z246, z247, z170⟩
    all_goals simp only [z246, z247, z170] <;> decide

theorem at277 (ar : Arith) (s t : State) (h : Rel 277 s t) : One ar 277 s t := by
  have ka : packed[277]? = some (selp_b32 ⟨247⟩ 0 (.reg ⟨170⟩) ⟨11⟩) := rfl
  have kb : staged[f 277]? = some (xor_b32 ⟨247⟩ (.reg ⟨247⟩) 1) := B_get ka rfl
  right; right
  refine ⟨⟨277+1,.running⟩,step ar (selp_b32 ⟨247⟩ 0 (.reg ⟨170⟩) ⟨11⟩) s,step ar (xor_b32 ⟨247⟩ (.reg ⟨247⟩) 1) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl), f_keep (a := 277) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    refine LaneEq.set32 (h.eq.lane l) (d := ⟨247⟩) (va := (if (s.warp l).pred ⟨11⟩ then 0 else (s.warp l).r32 ⟨170⟩)) (vb := (t.warp l).r32 ⟨247⟩ ^^^ 1) ?_
    rw [← (h.eq.lane l).r32 ⟨247⟩ rfl]
    have hl := h.inv l
    change ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ (s.warp l).r32 ⟨170⟩ = 2 ∧ (s.warp l).pred ⟨11⟩ = true) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 0 ∧ (s.warp l).r32 ⟨170⟩ = 1 ∧ (s.warp l).pred ⟨11⟩ = false) at hl
    rcases hl with ⟨z246, z247, z170, z11⟩ | ⟨z246, z247, z170, z11⟩
    all_goals simp only [z247, z170, z11] <;> decide
  · change ((s.warp l).r32 ⟨246⟩ = 0 ∧ (if (s.warp l).pred ⟨11⟩ then 0 else (s.warp l).r32 ⟨170⟩) = 0) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (if (s.warp l).pred ⟨11⟩ then 0 else (s.warp l).r32 ⟨170⟩) = 1)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ (s.warp l).r32 ⟨170⟩ = 2 ∧ (s.warp l).pred ⟨11⟩ = true) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 0 ∧ (s.warp l).r32 ⟨170⟩ = 1 ∧ (s.warp l).pred ⟨11⟩ = false) at hl
    rcases hl with ⟨z246, z247, z170, z11⟩ | ⟨z246, z247, z170, z11⟩
    all_goals simp only [z246, z170, z11] <;> decide

theorem at279 (ar : Arith) (s t : State) (h : Rel 279 s t) : One ar 279 s t := by
  have ka : packed[279]? = some (shl_b32 ⟨171⟩ (.reg ⟨247⟩) 12) := rfl
  have kb : staged[f 279]? = some (shl_b32 ⟨171⟩ (.reg ⟨247⟩) 12) := B_get ka rfl
  right; right
  refine ⟨⟨279+1,.running⟩,step ar (shl_b32 ⟨171⟩ (.reg ⟨247⟩) 12) s,step ar (shl_b32 ⟨171⟩ (.reg ⟨247⟩) 12) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl), f_keep (a := 279) rfl]
  refine ⟨?_,fun l => ?_⟩
  · exact stepActive_congr ar (shl_b32 ⟨171⟩ (.reg ⟨247⟩) 12) (fun _ => true) s t rfl h.eq
  · change ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 0 ∧ ((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) = 0) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ ((s.warp l).r32 ⟨247⟩ <<< (12 : Nat)) = 4096)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 0) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 1) at hl
    rcases hl with ⟨z246, z247⟩ | ⟨z246, z247⟩
    all_goals simp only [z246, z247] <;> decide

theorem at298 (ar : Arith) (s t : State) (h : Rel 298 s t) : One ar 298 s t := by
  have ka : packed[298]? = some (add_s32 ⟨176⟩ (.reg ⟨246⟩) 1) := rfl
  left
  refine ⟨step ar _ s, warpStep_next ka (control_plain _ _ rfl), f_drop rfl, ?_⟩
  refine ⟨⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩,fun l => ?_⟩
  · exact LaneEq.set32_left (h.eq.lane l) ((((s.warp l).r32 ⟨246⟩ + 1))) (d := ⟨176⟩) rfl
  · change ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 0 ∧ (s.warp l).r32 ⟨171⟩ = 0 ∧ ((s.warp l).r32 ⟨246⟩ + 1) = 1) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ (s.warp l).r32 ⟨171⟩ = 4096 ∧ ((s.warp l).r32 ⟨246⟩ + 1) = 2)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 0 ∧ (s.warp l).r32 ⟨171⟩ = 0) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ (s.warp l).r32 ⟨171⟩ = 4096) at hl
    rcases hl with ⟨z246, z247, z171⟩ | ⟨z246, z247, z171⟩
    all_goals simp only [z246, z247, z171] <;> decide

theorem at299 (ar : Arith) (s t : State) (h : Rel 299 s t) : One ar 299 s t := by
  have ka : packed[299]? = some (setp_gt_s32 ⟨13⟩ (.reg ⟨176⟩) 1) := rfl
  left
  refine ⟨step ar _ s, warpStep_next ka (control_plain _ _ rfl), f_drop rfl, ?_⟩
  refine ⟨⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩,fun l => ?_⟩
  · exact skipPred (h.eq.lane l) (((BitVec.slt 1 ((s.warp l).r32 ⟨176⟩)))) (p := ⟨13⟩) rfl
  · change ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 0 ∧ (s.warp l).r32 ⟨171⟩ = 0 ∧ (s.warp l).r32 ⟨176⟩ = 1 ∧ (BitVec.slt 1 ((s.warp l).r32 ⟨176⟩)) = false) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ (s.warp l).r32 ⟨171⟩ = 4096 ∧ (s.warp l).r32 ⟨176⟩ = 2 ∧ (BitVec.slt 1 ((s.warp l).r32 ⟨176⟩)) = true)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 0 ∧ (s.warp l).r32 ⟨171⟩ = 0 ∧ (s.warp l).r32 ⟨176⟩ = 1) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ (s.warp l).r32 ⟨171⟩ = 4096 ∧ (s.warp l).r32 ⟨176⟩ = 2) at hl
    rcases hl with ⟨z246, z247, z171, z176⟩ | ⟨z246, z247, z171, z176⟩
    all_goals simp only [z246, z247, z171, z176] <;> decide

theorem at300 (ar : Arith) (s t : State) (h : Rel 300 s t) : One ar 300 s t := by
  have ka : packed[300]? = some (shl_b32 ⟨177⟩ (.reg ⟨176⟩) 11) := rfl
  left
  refine ⟨step ar _ s, warpStep_next ka (control_plain _ _ rfl), f_drop rfl, ?_⟩
  refine ⟨⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩,fun l => ?_⟩
  · exact LaneEq.set32_left (h.eq.lane l) ((((s.warp l).r32 ⟨176⟩ <<< (11 : Nat)))) (d := ⟨177⟩) rfl
  · change ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 0 ∧ (s.warp l).r32 ⟨171⟩ = 0 ∧ (s.warp l).pred ⟨13⟩ = false ∧ ((s.warp l).r32 ⟨176⟩ <<< (11 : Nat)) = 2048) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ (s.warp l).r32 ⟨171⟩ = 4096 ∧ (s.warp l).pred ⟨13⟩ = true ∧ ((s.warp l).r32 ⟨176⟩ <<< (11 : Nat)) = 4096)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 0 ∧ (s.warp l).r32 ⟨171⟩ = 0 ∧ (s.warp l).r32 ⟨176⟩ = 1 ∧ (s.warp l).pred ⟨13⟩ = false) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ (s.warp l).r32 ⟨171⟩ = 4096 ∧ (s.warp l).r32 ⟨176⟩ = 2 ∧ (s.warp l).pred ⟨13⟩ = true) at hl
    rcases hl with ⟨z246, z247, z171, z176, z13⟩ | ⟨z246, z247, z171, z176, z13⟩
    all_goals simp only [z246, z247, z171, z176, z13] <;> decide

theorem at301 (ar : Arith) (s t : State) (h : Rel 301 s t) : One ar 301 s t := by
  have ka : packed[301]? = some (selp_b32 ⟨178⟩ 0 (.reg ⟨177⟩) ⟨13⟩) := rfl
  left
  refine ⟨step ar _ s, warpStep_next ka (control_plain _ _ rfl), f_drop rfl, ?_⟩
  refine ⟨⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩,fun l => ?_⟩
  · exact LaneEq.set32_left (h.eq.lane l) (((if (s.warp l).pred ⟨13⟩ then 0 else (s.warp l).r32 ⟨177⟩))) (d := ⟨178⟩) rfl
  · change ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 0 ∧ (s.warp l).r32 ⟨171⟩ = 0 ∧ (if (s.warp l).pred ⟨13⟩ then 0 else (s.warp l).r32 ⟨177⟩) = 2048) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ (s.warp l).r32 ⟨171⟩ = 4096 ∧ (if (s.warp l).pred ⟨13⟩ then 0 else (s.warp l).r32 ⟨177⟩) = 0)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 0 ∧ (s.warp l).r32 ⟨171⟩ = 0 ∧ (s.warp l).pred ⟨13⟩ = false ∧ (s.warp l).r32 ⟨177⟩ = 2048) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ (s.warp l).r32 ⟨171⟩ = 4096 ∧ (s.warp l).pred ⟨13⟩ = true ∧ (s.warp l).r32 ⟨177⟩ = 4096) at hl
    rcases hl with ⟨z246, z247, z171, z13, z177⟩ | ⟨z246, z247, z171, z13, z177⟩
    all_goals simp only [z246, z247, z171, z13, z177] <;> decide

theorem at302 (ar : Arith) (s t : State) (h : Rel 302 s t) : One ar 302 s t := by
  have ka : packed[302]? = some (shl_b32 ⟨179⟩ (.reg ⟨178⟩) 1) := rfl
  have kb : staged[f 302]? = some (xor_b32 ⟨179⟩ (.reg ⟨171⟩) 4096) := B_get ka rfl
  right; right
  refine ⟨⟨302+1,.running⟩,step ar (shl_b32 ⟨179⟩ (.reg ⟨178⟩) 1) s,step ar (xor_b32 ⟨179⟩ (.reg ⟨171⟩) 4096) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl), f_keep (a := 302) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    refine LaneEq.set32 (h.eq.lane l) (d := ⟨179⟩) (va := ((s.warp l).r32 ⟨178⟩ <<< (1 : Nat))) (vb := (t.warp l).r32 ⟨171⟩ ^^^ 4096) ?_
    rw [← (h.eq.lane l).r32 ⟨171⟩ rfl]
    have hl := h.inv l
    change ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 0 ∧ (s.warp l).r32 ⟨171⟩ = 0 ∧ (s.warp l).r32 ⟨178⟩ = 2048) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ (s.warp l).r32 ⟨171⟩ = 4096 ∧ (s.warp l).r32 ⟨178⟩ = 0) at hl
    rcases hl with ⟨z246, z247, z171, z178⟩ | ⟨z246, z247, z171, z178⟩
    all_goals simp only [z171, z178] <;> decide
  · change ((s.warp l).r32 ⟨246⟩ = 4294967295 ∧ (s.warp l).r32 ⟨247⟩ = 1) ∨
      ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 0) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 1)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨246⟩ = 0 ∧ (s.warp l).r32 ⟨247⟩ = 0 ∧ (s.warp l).r32 ⟨171⟩ = 0 ∧ (s.warp l).r32 ⟨178⟩ = 2048) ∨
      ((s.warp l).r32 ⟨246⟩ = 1 ∧ (s.warp l).r32 ⟨247⟩ = 1 ∧ (s.warp l).r32 ⟨171⟩ = 4096 ∧ (s.warp l).r32 ⟨178⟩ = 0) at hl
    rcases hl with ⟨z246, z247, z171, z178⟩ | ⟨z246, z247, z171, z178⟩
    all_goals simp only [z246, z247] <;> decide
end Parity
--- AGENT
