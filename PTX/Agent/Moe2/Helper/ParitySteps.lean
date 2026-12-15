--- AGENT
import Agent.Moe2.Helper.Parity

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
open Instr
namespace Parity
open OPT (packed)

def One (ar : Arith) (a : Nat) (sA sB : State) : Prop :=
    (∃ sA', warpStep ar packed a sA = some (⟨a + 1, Status.running⟩, sA') ∧ f (a + 1) = f a ∧
       (Rel (a + 1) sA' sB)) ∨
    (warpStep ar packed a sA = none ∧ warpStep ar staged (f a) sB = none) ∨
    (∃ pA sA' sB', warpStep ar packed a sA = some (pA, sA') ∧
       warpStep ar staged (f a) sB = some (⟨f pA.pc, pA.status⟩, sB') ∧
       sA'.shared = sB'.shared ∧ sA'.global = sB'.global ∧
       match pA.status with
       | Status.running => Rel pA.pc sA' sB'
       | Status.waiting => f (a + 1) = f a + 1 ∧ (Rel (a + 1) sA' sB')
       | Status.done => True)

theorem at227 (ar : Arith) (s t : State) (h : Rel 227 s t) : One ar 227 s t := by
  have ka : packed[227]? = some (mov_b32 ⟨300⟩ 1) := rfl
  have kb : staged[f 227]? = some (mov_b32 ⟨300⟩ 1) := B_get ka rfl
  right; right
  refine ⟨⟨227+1,.running⟩,step ar (mov_b32 ⟨300⟩ 1) s,step ar (mov_b32 ⟨300⟩ 1) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl), f_keep (a := 227) rfl]
  refine ⟨?_,fun l => ?_⟩
  · exact stepActive_congr ar (mov_b32 ⟨300⟩ 1) (fun _ => true) s t rfl h.eq
  · change ((1 : BitVec 32) = 1)
    decide

theorem at228 (ar : Arith) (s t : State) (h : Rel 228 s t) : One ar 228 s t := by
  have ka : packed[228]? = some (mov_b32 ⟨299⟩ 4294967295) := rfl
  left
  refine ⟨step ar _ s, warpStep_next ka (control_plain _ _ rfl), f_drop rfl, ?_⟩
  refine ⟨⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩,fun l => ?_⟩
  · exact LaneEq.set32_left (h.eq.lane l) (((4294967295 : BitVec 32))) (d := ⟨299⟩) rfl
  · change ((4294967295 : BitVec 32) = 4294967295 ∧ (s.warp l).r32 ⟨300⟩ = 1) ∨
      ((4294967295 : BitVec 32) = 0 ∧ (s.warp l).r32 ⟨300⟩ = 0) ∨
      ((4294967295 : BitVec 32) = 1 ∧ (s.warp l).r32 ⟨300⟩ = 1)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨300⟩ = 1) at hl
    have z300 := hl
    all_goals simp only [z300] <;> decide

theorem at232 (ar : Arith) (s t : State) (h : Rel 232 s t) : One ar 232 s t := by
  have ka : packed[232]? = some (add_s32 ⟨168⟩ (.reg ⟨299⟩) 1) := rfl
  left
  refine ⟨step ar _ s, warpStep_next ka (control_plain _ _ rfl), f_drop rfl, ?_⟩
  refine ⟨⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩,fun l => ?_⟩
  · exact LaneEq.set32_left (h.eq.lane l) ((((s.warp l).r32 ⟨299⟩ + 1))) (d := ⟨168⟩) rfl
  · change ((s.warp l).r32 ⟨299⟩ = 4294967295 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ ((s.warp l).r32 ⟨299⟩ + 1) = 0) ∨
      ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 0 ∧ ((s.warp l).r32 ⟨299⟩ + 1) = 1) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ ((s.warp l).r32 ⟨299⟩ + 1) = 2)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨299⟩ = 4294967295 ∧ (s.warp l).r32 ⟨300⟩ = 1) ∨
      ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 0) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 1) at hl
    rcases hl with ⟨z299, z300⟩ | ⟨z299, z300⟩ | ⟨z299, z300⟩
    all_goals simp only [z299, z300] <;> decide

theorem at233 (ar : Arith) (s t : State) (h : Rel 233 s t) : One ar 233 s t := by
  have ka : packed[233]? = some (setp_gt_s32 ⟨10⟩ (.reg ⟨168⟩) 1) := rfl
  left
  refine ⟨step ar _ s, warpStep_next ka (control_plain _ _ rfl), f_drop rfl, ?_⟩
  refine ⟨⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩,fun l => ?_⟩
  · exact skipPred (h.eq.lane l) (((BitVec.slt 1 ((s.warp l).r32 ⟨168⟩)))) (p := ⟨10⟩) rfl
  · change ((s.warp l).r32 ⟨299⟩ = 4294967295 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ (s.warp l).r32 ⟨168⟩ = 0 ∧ (BitVec.slt 1 ((s.warp l).r32 ⟨168⟩)) = false) ∨
      ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 0 ∧ (s.warp l).r32 ⟨168⟩ = 1 ∧ (BitVec.slt 1 ((s.warp l).r32 ⟨168⟩)) = false) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ (s.warp l).r32 ⟨168⟩ = 2 ∧ (BitVec.slt 1 ((s.warp l).r32 ⟨168⟩)) = true)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨299⟩ = 4294967295 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ (s.warp l).r32 ⟨168⟩ = 0) ∨
      ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 0 ∧ (s.warp l).r32 ⟨168⟩ = 1) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ (s.warp l).r32 ⟨168⟩ = 2) at hl
    rcases hl with ⟨z299, z300, z168⟩ | ⟨z299, z300, z168⟩ | ⟨z299, z300, z168⟩
    all_goals simp only [z299, z300, z168] <;> decide

theorem at234 (ar : Arith) (s t : State) (h : Rel 234 s t) : One ar 234 s t := by
  have ka : packed[234]? = some (selp_b32 ⟨299⟩ 0 (.reg ⟨168⟩) ⟨10⟩) := rfl
  left
  refine ⟨step ar _ s, warpStep_next ka (control_plain _ _ rfl), f_drop rfl, ?_⟩
  refine ⟨⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩,fun l => ?_⟩
  · exact LaneEq.set32_left (h.eq.lane l) (((if (s.warp l).pred ⟨10⟩ then 0 else (s.warp l).r32 ⟨168⟩))) (d := ⟨299⟩) rfl
  · change ((if (s.warp l).pred ⟨10⟩ then 0 else (s.warp l).r32 ⟨168⟩) = 0 ∧ (s.warp l).r32 ⟨300⟩ = 1) ∨
      ((if (s.warp l).pred ⟨10⟩ then 0 else (s.warp l).r32 ⟨168⟩) = 1 ∧ (s.warp l).r32 ⟨300⟩ = 0)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨299⟩ = 4294967295 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ (s.warp l).r32 ⟨168⟩ = 0 ∧ (s.warp l).pred ⟨10⟩ = false) ∨
      ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 0 ∧ (s.warp l).r32 ⟨168⟩ = 1 ∧ (s.warp l).pred ⟨10⟩ = false) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ (s.warp l).r32 ⟨168⟩ = 2 ∧ (s.warp l).pred ⟨10⟩ = true) at hl
    rcases hl with ⟨z299, z300, z168, z10⟩ | ⟨z299, z300, z168, z10⟩ | ⟨z299, z300, z168, z10⟩
    all_goals simp only [z300, z168, z10] <;> decide

theorem at249 (ar : Arith) (s t : State) (h : Rel 249 s t) : One ar 249 s t := by
  have ka : packed[249]? = some (add_s32 ⟨171⟩ (.reg ⟨300⟩) 1) := rfl
  left
  refine ⟨step ar _ s, warpStep_next ka (control_plain _ _ rfl), f_drop rfl, ?_⟩
  refine ⟨⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩,fun l => ?_⟩
  · exact LaneEq.set32_left (h.eq.lane l) ((((s.warp l).r32 ⟨300⟩ + 1))) (d := ⟨171⟩) rfl
  · change ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ ((s.warp l).r32 ⟨300⟩ + 1) = 2) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 0 ∧ ((s.warp l).r32 ⟨300⟩ + 1) = 1)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 1) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 0) at hl
    rcases hl with ⟨z299, z300⟩ | ⟨z299, z300⟩
    all_goals simp only [z299, z300] <;> decide

theorem at250 (ar : Arith) (s t : State) (h : Rel 250 s t) : One ar 250 s t := by
  have ka : packed[250]? = some (setp_gt_s32 ⟨11⟩ (.reg ⟨171⟩) 1) := rfl
  left
  refine ⟨step ar _ s, warpStep_next ka (control_plain _ _ rfl), f_drop rfl, ?_⟩
  refine ⟨⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩,fun l => ?_⟩
  · exact skipPred (h.eq.lane l) (((BitVec.slt 1 ((s.warp l).r32 ⟨171⟩)))) (p := ⟨11⟩) rfl
  · change ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ (s.warp l).r32 ⟨171⟩ = 2 ∧ (BitVec.slt 1 ((s.warp l).r32 ⟨171⟩)) = true) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 0 ∧ (s.warp l).r32 ⟨171⟩ = 1 ∧ (BitVec.slt 1 ((s.warp l).r32 ⟨171⟩)) = false)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ (s.warp l).r32 ⟨171⟩ = 2) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 0 ∧ (s.warp l).r32 ⟨171⟩ = 1) at hl
    rcases hl with ⟨z299, z300, z171⟩ | ⟨z299, z300, z171⟩
    all_goals simp only [z299, z300, z171] <;> decide

theorem at251 (ar : Arith) (s t : State) (h : Rel 251 s t) : One ar 251 s t := by
  have ka : packed[251]? = some (selp_b32 ⟨300⟩ 0 (.reg ⟨171⟩) ⟨11⟩) := rfl
  have kb : staged[f 251]? = some (xor_b32 ⟨300⟩ (.reg ⟨300⟩) 1) := B_get ka rfl
  right; right
  refine ⟨⟨251+1,.running⟩,step ar (selp_b32 ⟨300⟩ 0 (.reg ⟨171⟩) ⟨11⟩) s,step ar (xor_b32 ⟨300⟩ (.reg ⟨300⟩) 1) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl), f_keep (a := 251) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    refine LaneEq.set32 (h.eq.lane l) (d := ⟨300⟩) (va := (if (s.warp l).pred ⟨11⟩ then 0 else (s.warp l).r32 ⟨171⟩)) (vb := (t.warp l).r32 ⟨300⟩ ^^^ 1) ?_
    rw [← (h.eq.lane l).r32 ⟨300⟩ rfl]
    have hl := h.inv l
    change ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ (s.warp l).r32 ⟨171⟩ = 2 ∧ (s.warp l).pred ⟨11⟩ = true) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 0 ∧ (s.warp l).r32 ⟨171⟩ = 1 ∧ (s.warp l).pred ⟨11⟩ = false) at hl
    rcases hl with ⟨z299, z300, z171, z11⟩ | ⟨z299, z300, z171, z11⟩
    all_goals simp only [z300, z171, z11] <;> decide
  · change ((s.warp l).r32 ⟨299⟩ = 0 ∧ (if (s.warp l).pred ⟨11⟩ then 0 else (s.warp l).r32 ⟨171⟩) = 0) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (if (s.warp l).pred ⟨11⟩ then 0 else (s.warp l).r32 ⟨171⟩) = 1)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ (s.warp l).r32 ⟨171⟩ = 2 ∧ (s.warp l).pred ⟨11⟩ = true) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 0 ∧ (s.warp l).r32 ⟨171⟩ = 1 ∧ (s.warp l).pred ⟨11⟩ = false) at hl
    rcases hl with ⟨z299, z300, z171, z11⟩ | ⟨z299, z300, z171, z11⟩
    all_goals simp only [z299, z171, z11] <;> decide

theorem at253 (ar : Arith) (s t : State) (h : Rel 253 s t) : One ar 253 s t := by
  have ka : packed[253]? = some (shl_b32 ⟨172⟩ (.reg ⟨300⟩) 12) := rfl
  have kb : staged[f 253]? = some (shl_b32 ⟨172⟩ (.reg ⟨300⟩) 12) := B_get ka rfl
  right; right
  refine ⟨⟨253+1,.running⟩,step ar (shl_b32 ⟨172⟩ (.reg ⟨300⟩) 12) s,step ar (shl_b32 ⟨172⟩ (.reg ⟨300⟩) 12) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl), f_keep (a := 253) rfl]
  refine ⟨?_,fun l => ?_⟩
  · exact stepActive_congr ar (shl_b32 ⟨172⟩ (.reg ⟨300⟩) 12) (fun _ => true) s t rfl h.eq
  · change ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 0 ∧ ((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) = 0) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ ((s.warp l).r32 ⟨300⟩ <<< (12 : Nat)) = 4096)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 0) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 1) at hl
    rcases hl with ⟨z299, z300⟩ | ⟨z299, z300⟩
    all_goals simp only [z299, z300] <;> decide

theorem at272 (ar : Arith) (s t : State) (h : Rel 272 s t) : One ar 272 s t := by
  have ka : packed[272]? = some (add_s32 ⟨177⟩ (.reg ⟨299⟩) 1) := rfl
  left
  refine ⟨step ar _ s, warpStep_next ka (control_plain _ _ rfl), f_drop rfl, ?_⟩
  refine ⟨⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩,fun l => ?_⟩
  · exact LaneEq.set32_left (h.eq.lane l) ((((s.warp l).r32 ⟨299⟩ + 1))) (d := ⟨177⟩) rfl
  · change ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 0 ∧ (s.warp l).r32 ⟨172⟩ = 0 ∧ ((s.warp l).r32 ⟨299⟩ + 1) = 1) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ (s.warp l).r32 ⟨172⟩ = 4096 ∧ ((s.warp l).r32 ⟨299⟩ + 1) = 2)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 0 ∧ (s.warp l).r32 ⟨172⟩ = 0) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ (s.warp l).r32 ⟨172⟩ = 4096) at hl
    rcases hl with ⟨z299, z300, z172⟩ | ⟨z299, z300, z172⟩
    all_goals simp only [z299, z300, z172] <;> decide

theorem at273 (ar : Arith) (s t : State) (h : Rel 273 s t) : One ar 273 s t := by
  have ka : packed[273]? = some (setp_gt_s32 ⟨13⟩ (.reg ⟨177⟩) 1) := rfl
  left
  refine ⟨step ar _ s, warpStep_next ka (control_plain _ _ rfl), f_drop rfl, ?_⟩
  refine ⟨⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩,fun l => ?_⟩
  · exact skipPred (h.eq.lane l) (((BitVec.slt 1 ((s.warp l).r32 ⟨177⟩)))) (p := ⟨13⟩) rfl
  · change ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 0 ∧ (s.warp l).r32 ⟨172⟩ = 0 ∧ (s.warp l).r32 ⟨177⟩ = 1 ∧ (BitVec.slt 1 ((s.warp l).r32 ⟨177⟩)) = false) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ (s.warp l).r32 ⟨172⟩ = 4096 ∧ (s.warp l).r32 ⟨177⟩ = 2 ∧ (BitVec.slt 1 ((s.warp l).r32 ⟨177⟩)) = true)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 0 ∧ (s.warp l).r32 ⟨172⟩ = 0 ∧ (s.warp l).r32 ⟨177⟩ = 1) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ (s.warp l).r32 ⟨172⟩ = 4096 ∧ (s.warp l).r32 ⟨177⟩ = 2) at hl
    rcases hl with ⟨z299, z300, z172, z177⟩ | ⟨z299, z300, z172, z177⟩
    all_goals simp only [z299, z300, z172, z177] <;> decide

theorem at274 (ar : Arith) (s t : State) (h : Rel 274 s t) : One ar 274 s t := by
  have ka : packed[274]? = some (shl_b32 ⟨178⟩ (.reg ⟨177⟩) 11) := rfl
  left
  refine ⟨step ar _ s, warpStep_next ka (control_plain _ _ rfl), f_drop rfl, ?_⟩
  refine ⟨⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩,fun l => ?_⟩
  · exact LaneEq.set32_left (h.eq.lane l) ((((s.warp l).r32 ⟨177⟩ <<< (11 : Nat)))) (d := ⟨178⟩) rfl
  · change ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 0 ∧ (s.warp l).r32 ⟨172⟩ = 0 ∧ (s.warp l).pred ⟨13⟩ = false ∧ ((s.warp l).r32 ⟨177⟩ <<< (11 : Nat)) = 2048) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ (s.warp l).r32 ⟨172⟩ = 4096 ∧ (s.warp l).pred ⟨13⟩ = true ∧ ((s.warp l).r32 ⟨177⟩ <<< (11 : Nat)) = 4096)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 0 ∧ (s.warp l).r32 ⟨172⟩ = 0 ∧ (s.warp l).r32 ⟨177⟩ = 1 ∧ (s.warp l).pred ⟨13⟩ = false) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ (s.warp l).r32 ⟨172⟩ = 4096 ∧ (s.warp l).r32 ⟨177⟩ = 2 ∧ (s.warp l).pred ⟨13⟩ = true) at hl
    rcases hl with ⟨z299, z300, z172, z177, z13⟩ | ⟨z299, z300, z172, z177, z13⟩
    all_goals simp only [z299, z300, z172, z177, z13] <;> decide

theorem at275 (ar : Arith) (s t : State) (h : Rel 275 s t) : One ar 275 s t := by
  have ka : packed[275]? = some (selp_b32 ⟨179⟩ 0 (.reg ⟨178⟩) ⟨13⟩) := rfl
  left
  refine ⟨step ar _ s, warpStep_next ka (control_plain _ _ rfl), f_drop rfl, ?_⟩
  refine ⟨⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩,fun l => ?_⟩
  · exact LaneEq.set32_left (h.eq.lane l) (((if (s.warp l).pred ⟨13⟩ then 0 else (s.warp l).r32 ⟨178⟩))) (d := ⟨179⟩) rfl
  · change ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 0 ∧ (s.warp l).r32 ⟨172⟩ = 0 ∧ (if (s.warp l).pred ⟨13⟩ then 0 else (s.warp l).r32 ⟨178⟩) = 2048) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ (s.warp l).r32 ⟨172⟩ = 4096 ∧ (if (s.warp l).pred ⟨13⟩ then 0 else (s.warp l).r32 ⟨178⟩) = 0)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 0 ∧ (s.warp l).r32 ⟨172⟩ = 0 ∧ (s.warp l).pred ⟨13⟩ = false ∧ (s.warp l).r32 ⟨178⟩ = 2048) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ (s.warp l).r32 ⟨172⟩ = 4096 ∧ (s.warp l).pred ⟨13⟩ = true ∧ (s.warp l).r32 ⟨178⟩ = 4096) at hl
    rcases hl with ⟨z299, z300, z172, z13, z178⟩ | ⟨z299, z300, z172, z13, z178⟩
    all_goals simp only [z299, z300, z172, z13, z178] <;> decide

theorem at276 (ar : Arith) (s t : State) (h : Rel 276 s t) : One ar 276 s t := by
  have ka : packed[276]? = some (shl_b32 ⟨180⟩ (.reg ⟨179⟩) 1) := rfl
  have kb : staged[f 276]? = some (xor_b32 ⟨180⟩ (.reg ⟨172⟩) 4096) := B_get ka rfl
  right; right
  refine ⟨⟨276+1,.running⟩,step ar (shl_b32 ⟨180⟩ (.reg ⟨179⟩) 1) s,step ar (xor_b32 ⟨180⟩ (.reg ⟨172⟩) 4096) t,warpStep_next ka (control_plain _ _ rfl),
    ?_,h.eq.shared,h.eq.global,?_⟩
  · rw [warpStep_next kb (control_plain _ _ rfl), f_keep (a := 276) rfl]
  refine ⟨?_,fun l => ?_⟩
  · refine ⟨fun l => ?_,h.eq.shared,h.eq.global,h.eq.async,h.eq.params⟩
    refine LaneEq.set32 (h.eq.lane l) (d := ⟨180⟩) (va := ((s.warp l).r32 ⟨179⟩ <<< (1 : Nat))) (vb := (t.warp l).r32 ⟨172⟩ ^^^ 4096) ?_
    rw [← (h.eq.lane l).r32 ⟨172⟩ rfl]
    have hl := h.inv l
    change ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 0 ∧ (s.warp l).r32 ⟨172⟩ = 0 ∧ (s.warp l).r32 ⟨179⟩ = 2048) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ (s.warp l).r32 ⟨172⟩ = 4096 ∧ (s.warp l).r32 ⟨179⟩ = 0) at hl
    rcases hl with ⟨z299, z300, z172, z179⟩ | ⟨z299, z300, z172, z179⟩
    all_goals simp only [z172, z179] <;> decide
  · change ((s.warp l).r32 ⟨299⟩ = 4294967295 ∧ (s.warp l).r32 ⟨300⟩ = 1) ∨
      ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 0) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 1)
    have hl := h.inv l
    change ((s.warp l).r32 ⟨299⟩ = 0 ∧ (s.warp l).r32 ⟨300⟩ = 0 ∧ (s.warp l).r32 ⟨172⟩ = 0 ∧ (s.warp l).r32 ⟨179⟩ = 2048) ∨
      ((s.warp l).r32 ⟨299⟩ = 1 ∧ (s.warp l).r32 ⟨300⟩ = 1 ∧ (s.warp l).r32 ⟨172⟩ = 4096 ∧ (s.warp l).r32 ⟨179⟩ = 0) at hl
    rcases hl with ⟨z299, z300, z172, z179⟩ | ⟨z299, z300, z172, z179⟩
    all_goals simp only [z299, z300] <;> decide
end Parity
--- AGENT
