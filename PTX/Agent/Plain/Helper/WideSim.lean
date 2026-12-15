--- AGENT
import Agent.Plain.Helper.MaskSim
import Agent.Plain.Helper.Simulation

/-! Replace four loop address additions with wide multiply-adds. Only the
scratch register r198 is repurposed. The old comparison is expressed directly
in terms of the previous stage so even the predicates agree. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
namespace WAddress
open Instr EvB WB Ring

theorem topRegs (P : Params) (x : RaceLib.ALane) (j : Nat) :
    (WB.top P x j).regs.r32 ⟨301⟩ = M.c301 j ∧
    (WB.top P x j).regs.r64 ⟨61⟩ = M.c61 P j := by
  induction j with
  | zero =>
    change (RaceLib.runSeg P K 0 LOOP x).regs.r32 ⟨301⟩ = _ ∧
      (RaceLib.runSeg P K 0 LOOP x).regs.r64 ⟨61⟩ = _
    rw [p_r301 P x LOOP (by decide) (by decide),p_q61 P x LOOP (by decide) (by decide)]
    exact ⟨M.z301,M.z61 P⟩
  | succ j ih =>
    change (RaceLib.runSeg P K LOOP BODY (WB.top P x j)).regs.r32 ⟨301⟩ = _ ∧
      (RaceLib.runSeg P K LOOP BODY (WB.top P x j)).regs.r64 ⟨61⟩ = _
    rw [l_r301 P x.regs _ (top_inv P x j) BODY (by decide) (by decide),
        l_q61 P x.regs _ (top_inv P x j) BODY (by decide) (by decide),ih.1,ih.2]
    exact ⟨M.n301 j,M.n61 P j⟩

def ignoreReg (r : Reg32) : Bool := r.id == 198
abbrev EqR := StEq (fun _ => false) ignoreReg

def Saved (a : Nat) (s : State) : Prop :=
  a = 317 → ∀ l, (s.warp l).r32 ⟨198⟩ = (s.warp l).r32 ⟨301⟩ + 1

def Next (ar : Arith) (a : Nat) : Prop :=
  ∀ s t p u, EqR s t → Saved a s → CopyMask.Inv a t →
    warpStep ar masked a s = some (p,u) →
    ∃ v, warpStep ar wideMasked a t = some (p,v) ∧ EqR u v ∧
      Saved p.pc u ∧ (p.status = .waiting → Saved (a+1) u)

theorem straight (ar : Arith) (a : Nat) (i j : Instr) (hi : masked[a]? = some i)
    (hj : wideMasked[a]? = some j) (pi : i.plain = true) (pj : j.plain = true)
    (he : ∀ s t, EqR s t → Saved a s → CopyMask.Inv a t →
      EqR (step ar i s) (step ar j t) ∧ Saved (a+1) (step ar i s)) : Next ar a := by
  intro s t p u h hx ht hw
  rw [warpStep_next hi (control_plain _ _ pi)] at hw
  cases hw
  obtain ⟨eq,hs⟩ := he s t h hx ht
  exact ⟨_,warpStep_next hj (control_plain _ _ pj),eq,hs,fun _ => hs⟩

theorem initIdx (ar : Arith) : Next ar 316 := by
  refine straight ar 316 (add_s32 ⟨198⟩ (.reg ⟨301⟩) 1)
    (mad_lo_s32 ⟨198⟩ (.reg ⟨335⟩) 2 8) rfl rfl rfl rfl ?_
  intro s t h _ _
  refine ⟨⟨fun l => ?_,h.shared,h.global,h.async,h.params⟩,fun _ _ => rfl⟩
  exact ((h.lane l).set32_left (d := ⟨198⟩) _ rfl).set32_right (d := ⟨198⟩) _ rfl

theorem compareIdx (ar : Arith) : Next ar 317 := by
  refine straight ar 317 (setp_gt_s32 ⟨19⟩ (.reg ⟨198⟩) 3)
    (setp_gt_s32 ⟨19⟩ (.reg ⟨301⟩) 2) rfl rfl rfl rfl ?_
  intro s t h hs ht
  refine ⟨⟨fun l => ?_,h.shared,h.global,h.async,h.params⟩,by intro h; cases h⟩
  obtain ⟨j,_,_,hw⟩ := ht (by decide)
  obtain ⟨x,hx⟩ := hw l
  have e : (3#32).slt ((s.warp l).r32 ⟨198⟩) = (2#32).slt ((t.warp l).r32 ⟨301⟩) := by
    rw [hs rfl,(h.lane l).r32 ⟨301⟩ rfl,hx.r32 ⟨301⟩ (by decide),
      stL t.params x j 317 3 rfl,c_r301 _ _ 3 (by decide),(topRegs t.params x j).1]
    exact compare j
  exact (h.lane l).setPred (d := ⟨19⟩) e

theorem ptr46 (ar : Arith) : Next ar 334 := by
  refine straight ar 334 (add_s64 ⟨46⟩ (.reg ⟨61⟩) (.reg ⟨12⟩))
    (mad_wide_s32 ⟨46⟩ (.reg ⟨126⟩) (.reg ⟨198⟩) (.reg ⟨18⟩)) rfl rfl rfl rfl ?_
  intro s t h _ ht
  refine ⟨⟨fun l => ?_,h.shared,h.global,h.async,h.params⟩,by intro h; cases h⟩
  obtain ⟨j,_,hl,hw⟩ := ht (by decide)
  obtain ⟨hp,hj⟩ := hl (by decide)
  obtain ⟨x,hx⟩ := hw l
  have hy := top_inv t.params x j
  have e : (s.warp l).r64 ⟨61⟩ + (s.warp l).r64 ⟨12⟩ =
      wide true ((t.warp l).r32 ⟨126⟩) * wide true ((t.warp l).r32 ⟨198⟩) +
      (t.warp l).r64 ⟨18⟩ := by
    rw [(h.lane l).r64,hx.r64,hx.r32 ⟨126⟩ (by decide),hx.r32 ⟨198⟩ (by decide),
      stL t.params x j 334 20 rfl,c_q61 _ _ 20 (by decide),i_q12 _ _ _ hy 20 (by decide),
      i_q18 _ _ _ hy 20 (by decide),i_r126 _ _ _ hy 20 (by decide),
      l_r198 _ _ _ hy 20 (by decide) (by decide),(topRegs t.params x j).2,
      (CopyMask.counters t.params x j).1]
    exact (address t.params j (Nat.lt_trans hj (CopyMask.bounds hp).2.2.2)
      (V.r118 (x.regs.special .tidX) (x.regs.special .ctaidX) t.params)).symm
  exact (h.lane l).set64 (d := ⟨46⟩) e

theorem ptr47 (ar : Arith) : Next ar 335 := by
  refine straight ar 335 (add_s64 ⟨47⟩ (.reg ⟨61⟩) (.reg ⟨11⟩))
    (mad_wide_s32 ⟨47⟩ (.reg ⟨126⟩) (.reg ⟨198⟩) (.reg ⟨19⟩)) rfl rfl rfl rfl ?_
  intro s t h _ ht
  refine ⟨⟨fun l => ?_,h.shared,h.global,h.async,h.params⟩,by intro h; cases h⟩
  obtain ⟨j,_,hl,hw⟩ := ht (by decide)
  obtain ⟨hp,hj⟩ := hl (by decide)
  obtain ⟨x,hx⟩ := hw l
  have hy := top_inv t.params x j
  have e : (s.warp l).r64 ⟨61⟩ + (s.warp l).r64 ⟨11⟩ =
      wide true ((t.warp l).r32 ⟨126⟩) * wide true ((t.warp l).r32 ⟨198⟩) +
      (t.warp l).r64 ⟨19⟩ := by
    rw [(h.lane l).r64,hx.r64,hx.r32 ⟨126⟩ (by decide),hx.r32 ⟨198⟩ (by decide),
      stL t.params x j 335 21 rfl,c_q61 _ _ 21 (by decide),i_q11 _ _ _ hy 21 (by decide),
      i_q19 _ _ _ hy 21 (by decide),i_r126 _ _ _ hy 21 (by decide),
      l_r198 _ _ _ hy 21 (by decide) (by decide),(topRegs t.params x j).2,
      (CopyMask.counters t.params x j).1]
    exact (address t.params j (Nat.lt_trans hj (CopyMask.bounds hp).2.2.2)
      (V.r119 (x.regs.special .tidX) (x.regs.special .ctaidX) t.params)).symm
  exact (h.lane l).set64 (d := ⟨47⟩) e

theorem ptr48 (ar : Arith) : Next ar 336 := by
  refine straight ar 336 (add_s64 ⟨48⟩ (.reg ⟨61⟩) (.reg ⟨10⟩))
    (mad_wide_s32 ⟨48⟩ (.reg ⟨126⟩) (.reg ⟨198⟩) (.reg ⟨20⟩)) rfl rfl rfl rfl ?_
  intro s t h _ ht
  refine ⟨⟨fun l => ?_,h.shared,h.global,h.async,h.params⟩,by intro h; cases h⟩
  obtain ⟨j,_,hl,hw⟩ := ht (by decide)
  obtain ⟨hp,hj⟩ := hl (by decide)
  obtain ⟨x,hx⟩ := hw l
  have hy := top_inv t.params x j
  have e : (s.warp l).r64 ⟨61⟩ + (s.warp l).r64 ⟨10⟩ =
      wide true ((t.warp l).r32 ⟨126⟩) * wide true ((t.warp l).r32 ⟨198⟩) +
      (t.warp l).r64 ⟨20⟩ := by
    rw [(h.lane l).r64,hx.r64,hx.r32 ⟨126⟩ (by decide),hx.r32 ⟨198⟩ (by decide),
      stL t.params x j 336 22 rfl,c_q61 _ _ 22 (by decide),i_q10 _ _ _ hy 22 (by decide),
      i_q20 _ _ _ hy 22 (by decide),i_r126 _ _ _ hy 22 (by decide),
      l_r198 _ _ _ hy 22 (by decide) (by decide),(topRegs t.params x j).2,
      (CopyMask.counters t.params x j).1]
    exact (address t.params j (Nat.lt_trans hj (CopyMask.bounds hp).2.2.2)
      (V.r120 (x.regs.special .tidX) (x.regs.special .ctaidX) t.params)).symm
  exact (h.lane l).set64 (d := ⟨48⟩) e

theorem ptr49 (ar : Arith) : Next ar 337 := by
  refine straight ar 337 (add_s64 ⟨49⟩ (.reg ⟨61⟩) (.reg ⟨8⟩))
    (mad_wide_s32 ⟨49⟩ (.reg ⟨126⟩) (.reg ⟨198⟩) (.reg ⟨21⟩)) rfl rfl rfl rfl ?_
  intro s t h _ ht
  refine ⟨⟨fun l => ?_,h.shared,h.global,h.async,h.params⟩,by intro h; cases h⟩
  obtain ⟨j,_,hl,hw⟩ := ht (by decide)
  obtain ⟨hp,hj⟩ := hl (by decide)
  obtain ⟨x,hx⟩ := hw l
  have hy := top_inv t.params x j
  have e : (s.warp l).r64 ⟨61⟩ + (s.warp l).r64 ⟨8⟩ =
      wide true ((t.warp l).r32 ⟨126⟩) * wide true ((t.warp l).r32 ⟨198⟩) +
      (t.warp l).r64 ⟨21⟩ := by
    rw [(h.lane l).r64,hx.r64,hx.r32 ⟨126⟩ (by decide),hx.r32 ⟨198⟩ (by decide),
      stL t.params x j 337 23 rfl,c_q61 _ _ 23 (by decide),i_q8 _ _ _ hy 23 (by decide),
      i_q21 _ _ _ hy 23 (by decide),i_r126 _ _ _ hy 23 (by decide),
      l_r198 _ _ _ hy 23 (by decide) (by decide),(topRegs t.params x j).2,
      (CopyMask.counters t.params x j).1]
    exact (address t.params j (Nat.lt_trans hj (CopyMask.bounds hp).2.2.2)
      (V.r121 (x.regs.special .tidX) (x.regs.special .ctaidX) t.params)).symm
  exact (h.lane l).set64 (d := ⟨49⟩) e

def jumpOK (i : Instr) :=
  match i.core with
  | .bra l | .bra_uni l =>
    match findLabel masked l with
    | some b => (findLabel wideMasked l == some b) && (b != 317)
    | none => true
  | _ => true

def special : List Nat := [316,317,334,335,336,337]

theorem checked : allIdx (fun a i => special.contains a ||
    (i.safe (fun _ => false) ignoreReg && i.noShfl && jumpOK i)) 0 masked = true :=
  by decide +kernel

theorem next (ar : Arith) (a : Nat) : Next ar a := by
  by_cases ha : a ∈ special
  · simp only [special,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
    · exact initIdx ar
    · exact compareIdx ar
    · exact ptr46 ar
    · exact ptr47 ar
    · exact ptr48 ar
    · exact ptr49 ar
  intro s t p u h hs _ hw
  obtain ⟨i,hk,hc⟩ := warpStep_cases hw
  have ok : (i.safe (fun _ => false) ignoreReg && i.noShfl && jumpOK i) = true := by
    have := allIdx_get masked 0 checked a i hk
    simpa only [Nat.zero_add,Bool.or_eq_true,List.contains_iff_mem,ha,false_or] using this
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨hi,hn⟩,hj⟩ := ok
  simp only [special,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or] at ha
  have hb : wideMasked[a]? = some i := by
    unfold masked at hk
    rw [List.getElem?_set_ne (by omega),List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega),List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega),List.getElem?_set_ne (by omega)] at hk
    exact hk
  have he := control_congr i s.warp t.warp (fun l => (h.lane l).pred) hn
  have saved : ∀ r, Saved (a+1) r := by intro r e; omega
  rcases hc with ⟨hc,rfl,rfl⟩|⟨hc,rfl,rfl⟩|⟨l,b,hc,hf,rfl,rfl⟩|⟨hc,rfl,rfl⟩
  · exact ⟨t,warpStep_stop hb (he ▸ hc),h,hs,fun _ => saved _⟩
  · exact ⟨t,warpStep_sync hb (he ▸ hc),h,hs,fun _ => saved _⟩
  · unfold jumpOK at hj
    rcases control_jump_core i _ _ hc with e|e <;>
      simp only [e,hf,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hj
    all_goals exact ⟨t,warpStep_jump hb (he ▸ hc) hj.1,h,
      fun h => False.elim (hj.2 h),fun _ => saved _⟩
  · exact ⟨_,warpStep_next hb (he ▸ hc),stepActive_congr ar i _ _ _ hi h,saved _,fun _ => saved _⟩

def simulation (ar : Arith) : FSim ar masked wideMasked where
  f := id
  R := fun a s t => EqR s t ∧ Saved a s ∧ CopyMask.Inv a t
  f_mono := fun _ _ h => h
  f_zero := rfl
  R_mem := fun _ _ _ h => ⟨h.1.shared,h.1.global⟩
  R_stable := fun _ _ _ _ _ h =>
    ⟨⟨h.1.lane,rfl,rfl,h.1.async,h.1.params⟩,h.2.1,h.2.2⟩
  init := fun s =>
    ⟨⟨fun _ => ⟨fun _ _ => rfl,fun _ _ => rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,
      (by intro h; cases h),CopyMask.init s⟩
  step := by
    rintro a s t p u ⟨h,hs,ht⟩ hw
    obtain ⟨v,hv,he,hp,hr⟩ := next ar a s t p u h hs ht hw
    have hi := CopyMask.advance ht (CopyMask.same ht hv)
    right
    refine ⟨v,hv,he.shared,he.global,?_⟩
    cases p with
    | mk b status =>
      cases status
      · exact ⟨he,hp,hi⟩
      · exact ⟨rfl,he,hr rfl,hi⟩
      · trivial
end WAddress
--- AGENT
