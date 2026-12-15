--- AGENT
import Agent.Moe1.Helper.OffsetSteps

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
open Instr
namespace Offset
open Parity (staged)
theorem masks (i : Instr) : ∀ (s t : State) (act : Fin 32 → Bool),
    i.safe deadP (fun _ => false) deadR = true → Same s t →
    i.lanes s.warp act = i.lanes t.warp act := by
  induction i with
  | guard p i ih | guard_not p i ih =>
    intro s t act hs h
    simp only [Instr.safe,Bool.and_eq_true,Bool.not_eq_true'] at hs
    simp only [Instr.lanes,fun l => (h.lane l).pred p hs.2]
    exact ih _ _ _ hs.1 h
  | _ => intros; rfl

theorem ctl (i : Instr) {s t : State} (hs : i.safe deadP (fun _ => false) deadR = true)
    (h : Same s t) (hn : i.noShfl = true) : i.control s.warp = i.control t.warp := by
  unfold Instr.control
  rw [masks i s t _ hs h]
  unfold Instr.noShfl at hn
  split <;> first | rfl | simp_all

def jumpOK (a : Nat) (i : Instr) : Bool :=
  match i.core with
  | bra t =>
    (match findLabel staged t with
     | some b => (findLabel moeGemm1B t == some (f b)) && (phase b == 0 || phase b == phase a)
     | none => false)
  | _ => true

def check (a : Nat) (i : Instr) : Bool :=
  special a || (!rem a && i.safe deadP (fun _ => false) deadR &&
    (phase a == 0 || frame i) && i.noShfl && jumpOK a i &&
    (phase (a + 1) == 0 || phase (a + 1) == phase a))

theorem staged_length : staged.length = 425 := by decide +kernel

theorem checked : allIdx check 0 staged = true := by decide +kernel

theorem regular {a : Nat} {s t : State} (ar : Arith) (h : Rel a s t) (hs : special a = false) :
    One ar a s t := by
  cases hk : staged[a]? with
  | none =>
    right; left
    have hlen := List.getElem?_eq_none_iff.1 hk
    rw [staged_length] at hlen
    have hB : moeGemm1B[f a]? = none := by
      apply List.getElem?_eq_none_iff.2
      rw [show moeGemm1B.length = f 425 by decide +kernel]
      exact f_mono _ _ hlen
    exact ⟨by simp [warpStep,hk],by simp [warpStep,hB]⟩
  | some i =>
    have hc := allIdx_get staged 0 checked a i hk
    rw [Nat.zero_add,check,hs,Bool.false_or] at hc
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨⟨hr,hsafe⟩,hfr⟩,hn⟩,hj⟩,hp⟩ := hc
    have hB := B_get hk hr
    simp only [rep,hs,Bool.not_false,ite_true] at hB
    have hctl := ctl i hsafe h.eq hn
    right
    cases ca : i.control s.warp with
    | none =>
      left
      exact ⟨by simp [warpStep,hk,ca],by simp [warpStep,hB,← hctl,ca]⟩
    | some c =>
      have cb : i.control t.warp = some c := hctl.symm.trans ca
      right
      cases c with
      | next =>
        have h' : Same (step ar i s) (step ar i t) :=
          stepActive_congr ar i _ _ _ hsafe h.eq
        refine ⟨⟨a+1,.running⟩,step ar i s,step ar i t,warpStep_next hk ca,?_,
          h'.shared,h'.global,transport (a := a) ⟨h',fun l => ?_⟩ hp⟩
        · rw [warpStep_next hB cb,f_keep hr]
        · simp only [Bool.or_eq_true,beq_iff_eq] at hfr
          rcases hfr with z|fr
          · rw [z]; exact True.intro
          · rw [unchanged ar i fr s l,unchanged ar i fr t l]; exact h.inv l
      | jump z =>
        have hc := (control_jump_core i _ z ca).resolve_right
          (safe_core_ne_bra_uni _ _ _ i z hsafe)
        unfold jumpOK at hj
        rw [hc] at hj
        cases hf : findLabel staged z with
        | none => simp [hf] at hj
        | some b =>
          simp only [hf,Bool.and_eq_true] at hj
          exact ⟨⟨b,.running⟩,s,t,warpStep_jump hk ca hf,
            warpStep_jump hB cb (beq_iff_eq.mp hj.1),h.eq.shared,h.eq.global,transport h hj.2⟩
      | stop =>
        exact ⟨⟨a,.done⟩,s,t,warpStep_stop hk ca,warpStep_stop hB cb,
          h.eq.shared,h.eq.global,trivial⟩
      | sync =>
        exact ⟨⟨a,.waiting⟩,s,t,warpStep_sync hk ca,warpStep_sync hB cb,
          h.eq.shared,h.eq.global,f_keep hr,transport h hp⟩

def sim (ar : Arith) : FSim ar staged moeGemm1B where
  f := f
  R := Rel
  f_mono := f_mono
  f_zero := rfl
  R_mem := fun _ _ _ h => ⟨h.eq.shared, h.eq.global⟩
  R_stable := fun _ _ _ _ _ h => ⟨⟨h.eq.lane,rfl,rfl,h.eq.async,h.eq.params⟩,h.inv⟩
  init := fun _ => ⟨⟨fun _ => ⟨fun _ _ => rfl,fun _ _ => rfl,rfl,rfl,fun _ _ => rfl⟩,
    rfl,rfl,rfl,rfl⟩,fun _ => True.intro⟩
  step := by
    intro a s t h
    cases hs : special a with
    | false => exact regular ar h hs
    | true =>
      simp only [special,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact at219 ar s t h
      · exact at222 ar s t h
      · exact at223 ar s t h
      · exact at256 ar s t h
      · exact at260 ar s t h
      · exact at261 ar s t h
      · exact at262 ar s t h
      · exact at271 ar s t h
      · exact at272 ar s t h
      · exact at273 ar s t h
      · exact at274 ar s t h
      · exact at276 ar s t h
      · exact at277 ar s t h
      · exact at278 ar s t h
      · exact at279 ar s t h
      · exact at282 ar s t h
      · exact at283 ar s t h
      · exact at287 ar s t h
      · exact at288 ar s t h
      · exact at290 ar s t h
      · exact at292 ar s t h
      · exact at293 ar s t h
      · exact at294 ar s t h
end Offset
--- AGENT
