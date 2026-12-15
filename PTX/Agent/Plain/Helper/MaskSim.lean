--- AGENT
import Agent.Plain.Helper.Stages
import Agent.Plain.Helper.RaceWireB

/-! Use only the register part of the lane abstraction. The proof has no
launch assumption, no restrictions on special registers, and no requirements
on the contents of memory or the asynchronous queues. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
namespace CopyMask
open Instr RaceLib EvB WB

theorem counters (P : Params) (x : ALane) (j : Nat) :
    (WB.top P x j).regs.r32 ⟨335⟩ = M.c335 j ∧
    (WB.top P x j).regs.r32 ⟨298⟩ = M.c298 P j := by
  induction j with
  | zero =>
    change (runSeg P K 0 LOOP x).regs.r32 ⟨335⟩ = _ ∧
      (runSeg P K 0 LOOP x).regs.r32 ⟨298⟩ = _
    rw [p_r335 P x LOOP (by decide) (by decide),p_r298 P x LOOP (by decide) (by decide)]
    exact ⟨M.z335,M.z298 P⟩
  | succ j ih =>
    change (runSeg P K LOOP BODY (WB.top P x j)).regs.r32 ⟨335⟩ = _ ∧
      (runSeg P K LOOP BODY (WB.top P x j)).regs.r32 ⟨298⟩ = _
    rw [l_r335 P x.regs _ (top_inv P x j) BODY (by decide) (by decide),
        l_r298 P x.regs _ (top_inv P x j) BODY (by decide) (by decide),ih.1,ih.2]
    exact ⟨M.n335 j,M.n298 P j⟩

def Inv (a : Nat) (s : State) : Prop :=
  a ≤ 399 → ∃ j : Nat, (a < 314 → j = 0) ∧
    (250 ≤ a → V.p1 s.params = false ∧ j < M.nit s.params) ∧
    ∀ l, ∃ x : ALane, LSim D (s.warp l) (WB.st s.params x j a).regs

theorem init (s : State) : Inv 0 s := by
  intro _
  refine ⟨0,fun _ => rfl,by omega,fun l => ⟨⟨s.warp l,[],[]⟩,?_⟩⟩
  exact ⟨fun _ _ => rfl,rfl,rfl,rfl⟩

theorem entry {a : Nat} {s : State} {i : Instr} {j : Nat}
    (hk : K[a]? = some i) (hc : i.control s.warp = some Control.next)
    (hz : a < 314 → j = 0) (hl : 250 ≤ a → V.p1 s.params = false ∧ j < M.nit s.params)
    (hw : ∀ l, ∃ x : ALane, LSim D (s.warp l) (WB.st s.params x j a).regs)
    (ha : 250 ≤ a+1) : V.p1 s.params = false ∧ j < M.nit s.params := by
  by_cases h : a = 249
  · subst a
    cases (k249.symm.trans hk)
    obtain ⟨x,hx⟩ := hw 0
    have hp := RaceLib.control_bra_next _ _ _ hc 0
    rw [hx.pred,stP s.params x j 249 (by decide),p_p1 _ _ _ (by decide) (by decide)] at hp
    exact ⟨hp, by rw [hz (by decide)]; exact (bounds hp).2.2.1⟩
  · exact hl (by omega)

theorem advance {ar : Arith} {a : Nat} {s t : State} {p : Pos}
    (h : Inv a s) (hw : warpStep ar K a s = some (p,t)) :
    match p.status with
    | .running => Inv p.pc t
    | .waiting => Inv (a+1) t
    | .done => True := by
  obtain ⟨i,hk,hc⟩ := _root_.warpStep_cases hw
  rcases hc with ⟨_,rfl,rfl⟩|⟨hs,rfl,ht⟩|⟨b,c,hj,hf,rfl,ht⟩|⟨hn,rfl,rfl⟩
  · trivial
  · subst t
    change Inv (a+1) s
    intro ha
    obtain ⟨j,hz,hl,hw⟩ := h (by omega)
    have hb : RaceLib.isBar i = true := by
      have : Instr.isBar i = true := control_sync_isBar i _ hs
      exact this
    have bs := bars_bar a i hk hb
    refine ⟨j,fun _ => hz (by omega),fun _ => hl (by omega),fun l => ?_⟩
    obtain ⟨x,hx⟩ := hw l
    refine ⟨x,?_⟩
    unfold WB.st
    rw [PL.stf_succ K LOOP BODY _ _ _ _ i hk hz, PL.lstep_bar _ _ _ hb]
    exact hx
  · subst t
    change Inv c s
    intro ha
    rcases bras_bra a i hk (RaceLib.control_jump _ _ _ hj).1 with hpc|hpc
    · subst a
      cases (k249.symm.trans hk)
      obtain ⟨_,rfl⟩ := RaceLib.control_bra_jump _ _ _ _ hj 0
      rw [show findLabel K ⟨4⟩ = some 432 by decide +kernel] at hf
      cases hf
      omega
    · subst a
      cases (k399.symm.trans hk)
      obtain ⟨hp,rfl⟩ := RaceLib.control_bra_jump _ _ _ _ hj 0
      rw [show findLabel K ⟨2⟩ = some 314 by decide +kernel] at hf
      cases hf
      obtain ⟨j,_,hl,hw⟩ := h (by decide)
      obtain ⟨hP,hj⟩ := hl (by decide)
      obtain ⟨x,hx⟩ := hw 0
      rw [hx.pred,stL s.params x j 399 85 rfl,
          l_p25 _ _ _ (top_inv s.params x j) 85 (by decide) (by decide),
          (counters s.params x j).1] at hp
      have hne : j+1 ≠ M.nit s.params := by
        intro he
        change (V.r10 s.params != V.Lr335 (M.c335 j)) = true at hp
        rw [M.n335,bne_iff_ne] at hp
        apply hp
        apply BitVec.eq_of_toNat_eq
        have := (bounds hP).2.2.2
        rw [size _ hP,M.c335v (j+1) (by omega),he]
      refine ⟨j+1,by omega,fun _ => ⟨hP,by omega⟩,fun l => ?_⟩
      obtain ⟨y,hy⟩ := hw l
      refine ⟨y,?_⟩
      unfold WB.st
      rw [PL.stf_back K LOOP BODY _ y j 399 85 _ rfl rfl k399 (fun _ => rfl)]
      exact hy
  · change Inv (a+1) (step ar i s)
    intro ha
    obtain ⟨j,hz,hl,hw⟩ := h (by omega)
    rw [_root_.step_params]
    refine ⟨j,fun _ => hz (by omega),entry hk hn hz hl hw,fun l => ?_⟩
    obtain ⟨x,hx⟩ := hw l
    refine ⟨x,?_⟩
    unfold WB.st
    rw [PL.stf_succ K LOOP BODY _ _ _ _ i hk hz, lstep_regs]
    exact sim_step_lane ar D i (okK a i hk) s l _ hx

theorem same {ar : Arith} {a : Nat} {s t : State} {p : Pos}
    (h : Inv a s) (hw : warpStep ar Ring.wideMasked a s = some (p,t)) :
    warpStep ar K a s = some (p,t) := by
  by_cases ha : a = 347
  · subst a
    let old := selp_b32 ⟨175⟩ (.reg ⟨205⟩) 0 ⟨18⟩
    let new := mov_b32 ⟨175⟩ (.reg ⟨205⟩)
    have he : (step ar old s).warp = (step ar new s).warp := by
      funext l
      obtain ⟨j,_,hl,hw⟩ := h (by decide)
      obtain ⟨hp,hj⟩ := hl (by decide)
      obtain ⟨x,hx⟩ := hw l
      have hy := top_inv s.params x j
      have hc := counters s.params x j
      change (s.warp l).set32 ⟨175⟩ (if (s.warp l).pred ⟨18⟩ then (s.warp l).r32 ⟨205⟩ else 0) =
        (s.warp l).set32 ⟨175⟩ ((s.warp l).r32 ⟨205⟩)
      rw [hx.pred,hx.r32 ⟨205⟩ (by decide),stL s.params x j 347 33 rfl,
          l_p18 _ _ _ hy 33 (by decide) (by decide),l_r205 _ _ _ hy 33 (by decide) (by decide),hc.1,hc.2]
      exact congrArg ((s.warp l).set32 ⟨175⟩) (maskA s.params hp (x.regs.special .tidX) j hj)
    have eq : step ar old s = step ar new s := congrArg (fun w => {s with warp := w}) he
    rw [warpStep_next (show Ring.wideMasked[347]? = some old from rfl)
      (control_plain _ _ rfl),eq] at hw
    rw [warpStep_next k347 (control_plain _ _ rfl)]
    exact hw
  by_cases ha : a = 357
  · subst a
    let old := selp_b32 ⟨178⟩ (.reg ⟨207⟩) 0 ⟨18⟩
    let new := mov_b32 ⟨178⟩ (.reg ⟨207⟩)
    have he : (step ar old s).warp = (step ar new s).warp := by
      funext l
      obtain ⟨j,_,hl,hw⟩ := h (by decide)
      obtain ⟨hp,hj⟩ := hl (by decide)
      obtain ⟨x,hx⟩ := hw l
      have hy := top_inv s.params x j
      have hc := counters s.params x j
      change (s.warp l).set32 ⟨178⟩ (if (s.warp l).pred ⟨18⟩ then (s.warp l).r32 ⟨207⟩ else 0) =
        (s.warp l).set32 ⟨178⟩ ((s.warp l).r32 ⟨207⟩)
      rw [hx.pred,hx.r32 ⟨207⟩ (by decide),stL s.params x j 357 43 rfl,
          l_p18 _ _ _ hy 43 (by decide) (by decide),l_r207 _ _ _ hy 43 (by decide) (by decide),hc.1,hc.2]
      exact congrArg ((s.warp l).set32 ⟨178⟩) (maskB s.params hp (x.regs.special .tidX) j hj)
    have eq : step ar old s = step ar new s := congrArg (fun w => {s with warp := w}) he
    rw [warpStep_next (show Ring.wideMasked[357]? = some old from rfl)
      (control_plain _ _ rfl),eq] at hw
    rw [warpStep_next k357 (control_plain _ _ rfl)]
    exact hw
  by_cases ha : a = 363
  · subst a
    let old := selp_b32 ⟨181⟩ (.reg ⟨208⟩) 0 ⟨18⟩
    let new := mov_b32 ⟨181⟩ (.reg ⟨208⟩)
    have he : (step ar old s).warp = (step ar new s).warp := by
      funext l
      obtain ⟨j,_,hl,hw⟩ := h (by decide)
      obtain ⟨hp,hj⟩ := hl (by decide)
      obtain ⟨x,hx⟩ := hw l
      have hy := top_inv s.params x j
      have hc := counters s.params x j
      change (s.warp l).set32 ⟨181⟩ (if (s.warp l).pred ⟨18⟩ then (s.warp l).r32 ⟨208⟩ else 0) =
        (s.warp l).set32 ⟨181⟩ ((s.warp l).r32 ⟨208⟩)
      rw [hx.pred,hx.r32 ⟨208⟩ (by decide),stL s.params x j 363 49 rfl,
          l_p18 _ _ _ hy 49 (by decide) (by decide),l_r208 _ _ _ hy 49 (by decide) (by decide),hc.1,hc.2]
      exact congrArg ((s.warp l).set32 ⟨181⟩) (maskC s.params hp (x.regs.special .tidX) j hj)
    have eq : step ar old s = step ar new s := congrArg (fun w => {s with warp := w}) he
    rw [warpStep_next (show Ring.wideMasked[363]? = some old from rfl)
      (control_plain _ _ rfl),eq] at hw
    rw [warpStep_next k363 (control_plain _ _ rfl)]
    exact hw

  obtain ⟨i,hk,hc⟩ := _root_.warpStep_cases hw
  have hb : K[a]? = some i := by
    unfold Ring.wideMasked at hk
    rw [List.getElem?_set_ne (by omega),List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)] at hk
    exact hk
  rcases hc with ⟨hs,rfl,rfl⟩|⟨hs,rfl,ht⟩|⟨b,c,hj,hf,rfl,ht⟩|⟨hn,rfl,rfl⟩
  · exact warpStep_stop hb hs
  · subst t; exact warpStep_sync hb hs
  · subst t
    apply warpStep_jump hb hj
    rcases bras_bra a i hb (RaceLib.control_jump _ _ _ hj).1 with hpc|hpc
    · subst a
      cases (k249.symm.trans hb)
      obtain ⟨_,rfl⟩ := RaceLib.control_bra_jump _ _ _ _ hj 0
      rw [show findLabel Ring.wideMasked ⟨4⟩ = some 432 by decide +kernel] at hf
      cases hf
      decide +kernel
    · subst a
      cases (k399.symm.trans hb)
      obtain ⟨_,rfl⟩ := RaceLib.control_bra_jump _ _ _ _ hj 0
      rw [show findLabel Ring.wideMasked ⟨2⟩ = some 314 by decide +kernel] at hf
      cases hf
      decide +kernel
  · exact warpStep_next hb hn

def simulation (ar : Arith) : FSim ar Ring.wideMasked plainGemmB where
  f := id
  R := fun a s t => s = t ∧ Inv a s
  f_mono := fun _ _ h => h
  f_zero := rfl
  R_mem := by rintro a s t ⟨rfl,h⟩; exact ⟨rfl,rfl⟩
  R_stable := by rintro a s t sh gl ⟨rfl,h⟩; exact ⟨rfl,h⟩
  init := fun s => ⟨rfl,init s⟩
  step := by
    rintro a s _ p t ⟨rfl,h⟩ hw
    have he := same h hw
    have hi := advance h he
    right
    refine ⟨t,he,rfl,rfl,?_⟩
    cases p with
    | mk b status =>
      cases status
      · exact ⟨rfl,hi⟩
      · exact ⟨rfl,rfl,hi⟩
      · trivial
end CopyMask
--- AGENT
