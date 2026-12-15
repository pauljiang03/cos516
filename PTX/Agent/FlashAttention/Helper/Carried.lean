import Agent.FlashAttention.Helper.Integer4
--- AGENT
namespace FA
open TA Instr
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
variable {c : Ctx} {a : Nat} {s : State}

theorem prev {j : Nat} {i : Instr} (hk : flashAttention[j]? = some i)
    (he : Edges.all (fun e => e.2 != j+1) = true) (r : Reach c (j+1) s) :
    ∃ t, Reach c j t ∧ s.warp = (step c.ar i t).warp := by
  generalize ha : j+1 = a at r
  induction r with
  | init => omega
  | @next k t u rt hu _ _ _ =>
    have := Nat.succ.inj ha
    subst k
    rw [hk] at hu
    cases hu
    exact ⟨t,rt,rfl⟩
  | jump _ hu hc hd _ _ =>
    have := List.all_eq_true.mp he _ (branch hu hc hd)
    simp [ha] at this
  | mem _ _ _ ih => exact ih ha

theorem no656 {i : Instr} (hk : flashAttention[a]? = some i)
    (hc : i.control s.warp = some .next ∨ i.control s.warp = some .sync) : a ≠ 656 := by
  rintro rfl
  rw [k656] at hk; cases hk
  simp [control_bra_uni] at hc

theorem cntinc (r : Reach c 658 s) :
    (cnt (step c.ar (add_s32 ⟨1379⟩ (.reg ⟨1379⟩) (.imm 1)) s)).toNat = (cnt s).toNat + 1 := by
  change (cnt s + 1).toNat = _
  have := r.inv.ltA (by decide) (by decide)
  have := Nit_lt s.params (zOf s)
  rw [BitVec.toNat_add]; simp; omega

def tick (u a j : Nat) :=
  if a ≤ 656 then 0 else if a ≤ 658 ∨ u < a then j+1 else j

theorem tick_next {i : Instr} (u : Nat) (hu : 900 ≤ u) (ha : a ≠ u)
    (r : Reach c a s) (hk : flashAttention[a]? = some i)
    (hc : i.control s.warp = some .next ∨ i.control s.warp = some .sync) :
    tick u (a+1) (cnt (step c.ar i s)).toNat = tick u a (cnt s).toNat := by
  have h := no656 hk hc
  by_cases ht : a = 658
  · subst a; rw [k658] at hk; cases hk; rw [cntinc r]
    unfold tick; (repeat' split) <;> omega
  by_cases hl : a < 656
  · simp [tick,show a+1 ≤ 656 by omega,show a ≤ 656 by omega]
  have hh : allIdx (fun a i => (a ≤ 656 || a == 658) || !i.wr32 ⟨1379⟩) 0 flashAttention = true := by decide +kernel
  have hw := allIdx_get _ _ hh _ _ hk
  simp [hl,ht,show ¬a ≤ 656 by omega] at hw
  have he : cnt (step c.ar i s) = cnt s := fr32 _ _ _ hw s 0
  rw [he]; unfold tick; (repeat' split) <;> omega

theorem tick_jump {d j : Nat} (u : Nat) (hu : 900 ≤ u ∧ u < 1649)
    (hd : d ≤ 1863) (he : (a,d) ∈ Edges) (hz : a = 656 → j = 0) : tick u d j = tick u a j := by
  simp [Edges] at he
  rcases he with h|h|h|h|h|h <;> unfold tick <;> (repeat' split) <;> omega

def phase (v : BitVec 32) : Nat → BitVec 32
  | 0 => v
  | j+1 => b (j%2)
def toggle (x : BitVec 32) := if (1 : BitVec 32).slt (x+1) then (0 : BitVec 32) else x+1
theorem toggle_phase (v : BitVec 32) (hv : v = 1 ∨ v = 4294967295) (j : Nat) :
    toggle (phase v j) = phase v (j+1) := by
  cases j with
  | zero => rcases hv with rfl|rfl <;> decide
  | succ j =>
    simp only [phase]
    rcases (show (j%2 = 0 ∧ (j+1)%2 = 1) ∨ (j%2 = 1 ∧ (j+1)%2 = 0) by omega) with ⟨h,g⟩|⟨h,g⟩ <;>
      rw [h,g] <;> decide

theorem cycle_reg (init u : Nat) (reg : Reg32) (v : BitVec 32)
    (hi : 0 < init ∧ init < 656) (hu : 900 ≤ u ∧ u < 1649)
    (hv : v = 1 ∨ v = 4294967295)
    (hw : allIdx (fun a i => (a == init || a == u) || !i.wr32 reg) 0 flashAttention = true)
    (start : ∀ i t, flashAttention[init]? = some i → ∀ l, ((step c.ar i t).warp l).r32 reg = v)
    (upd : ∀ i t, flashAttention[u]? = some i → Reach c u t →
      ∀ l, ((step c.ar i t).warp l).r32 reg = toggle ((t.warp l).r32 reg))
    (r : Reach c a s) (ha : init < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 reg = phase v (tick u a (cnt s).toNat) := by
  induction r with
  | init => omega
  | @next j t i rt hk hc _ ih =>
    by_cases hj : j = init
    · subst j; rw [start _ _ hk l]; simp [tick,show init+1 ≤ 656 by omega,phase]
    have hf := ih (by omega)
    by_cases hj' : j = u
    · subst j
      rw [upd _ _ hk rt l,hf,toggle_phase _ hv]
      have hn : allIdx (fun a i => (a ≤ 658 || !i.wr32 ⟨1379⟩)) 0 flashAttention = true := by decide +kernel
      have hc' := allIdx_get _ _ hn _ _ hk
      simp [show ¬u ≤ 658 by omega] at hc'
      have he : cnt (step c.ar i t) = cnt t := fr32 _ _ _ hc' t 0
      rw [he]; congr 1; unfold tick; (repeat' split) <;> omega
    have hh := allIdx_get _ _ hw _ _ hk
    simp [hj,hj'] at hh
    rw [fr32 _ _ _ hh,tick_next u hu.1 hj' rt hk hc];exact hf
  | @jump j d t i lbl rt hk hc hd _ ih =>
    have he := branch hk hc hd
    rw [tick_jump u hu ha.2 he (by intro e; subst j; unfold cnt; rw [rt.inv.i1379 (by decide) (by decide) 0];rfl)]
    apply ih
    simp [Edges] at he
    omega
  | mem _ _ _ ih => exact ih ha
-- Updates
theorem k574 : flashAttention[574]? = some (mov_b32 ⟨1360⟩ 4294967295) := rfl
theorem k902 : flashAttention[902]? = some (add_s32 ⟨858⟩ (.reg ⟨1360⟩) 1) := rfl
theorem k903 : flashAttention[903]? = some (setp_gt_s32 ⟨8⟩ (.reg ⟨858⟩) 1) := rfl
theorem k904 : flashAttention[904]? = some (selp_b32 ⟨1360⟩ 0 (.reg ⟨858⟩) ⟨8⟩) := rfl
theorem r904 (r : Reach c a s) (h : 904 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨1360⟩ = u904 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  have hh : (s.warp l).r32 ⟨1360⟩ = phase 4294967295 (tick 904 a (cnt s).toNat) := by
    refine cycle_reg 574 904 _ _ (by decide) (by decide) (by decide) (by decide +kernel) ?_ ?_ r (by omega) l
    · intro i t hk l; rw [k574] at hk; cases hk; rfl
    · intro i t hk rt l
      rw [k904] at hk; cases hk
      obtain ⟨t',rt',ht⟩ := prev k903 (by decide) rt
      obtain ⟨t'',_,ht'⟩ := prev k902 (by decide) rt'
      rw [ht]; simp only [step,stepActive,onActive,ite_true,setPred_pred,setPred_r32,ite_eq_left rfl,Src.read,ht,ht']
      rfl
  rw [hh,show tick 904 a (cnt s).toNat = (cnt s).toNat + 1 by unfold tick; (repeat' split) <;> omega];rfl
theorem k573 : flashAttention[573]? = some (mov_b32 ⟨1361⟩ 1) := rfl
theorem k1564 : flashAttention[1564]? = some (add_s32 ⟨1185⟩ (.reg ⟨1361⟩) 1) := rfl
theorem k1565 : flashAttention[1565]? = some (setp_gt_s32 ⟨9⟩ (.reg ⟨1185⟩) 1) := rfl
theorem k1566 : flashAttention[1566]? = some (selp_b32 ⟨1361⟩ 0 (.reg ⟨1185⟩) ⟨9⟩) := rfl
theorem r1566 (r : Reach c a s) (h : 1566 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨1361⟩ = u1566 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  have hh : (s.warp l).r32 ⟨1361⟩ = phase 1 (tick 1566 a (cnt s).toNat) := by
    refine cycle_reg 573 1566 _ _ (by decide) (by decide) (by decide) (by decide +kernel) ?_ ?_ r (by omega) l
    · intro i t hk l; rw [k573] at hk; cases hk; rfl
    · intro i t hk rt l
      rw [k1566] at hk; cases hk
      obtain ⟨t',rt',ht⟩ := prev k1565 (by decide) rt
      obtain ⟨t'',_,ht'⟩ := prev k1564 (by decide) rt'
      rw [ht]; simp only [step,stepActive,onActive,ite_true,setPred_pred,setPred_r32,ite_eq_left rfl,Src.read,ht,ht']
      rfl
  rw [hh,show tick 1566 a (cnt s).toNat = (cnt s).toNat + 1 by unfold tick; (repeat' split) <;> omega];rfl

theorem r1569 (r : Reach c a s) (h : 1569 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨89⟩ = u1569 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat := by
  rw [r.inv.hC h.1 h.2 l,r.env.1];rfl

theorem r900 (r : Reach c a s) (h : 900 ≤ a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨1380⟩ = u900 c.p c.x c.y c.z (tid c.w l) 0 := by
  suffices ∀ {j t}, Reach c j t → 656 < j → j ≤ 1863 →
      (658 < j → j ≤ 674 → 0 < (cnt t).toNat) →
      (t.warp l).r32 ⟨1380⟩ = u900 c.p c.x c.y c.z (tid c.w l) 0 from
    this r (by omega) h.2 (by intros; omega)
  intro j t rt
  induction rt with
  | init => intros; omega
  | @next j t i rt hk hc hn ih =>
    intro h1 h2 h3
    have := no656 hk hc
    by_cases hj : j = 674
    · subst j; exact r674 (.next rt hk hc hn) (by decide) l
    have hf : allIdx (fun a i => (a ≤ 656 || a == 674) || !i.wr32 ⟨1380⟩) 0 flashAttention = true := by decide +kernel
    have hw := allIdx_get _ _ hf _ _ hk
    simp [hj, show ¬j ≤ 656 by omega] at hw
    rw [fr32 _ _ _ hw]
    apply ih (by omega) (by omega)
    intro hh hh'
    have hf' : allIdx (fun a i => (a ≤ 658 || !i.wr32 ⟨1379⟩)) 0 flashAttention = true := by decide +kernel
    have hw' := allIdx_get _ _ hf' _ _ hk
    simp [show ¬j ≤ 658 by omega] at hw'
    have he : cnt (step c.ar i t) = cnt t := fr32 _ _ _ hw' t 0
    rw [he] at h3; exact h3 (by omega) (by omega)
  | @jump j d t i lbl rt hk hc hd _ ih =>
    intro h1 h2 h3
    have he := branch hk hc hd
    simp [Edges] at he
    by_cases hz : j = 656
    · subst j
      have h0 : cnt t = 0 := rt.inv.i1379 (by decide) (by decide) 0
      have := h3 (by omega) (by omega)
      simp [h0] at this
    apply ih (by omega) (by omega)
    intro h4 h5
    by_cases he' : j = 673
    · subst j
      apply Nat.pos_of_ne_zero; intro hu
      rw [k673] at hk; cases hk
      rw [control_guard_bra _ _ _ _ (rt.inv.q6 (by decide) (by decide))] at hc
      simp [show (cnt t).toNat = 0 by omega,xS] at hc
    exact h3 (by omega) (by omega)
  | mem _ _ _ ih => exact ih
end FA
--- AGENT
