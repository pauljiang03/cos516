--- AGENT
import Agent.Moe2.Helper.Partial
set_option maxRecDepth 100000
set_option autoImplicit false
open Instr

/-- Proof intermediate only. The extra wait is an identity on this path.
The final packing pass deletes it together with both original redundant waits. -/
def merged := moeGemm2.set 296 (cp_async_wait_group 2)

namespace Merge

def small (a : Nat) := (153 ≤ a ∧ a ≤ 296) ∨ (358 ≤ a ∧ a ≤ 397)
instance (a : Nat) : Decidable (small a) := by unfold small; infer_instance
def Bound (a : Nat) (s : State) := small a → ∀ l, (s.async l).groups.length ≤ 2

def jumpOK (a : Nat) (i : Instr) : Bool :=
  match i.core with
  | .bra t | .bra_uni t => match findLabel moeGemm2 t with
    | none => true
    | some b => decide (small b → small a)
  | _ => true

def AC (a : Nat) (i : Instr) :=
  jumpOK a i && (decide (small (a+1) → small a ∧ i.noCommit = true) ||
    match i with | cp_async_wait_group 2 => true | _ => false)

theorem ac : allIdx AC 0 moeGemm2 = true := by decide +kernel

theorem boundNext {a : Nat} {s t : State} {p : Pos} {ar : Arith}
    (h : Bound a s) (hw : warpStep ar moeGemm2 a s = some (p,t)) :
    match p.status with
    | .running => Bound p.pc t
    | .waiting => Bound (a+1) s
    | .done => True := by
  obtain ⟨i,hk,hc⟩ := warpStep_cases hw
  have ha : AC a i = true := by simpa using allIdx_get moeGemm2 0 ac a i hk
  simp only [AC, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ha
  rcases hc with ⟨_,rfl,_⟩|⟨hs,rfl,_⟩|⟨l,b,hj,hf,rfl,rfl⟩|⟨_,rfl,rfl⟩
  · trivial
  · intro hb
    have hf := control_sync_isBar i _ hs
    rcases ha.2 with hm|hm
    · exact h (hm hb).1
    · split at hm
      · cases hf
      · cases hm
  · have ht := ha.1
    unfold jumpOK at ht
    rcases control_jump_core i _ _ hj with he | he <;>
      simp only [he,hf,decide_eq_true_eq] at ht
    all_goals exact fun hb => h (ht hb)
  · intro hb l
    rcases ha.2 with hm|hm
    · exact Nat.le_trans (groups_le ar i _ s l (hm hb).2) (h (hm hb).1 l)
    · split at hm
      · exact wait_le ar 2 s l
      · cases hm


theorem partialProgress (ar : Arith) (a : Nat) (s : State) (h : TA.Inv a s) :
    (a = 13 ∧ warpStep ar moeGemm2 a s = none) ∨
    ∃ p t, warpStep ar moeGemm2 a s = some (p,t) ∧
      match p.status with
      | .running => TA.Inv p.pc t ∧ TA.epoch p.pc t = TA.epoch a s ∧ TA.mu p.pc t < TA.mu a s
      | .waiting => TA.Inv (a+1) s ∧ TA.epoch (a+1) s = TA.epoch a s + 1 ∧ TA.mu (a+1) s < TA.mu a s
      | .done => 0 < TA.mu a s := by
  by_cases early : a < 13
  · right
    have chk : allIdx (fun b i => decide (13 ≤ b) || i.plain) 0 moeGemm2 = true := by decide +kernel
    have hi : a < moeGemm2.length := by rw [moeGemm2_length]; omega
    have hk : moeGemm2[a]? = some moeGemm2[a] := List.getElem?_eq_getElem (by rw [moeGemm2_length]; omega)
    have hp : moeGemm2[a].plain = true := by
      simpa [Nat.not_le_of_lt early] using allIdx_get moeGemm2 0 chk a _ hk
    refine ⟨⟨a+1,.running⟩,_,warpStep_next hk (control_plain _ _ hp),TA.Inv.early _ (by simp;omega),?_,?_⟩
    · rw [TA.epoch_lo _ (by simp;omega), TA.epoch_lo _ (by omega)]
    · rw [TA.mu_lo _ (by simp;omega),TA.mu_lo _ (by omega)]; simp; omega
  by_cases bad : a = 13 ∧ warpStep ar moeGemm2 a s = none
  · exact .inl bad
  right
  have hu : TA.U a s := by
    by_cases ha : a = 13
    · subst a
      have hag : agree (fun l => !(s.warp l).pred ⟨1⟩) ≠ none := by
        intro e
        apply bad
        refine ⟨rfl,?_⟩
        simp [warpStep,TA.k13,Instr.control,Instr.core,Instr.lanes,e]
      have un : ∀ l, (s.warp l).pred ⟨1⟩ = TA.P1 s := by
        unfold agree at hag
        split at hag
        · next hh =>
            intro l
            have eq := List.all_eq_true.1 hh l (List.mem_finRange l)
            have eq0 := List.all_eq_true.1 hh 0 (List.mem_finRange 0)
            simp_all only [TA.P1,Bool.not_eq_true']
        · split at hag
          · next hh =>
              intro l
              have eq := List.all_eq_true.1 hh l (List.mem_finRange l)
              have eq0 := List.all_eq_true.1 hh 0 (List.mem_finRange 0)
              simp_all only [TA.P1,Bool.not_not]
          · contradiction
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun _ => un⟩ <;> intros <;> omega
    · exact TA.U.late _ (by omega)
  obtain ⟨p,t,hw,h'⟩ := TA.good ar a s ⟨h,hu⟩
  refine ⟨p,t,hw,?_⟩
  cases hs : p.status <;> simp only [hs] at h' ⊢
  · exact ⟨h'.1.1,h'.2⟩
  · exact ⟨h'.1.1,h'.2⟩
  · exact h'

def T (ar : Arith) : PCert ar moeGemm2 where
  inv := fun a s => TA.Inv a s ∧ Bound a s
  epoch := TA.epoch
  mu := TA.mu
  inv_stable := fun _ _ _ _ h => ⟨⟨h.1.lt, h.1.f1, h.1.f2, h.1.f3, h.1.f4, h.1.f5, h.1.f6, h.1.f7,
    h.1.f8, h.1.f9, h.1.f10, h.1.f11, h.1.f12, h.1.f13, h.1.g13⟩,h.2⟩
  epoch_stable := fun _ _ _ _ => rfl
  mu_stable := fun _ _ _ _ => rfl
  init := fun s => ⟨TA.Inv.early _ (by omega), by intro h; unfold small at h; omega⟩
  epoch_init := (certA ar).epoch_init
  step := by
    intro a s h
    rcases partialProgress ar a s h.1 with hn|⟨p,t,hw,h'⟩
    · exact .inl hn
    right
    have hb := boundNext h.2 hw
    refine ⟨p,t,hw,?_⟩
    cases hs : p.status <;> simp only [hs] at hb h' ⊢
    · exact ⟨⟨h'.1,hb⟩,h'.2⟩
    · exact ⟨⟨h'.1,hb⟩,h'.2⟩
    · exact h'
  align := by
    intro a s a' s' h h' hp hs hs' he
    have h1 := TA.ep_bar h.1 (TA.bar_of_sync hs)
    have h2 := TA.ep_bar h'.1 (TA.bar_of_sync hs')
    rw [← hp] at h2
    omega
end Merge
