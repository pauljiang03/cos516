--- AGENT
import Agent.Plain.Helper.Termination
set_option maxRecDepth 100000
set_option autoImplicit false
open Instr

/-- Proof intermediate only. The extra wait is an identity on this path.
The final packing pass deletes it together with both original redundant waits. -/
def merged := plainGemm.set 336 (cp_async_wait_group 6)

namespace Merge

def small (a : Nat) := (193 ≤ a ∧ a ≤ 336) ∨ (411 ≤ a ∧ a ≤ 450)
instance (a : Nat) : Decidable (small a) := by unfold small; infer_instance
def Bound (a : Nat) (s : State) := small a → ∀ l, (s.async l).groups.length ≤ 6

def jumpOK (a : Nat) (i : Instr) : Bool :=
  match i.core with
  | .bra t | .bra_uni t => match findLabel plainGemm t with
    | none => true
    | some b => decide (small b → small a)
  | _ => true

def AC (a : Nat) (i : Instr) :=
  jumpOK a i && (decide (small (a+1) → small a ∧ i.noCommit = true) ||
    match i with | cp_async_wait_group 6 => true | _ => false)

theorem ac : allIdx AC 0 plainGemm = true := by decide +kernel

theorem boundNext {a : Nat} {s t : State} {p : Pos} {ar : Arith}
    (h : Bound a s) (hw : warpStep ar plainGemm a s = some (p,t)) :
    match p.status with
    | .running => Bound p.pc t
    | .waiting => Bound (a+1) s
    | .done => True := by
  obtain ⟨i,hk,hc⟩ := warpStep_cases hw
  have ha : AC a i = true := by simpa using allIdx_get plainGemm 0 ac a i hk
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
      · exact wait_le ar 6 s l
      · cases hm

def T (ar : Arith) : TCert ar plainGemm where
  inv := fun a s => TA.Inv a s ∧ Bound a s
  epoch := TA.epoch
  mu := TA.mu
  inv_stable := fun a s sh gl h => ⟨(certA ar).inv_stable a s sh gl h.1,h.2⟩
  epoch_stable := fun _ _ _ _ => rfl
  mu_stable := fun _ _ _ _ => rfl
  init := fun s => ⟨(certA ar).init s, by intro h; unfold small at h; omega⟩
  epoch_init := (certA ar).epoch_init
  step := by
    intro a s h
    obtain ⟨p,t,hw,h'⟩ := (certA ar).step a s h.1
    have hb := boundNext h.2 hw
    refine ⟨p,t,hw,?_⟩
    cases hs : p.status <;> simp only [hs] at hb h' ⊢
    · exact ⟨⟨h'.1,hb⟩,h'.2⟩
    · exact ⟨⟨h'.1,hb⟩,h'.2⟩
    · exact h'
  align := fun _ _ _ _ h h' => TA.align _ _ _ _ h.1 h'.1
end Merge
--- AGENT
