--- AGENT
import Agent.Moe2.Helper.Simulation

/-!
The last pass fuses the two stage counters. Predicates 10, 11, 13
and the old counter temporaries are private to the removed calculation.
The finite relation below tracks just the registers live between its
steps. The first iteration has an exceptional read counter (-1).
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
open Instr
namespace Parity
open OPT (packed)
def deadP (p : PredReg) : Bool := [10,11,13].contains p.id
def deadR (r : Reg32) : Bool := [168,171,177,178,179,299].contains r.id
abbrev Agree := LaneEq deadP (fun _ => false) deadR
abbrev Same := StEq deadP (fun _ => false) deadR

theorem skipPred {s t : LaneState} (h : Agree s t) {p : PredReg}
    (v : Bool) (hd : deadP p = true) : Agree (s.setPred p v) t := by
  refine ⟨h.r16,h.r32,h.r64,h.special,fun q hq => ?_⟩
  rw [setPred_pred,ite_eq_right (by intro e; rw [e,hd] at hq; cases hq)]
  exact h.pred q hq

def rem (a : Nat) : Bool := [228, 232, 233, 234, 249, 250, 272, 273, 274, 275].contains a
def rep (a : Nat) (i : Instr) : Instr :=
  if a = 251 then xor_b32 ⟨300⟩ (.reg ⟨300⟩) 1
  else if a = 276 then xor_b32 ⟨180⟩ (.reg ⟨172⟩) 4096
  else i

def optFrom : Nat → List Instr → List Instr
  | _, [] => []
  | a, i :: is => if rem a then optFrom (a + 1) is else rep a i :: optFrom (a + 1) is

def fFrom (a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (if rem a then 0 else 1) + fFrom (a + 1) k

def f (a : Nat) : Nat := fFrom 0 a

def staged := optFrom 0 packed

theorem B_eq : staged = optFrom 0 packed := by rfl

theorem fFrom_succ (k : Nat) : ∀ a, fFrom a (k + 1) = fFrom a k + (if rem (a + k) then 0 else 1) := by
  induction k with
  | zero => intro a; simp [fFrom]
  | succ k ih =>
    intro a
    have e1 : fFrom a (k + 1 + 1) = (if rem a then 0 else 1) + fFrom (a + 1) (k + 1) := rfl
    have e2 : fFrom a (k + 1) = (if rem a then 0 else 1) + fFrom (a + 1) k := rfl
    rw [e1, e2, ih (a + 1), show a + 1 + k = a + (k + 1) by omega]
    omega

theorem f_succ (a : Nat) : f (a + 1) = f a + (if rem a then 0 else 1) := by
  have := fFrom_succ a 0
  simpa [f] using this

theorem f_mono (a b : Nat) (h : a ≤ b) : f a ≤ f b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ b ih =>
    by_cases hb : a = b + 1
    · subst hb; exact Nat.le_refl _
    · have := ih (by omega)
      rw [f_succ]; omega

theorem optFrom_get : ∀ (l : List Instr) (a k : Nat) (i : Instr), l[k]? = some i →
    rem (a + k) = false → (optFrom a l)[fFrom a k]? = some (rep (a + k) i) := by
  intro l
  induction l with
  | nil => intro a k i h; simp at h
  | cons x xs ih =>
    intro a k i h hr
    cases k with
    | zero =>
      simp at h; subst h
      simp only [Nat.add_zero] at hr
      simp [optFrom, fFrom, hr]
    | succ k =>
      simp at h
      have hr' : rem (a + 1 + k) = false := by rw [← hr]; congr 1; omega
      have := ih (a + 1) k i h hr'
      rw [show a + 1 + k = a + (k + 1) by omega] at this
      cases hra : rem a with
      | true => simp [optFrom, fFrom, hra, this]
      | false =>
        simp only [optFrom, fFrom, hra, Bool.false_eq_true, ite_false]
        rw [Nat.add_comm 1, List.getElem?_cons_succ]; exact this

theorem B_get {a : Nat} {i : Instr} (h : packed[a]? = some i) (hr : rem a = false) :
    staged[f a]? = some (rep a i) := by
  have := optFrom_get packed 0 a i h (by simpa using hr)
  rw [B_eq]
  simpa [f] using this


theorem f_keep {a : Nat} (h : rem a = false) : f (a + 1) = f a + 1 := by
  rw [f_succ, h]; rfl

theorem f_drop {a : Nat} (h : rem a = true) : f (a + 1) = f a := by
  rw [f_succ, h]; rfl


def phase (a : Nat) : Nat :=
  if a ≤ 227 then 0 else
  if a ≤ 228 then 1 else
  if a ≤ 232 then 2 else
  if a ≤ 233 then 3 else
  if a ≤ 234 then 4 else
  if a ≤ 249 then 5 else
  if a ≤ 250 then 6 else
  if a ≤ 251 then 7 else
  if a ≤ 253 then 8 else
  if a ≤ 272 then 9 else
  if a ≤ 273 then 10 else
  if a ≤ 274 then 11 else
  if a ≤ 275 then 12 else
  if a ≤ 276 then 13 else
  if a ≤ 302 then 2 else 0
structure Snapshot where
  v299 : BitVec 32
  v300 : BitVec 32
  v168 : BitVec 32
  v171 : BitVec 32
  v172 : BitVec 32
  v177 : BitVec 32
  v178 : BitVec 32
  v179 : BitVec 32
  v10 : Bool
  v11 : Bool
  v13 : Bool
def snap (s : LaneState) : Snapshot :=
  ⟨s.r32 ⟨299⟩, s.r32 ⟨300⟩, s.r32 ⟨168⟩, s.r32 ⟨171⟩, s.r32 ⟨172⟩, s.r32 ⟨177⟩, s.r32 ⟨178⟩, s.r32 ⟨179⟩, s.pred ⟨10⟩, s.pred ⟨11⟩, s.pred ⟨13⟩⟩
def frame (i : Instr) : Bool :=
  (!i.wr32 ⟨299⟩) &&
  (!i.wr32 ⟨300⟩) &&
  (!i.wr32 ⟨168⟩) &&
  (!i.wr32 ⟨171⟩) &&
  (!i.wr32 ⟨172⟩) &&
  (!i.wr32 ⟨177⟩) &&
  (!i.wr32 ⟨178⟩) &&
  (!i.wr32 ⟨179⟩) &&
  (!i.wrP ⟨10⟩) &&
  (!i.wrP ⟨11⟩) &&
  (!i.wrP ⟨13⟩)
theorem unchanged (ar : Arith) (i : Instr) (h : frame i = true) (s : State) (l : Fin 32) :
    snap ((step ar i s).warp l) = snap (s.warp l) := by
  simp only [frame, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h299,h300⟩, h168⟩, h171⟩, h172⟩, h177⟩, h178⟩, h179⟩, h10⟩, h11⟩, h13⟩ := h
  unfold snap
  rw [fr32 ar i _ h299,
      fr32 ar i _ h300,
      fr32 ar i _ h168,
      fr32 ar i _ h171,
      fr32 ar i _ h172,
      fr32 ar i _ h177,
      fr32 ar i _ h178,
      fr32 ar i _ h179,
      frP ar i _ h10,
      frP ar i _ h11,
      frP ar i _ h13]
def live (s : Snapshot) : Nat → Prop
  | 0 => True
  | 1 => (s.v300 = 1)
  | 2 => (s.v299 = 4294967295 ∧ s.v300 = 1) ∨
      (s.v299 = 0 ∧ s.v300 = 0) ∨
      (s.v299 = 1 ∧ s.v300 = 1)
  | 3 => (s.v299 = 4294967295 ∧ s.v300 = 1 ∧ s.v168 = 0) ∨
      (s.v299 = 0 ∧ s.v300 = 0 ∧ s.v168 = 1) ∨
      (s.v299 = 1 ∧ s.v300 = 1 ∧ s.v168 = 2)
  | 4 => (s.v299 = 4294967295 ∧ s.v300 = 1 ∧ s.v168 = 0 ∧ s.v10 = false) ∨
      (s.v299 = 0 ∧ s.v300 = 0 ∧ s.v168 = 1 ∧ s.v10 = false) ∨
      (s.v299 = 1 ∧ s.v300 = 1 ∧ s.v168 = 2 ∧ s.v10 = true)
  | 5 => (s.v299 = 0 ∧ s.v300 = 1) ∨
      (s.v299 = 1 ∧ s.v300 = 0)
  | 6 => (s.v299 = 0 ∧ s.v300 = 1 ∧ s.v171 = 2) ∨
      (s.v299 = 1 ∧ s.v300 = 0 ∧ s.v171 = 1)
  | 7 => (s.v299 = 0 ∧ s.v300 = 1 ∧ s.v171 = 2 ∧ s.v11 = true) ∨
      (s.v299 = 1 ∧ s.v300 = 0 ∧ s.v171 = 1 ∧ s.v11 = false)
  | 8 => (s.v299 = 0 ∧ s.v300 = 0) ∨
      (s.v299 = 1 ∧ s.v300 = 1)
  | 9 => (s.v299 = 0 ∧ s.v300 = 0 ∧ s.v172 = 0) ∨
      (s.v299 = 1 ∧ s.v300 = 1 ∧ s.v172 = 4096)
  | 10 => (s.v299 = 0 ∧ s.v300 = 0 ∧ s.v172 = 0 ∧ s.v177 = 1) ∨
      (s.v299 = 1 ∧ s.v300 = 1 ∧ s.v172 = 4096 ∧ s.v177 = 2)
  | 11 => (s.v299 = 0 ∧ s.v300 = 0 ∧ s.v172 = 0 ∧ s.v177 = 1 ∧ s.v13 = false) ∨
      (s.v299 = 1 ∧ s.v300 = 1 ∧ s.v172 = 4096 ∧ s.v177 = 2 ∧ s.v13 = true)
  | 12 => (s.v299 = 0 ∧ s.v300 = 0 ∧ s.v172 = 0 ∧ s.v13 = false ∧ s.v178 = 2048) ∨
      (s.v299 = 1 ∧ s.v300 = 1 ∧ s.v172 = 4096 ∧ s.v13 = true ∧ s.v178 = 4096)
  | 13 => (s.v299 = 0 ∧ s.v300 = 0 ∧ s.v172 = 0 ∧ s.v179 = 2048) ∨
      (s.v299 = 1 ∧ s.v300 = 1 ∧ s.v172 = 4096 ∧ s.v179 = 0)
  | _ => False

structure Rel (a : Nat) (s t : State) : Prop where
  eq : Same s t
  inv : ∀ l, live (snap (s.warp l)) (phase a)

theorem transport {a b : Nat} {s t : State} (h : Rel a s t)
    (hp : (phase b == 0 || phase b == phase a) = true) : Rel b s t := by
  refine ⟨h.eq, fun l => ?_⟩
  simp only [Bool.or_eq_true,beq_iff_eq] at hp
  rcases hp with e|e
  · rw [e]; trivial
  · rw [e]; exact h.inv l

end Parity
--- AGENT
