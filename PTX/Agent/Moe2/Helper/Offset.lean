--- AGENT
import Agent.Moe2.Helper.ParitySim

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
open Instr
namespace Offset
open Parity (staged)

/-! Simulate the byte-offset pipeline from the already verified parity pipeline.
Only the registers used in the altered calculations enter the phase invariant.
The scalar predicates and matrix addresses are related separately from memory. -/

def deadP (p : PredReg) := [10,11,13].contains p.id
def deadR (r : Reg32) := [297,300,170,172,173,174,175,176,180,151].contains r.id
abbrev Agree := LaneEq deadP (fun _ => false) deadR
abbrev Same := StEq deadP (fun _ => false) deadR

theorem rightP {s t : LaneState} (h : Agree s t) {p : PredReg}
    (v : Bool) (hd : deadP p = true) : Agree s (t.setPred p v) := by
  refine ⟨h.r16,h.r32,h.r64,h.special,fun q hq => ?_⟩
  rw [setPred_pred,ite_eq_right (by intro e; rw [e,hd] at hq; cases hq)]
  exact h.pred q hq

def rem (a : Nat) : Bool := [225, 247, 248, 266, 268].contains a
def special (a : Nat) : Bool := [225, 227, 228, 230, 234, 235, 236, 245, 246, 247, 248, 250, 251, 252, 253, 256, 257, 261, 262, 264, 266, 267, 268].contains a
def rep (a : Nat) (i : Instr) : Instr :=
  if !special a then i else
  if a = 227 then mov_b32 ⟨300⟩ 0 else
  if a = 234 then add_s32 ⟨170⟩ (.reg ⟨298⟩) (.reg ⟨34⟩) else
  if a = 235 then ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨156⟩, ⟨157⟩, ⟨158⟩, ⟨159⟩] ⟨⟨170⟩, 8192⟩ else
  if a = 236 then ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨160⟩, ⟨161⟩, ⟨162⟩, ⟨163⟩] ⟨⟨170⟩, 10240⟩ else
  if a = 245 then xor_b32 ⟨300⟩ (.reg ⟨300⟩) 4096 else
  if a = 250 then add_s32 ⟨145⟩ (.reg ⟨298⟩) (.reg ⟨10⟩) else
  if a = 251 then and_pred ⟨13⟩ ⟨9⟩ ⟨12⟩ else
  if a = 252 then and_pred ⟨10⟩ ⟨13⟩ ⟨2⟩ else
  if a = 253 then selp_b32 ⟨146⟩ 16 0 ⟨10⟩ else
  if a = 256 then and_pred ⟨11⟩ ⟨13⟩ ⟨3⟩ else
  if a = 257 then selp_b32 ⟨148⟩ 16 0 ⟨11⟩ else
  if a = 261 then selp_b32 ⟨151⟩ 16 0 ⟨13⟩ else
  if a = 267 then add_s32 ⟨298⟩ (.reg ⟨106⟩) (.reg ⟨300⟩) else
  i
def optFrom : Nat → List Instr → List Instr
  | _, [] => []
  | a, i :: is => if rem a then optFrom (a + 1) is else rep a i :: optFrom (a + 1) is

def fFrom (a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (if rem a then 0 else 1) + fFrom (a + 1) k

def f (a : Nat) : Nat := fFrom 0 a

theorem B_eq : moeGemm2B = optFrom 0 staged := by rfl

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

theorem B_get {a : Nat} {i : Instr} (h : staged[a]? = some i) (hr : rem a = false) :
    moeGemm2B[f a]? = some (rep a i) := by
  have := optFrom_get staged 0 a i h (by simpa using hr)
  rw [B_eq]
  simpa [f] using this


theorem f_keep {a : Nat} (h : rem a = false) : f (a + 1) = f a + 1 := by
  rw [f_succ, h]; rfl

theorem f_drop {a : Nat} (h : rem a = true) : f (a + 1) = f a := by
  rw [f_succ, h]; rfl


def phase (a : Nat) : Nat :=
  if a ≤ 225 then 0 else
  if a ≤ 227 then 1 else
  if a ≤ 228 then 2 else
  if a ≤ 234 then 3 else
  if a ≤ 245 then 4 else
  if a ≤ 247 then 5 else
  if a ≤ 248 then 6 else
  if a ≤ 250 then 7 else
  if a ≤ 251 then 8 else
  if a ≤ 252 then 9 else
  if a ≤ 253 then 10 else
  if a ≤ 256 then 11 else
  if a ≤ 257 then 12 else
  if a ≤ 261 then 11 else
  if a ≤ 266 then 13 else
  if a ≤ 267 then 14 else
  if a ≤ 268 then 15 else
  if a ≤ 292 then 3 else
  0
structure Snapshot where
  v106 : BitVec 32
  v297 : BitVec 32
  v298 : BitVec 32
  v300 : BitVec 32
  v170 : BitVec 32
  v172 : BitVec 32
  v173 : BitVec 32
  v174 : BitVec 32
  v175 : BitVec 32
  v176 : BitVec 32
  v180 : BitVec 32
  v151 : BitVec 32
  v2 : Bool
  v3 : Bool
  v9 : Bool
  v10 : Bool
  v11 : Bool
  v12 : Bool
  v13 : Bool
def snap (s : LaneState) : Snapshot :=
  ⟨s.r32 ⟨106⟩, s.r32 ⟨297⟩, s.r32 ⟨298⟩, s.r32 ⟨300⟩, s.r32 ⟨170⟩, s.r32 ⟨172⟩, s.r32 ⟨173⟩, s.r32 ⟨174⟩, s.r32 ⟨175⟩, s.r32 ⟨176⟩, s.r32 ⟨180⟩, s.r32 ⟨151⟩, s.pred ⟨2⟩, s.pred ⟨3⟩, s.pred ⟨9⟩, s.pred ⟨10⟩, s.pred ⟨11⟩, s.pred ⟨12⟩, s.pred ⟨13⟩⟩
def frame (i : Instr) : Bool :=
  (!i.wr32 ⟨106⟩) &&
  (!i.wr32 ⟨297⟩) &&
  (!i.wr32 ⟨298⟩) &&
  (!i.wr32 ⟨300⟩) &&
  (!i.wr32 ⟨170⟩) &&
  (!i.wr32 ⟨172⟩) &&
  (!i.wr32 ⟨173⟩) &&
  (!i.wr32 ⟨174⟩) &&
  (!i.wr32 ⟨175⟩) &&
  (!i.wr32 ⟨176⟩) &&
  (!i.wr32 ⟨180⟩) &&
  (!i.wr32 ⟨151⟩) &&
  (!i.wrP ⟨2⟩) &&
  (!i.wrP ⟨3⟩) &&
  (!i.wrP ⟨9⟩) &&
  (!i.wrP ⟨10⟩) &&
  (!i.wrP ⟨11⟩) &&
  (!i.wrP ⟨12⟩) &&
  (!i.wrP ⟨13⟩)

theorem unchanged (ar : Arith) (i : Instr) (h : frame i = true) (s : State) (l : Fin 32) :
    snap ((step ar i s).warp l) = snap (s.warp l) := by
  simp only [frame, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h106,h297⟩, h298⟩, h300⟩, h170⟩, h172⟩, h173⟩, h174⟩, h175⟩, h176⟩, h180⟩, h151⟩, h2⟩, h3⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  unfold snap
  rw [fr32 ar i _ h106,
      fr32 ar i _ h297,
      fr32 ar i _ h298,
      fr32 ar i _ h300,
      fr32 ar i _ h170,
      fr32 ar i _ h172,
      fr32 ar i _ h173,
      fr32 ar i _ h174,
      fr32 ar i _ h175,
      fr32 ar i _ h176,
      fr32 ar i _ h180,
      fr32 ar i _ h151,
      frP ar i _ h2,
      frP ar i _ h3,
      frP ar i _ h9,
      frP ar i _ h10,
      frP ar i _ h11,
      frP ar i _ h12,
      frP ar i _ h13]

def live (s t : Snapshot) : Nat → Prop
  | 0 => True
  | 1 => s.v297 = s.v106 + 8192
  | 2 => s.v297 = s.v106 + 8192 ∧
      s.v300 = 1 ∧
      t.v300 = ((s.v300 <<< (12 : Nat)) ^^^ 4096)
  | 3 => (s.v300 = 0 ∨ s.v300 = 1) ∧
      t.v300 = ((s.v300 <<< (12 : Nat)) ^^^ 4096) ∧
      s.v298 = s.v106 + t.v300 ∧
      s.v297 = s.v298 + 8192
  | 4 => (s.v300 = 0 ∨ s.v300 = 1) ∧
      t.v300 = ((s.v300 <<< (12 : Nat)) ^^^ 4096) ∧
      s.v298 = s.v106 + t.v300 ∧
      s.v297 = s.v298 + 8192 ∧
      s.v170 = t.v170 + 8192
  | 5 => (s.v300 = 0 ∨ s.v300 = 1) ∧
      t.v300 = ((s.v300 <<< (12 : Nat)) ^^^ 4096) ∧
      s.v298 = s.v106 + (s.v300 <<< (12 : Nat))
  | 6 => (s.v300 = 0 ∨ s.v300 = 1) ∧
      t.v300 = ((s.v300 <<< (12 : Nat)) ^^^ 4096) ∧
      s.v172 = s.v300 <<< (12 : Nat) ∧
      s.v298 = s.v106 + (s.v300 <<< (12 : Nat))
  | 7 => (s.v300 = 0 ∨ s.v300 = 1) ∧
      t.v300 = ((s.v300 <<< (12 : Nat)) ^^^ 4096) ∧
      s.v172 = s.v300 <<< (12 : Nat) ∧
      s.v173 = s.v298
  | 8 => (s.v300 = 0 ∨ s.v300 = 1) ∧
      t.v300 = ((s.v300 <<< (12 : Nat)) ^^^ 4096) ∧
      s.v172 = s.v300 <<< (12 : Nat)
  | 9 => (s.v300 = 0 ∨ s.v300 = 1) ∧
      t.v300 = ((s.v300 <<< (12 : Nat)) ^^^ 4096) ∧
      s.v172 = s.v300 <<< (12 : Nat) ∧
      s.v174 = (if s.v12 then 16 else 0) ∧
      t.v13 = (s.v9 && s.v12)
  | 10 => (s.v300 = 0 ∨ s.v300 = 1) ∧
      t.v300 = ((s.v300 <<< (12 : Nat)) ^^^ 4096) ∧
      s.v172 = s.v300 <<< (12 : Nat) ∧
      s.v174 = (if s.v12 then 16 else 0) ∧
      t.v13 = (s.v9 && s.v12) ∧
      s.v175 = (if s.v2 then s.v174 else 0) ∧
      t.v10 = (t.v13 && s.v2)
  | 11 => (s.v300 = 0 ∨ s.v300 = 1) ∧
      t.v300 = ((s.v300 <<< (12 : Nat)) ^^^ 4096) ∧
      s.v172 = s.v300 <<< (12 : Nat) ∧
      s.v174 = (if s.v12 then 16 else 0) ∧
      t.v13 = (s.v9 && s.v12)
  | 12 => (s.v300 = 0 ∨ s.v300 = 1) ∧
      t.v300 = ((s.v300 <<< (12 : Nat)) ^^^ 4096) ∧
      s.v172 = s.v300 <<< (12 : Nat) ∧
      s.v174 = (if s.v12 then 16 else 0) ∧
      t.v13 = (s.v9 && s.v12) ∧
      s.v176 = (if s.v3 then s.v174 else 0) ∧
      t.v11 = (t.v13 && s.v3)
  | 13 => (s.v300 = 0 ∨ s.v300 = 1) ∧
      t.v300 = ((s.v300 <<< (12 : Nat)) ^^^ 4096) ∧
      s.v172 = s.v300 <<< (12 : Nat) ∧
      s.v151 = t.v151
  | 14 => (s.v300 = 0 ∨ s.v300 = 1) ∧
      t.v300 = ((s.v300 <<< (12 : Nat)) ^^^ 4096) ∧
      s.v180 = t.v300
  | 15 => (s.v300 = 0 ∨ s.v300 = 1) ∧
      t.v300 = ((s.v300 <<< (12 : Nat)) ^^^ 4096) ∧
      s.v298 = s.v106 + t.v300
  | _ => False

structure Rel (a : Nat) (s t : State) : Prop where
  eq : Same s t
  inv : ∀ l, live (snap (s.warp l)) (snap (t.warp l)) (phase a)

theorem transport {a b : Nat} {s t : State} (h : Rel a s t)
    (hp : (phase b == 0 || phase b == phase a) = true) : Rel b s t := by
  refine ⟨h.eq, fun l => ?_⟩
  simp only [Bool.or_eq_true,beq_iff_eq] at hp
  rcases hp with e|e
  · rw [e]; trivial
  · rw [e]; exact h.inv l


--- AGENT
def One (ar : Arith) (a : Nat) (sA sB : State) : Prop :=
    (∃ sA', warpStep ar staged a sA = some (⟨a + 1, Status.running⟩, sA') ∧ f (a + 1) = f a ∧
       (Rel (a + 1) sA' sB)) ∨
    (warpStep ar staged a sA = none ∧ warpStep ar moeGemm2B (f a) sB = none) ∨
    (∃ pA sA' sB', warpStep ar staged a sA = some (pA, sA') ∧
       warpStep ar moeGemm2B (f a) sB = some (⟨f pA.pc, pA.status⟩, sB') ∧
       sA'.shared = sB'.shared ∧ sA'.global = sB'.global ∧
       match pA.status with
       | Status.running => Rel pA.pc sA' sB'
       | Status.waiting => f (a + 1) = f a + 1 ∧ (Rel (a + 1) sA' sB')
       | Status.done => True)


theorem matrix (ar : Arith) {s t : State} (h : Same s t) (dst : Vector Reg32 4)
    (a b : Addr 32) (he : ∀ l, a.read (s.warp l).r32 = b.read (t.warp l).r32) :
    Same (step ar (ldmatrix_sync_aligned_m8n8_x4_shared_b16 dst a) s)
      (step ar (ldmatrix_sync_aligned_m8n8_x4_shared_b16 dst b) t) := by
  have hm : matrixBytes a s = matrixBytes b t := by
    funext l
    simp only [matrixBytes,ldmatrixAccesses,ldmatrixRowAddr,he,State.load,State.read,h.shared]
  simp only [step,stepActive]
  refine StEq.onAct h (fun l => ?_)
  change Agree (stepLdmatrix false dst (matrixBytes a s) s.warp l)
    (stepLdmatrix false dst (matrixBytes b t) t.warp l)
  rw [hm]
  simp only [stepLdmatrix]
  exact LaneEq.set32 (LaneEq.set32 (LaneEq.set32 (LaneEq.set32 (h.lane l) rfl) rfl) rfl) rfl

theorem copy (ar : Arith) {s t : State} (h : Same s t) (dst : Addr 32) (src : Addr 64)
    (hd : deadR dst.base = false) (he : ∀ l, (s.warp l).r32 ⟨151⟩ = (t.warp l).r32 ⟨151⟩) :
    Same (step ar (cp_async_cg_shared_global dst src (.reg ⟨151⟩)) s)
      (step ar (cp_async_cg_shared_global dst src (.reg ⟨151⟩)) t) := by
  simp only [step,stepActive]
  refine ⟨h.lane,h.shared,h.global,?_,h.params⟩
  funext l
  simp only [onActive,h.async,h.global,startCopy,copySource,State.read,Addr.read,
    (h.lane l).r32 _ hd,(h.lane l).r64,Src.read,he]

end Offset
--- AGENT
