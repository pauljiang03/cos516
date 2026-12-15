import Agent.FlashAttention.Helper.Base

--- AGENT
set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Instr

/-! # Part 3: kernel A terminates -/

def allIdx (p : Nat → Instr → Bool) : Nat → List Instr → Bool
  | _, [] => true
  | a, i :: is => p a i && allIdx p (a + 1) is

theorem allIdx_get {p : Nat → Instr → Bool} : ∀ (l : List Instr) (a : Nat), allIdx p a l = true →
    ∀ (k : Nat) (i : Instr), l[k]? = some i → p (a + k) i = true := by
  intro l
  induction l with
  | nil => intro a _ k i h; simp at h
  | cons x xs ih =>
    intro a h k i hk
    simp only [allIdx, Bool.and_eq_true] at h
    cases k with
    | zero => simp at hk; subst hk; exact h.1
    | succ k =>
      simp at hk
      have := ih (a + 1) h.2 k i hk
      rw [show a + (k + 1) = a + 1 + k by omega]; exact this

theorem fr32 (ar : Arith) (i : Instr) (r : Reg32) (h : i.wr32 r = false) (s : State) (l : Fin 32) :
    ((step ar i s).warp l).r32 r = (s.warp l).r32 r := (frame ar i _ s l).1 r h

theorem frP (ar : Arith) (i : Instr) (p : PredReg) (h : i.wrP p = false) (s : State) (l : Fin 32) :
    ((step ar i s).warp l).pred p = (s.warp l).pred p := (frame ar i _ s l).2.2.1 p h

theorem step_params (ar : Arith) (i : Instr) (s : State) : (step ar i s).params = s.params :=
  stepActive_params ar i _ s


theorem zOf_step (ar : Arith) (i : Instr) (s : State) : zOf (step ar i s) = zOf s := by
  unfold zOf step; rw [(frame ar i _ s 0).2.2.2]

theorem special_step (ar : Arith) (i : Instr) (s : State) (l : Fin 32) :
    ((step ar i s).warp l).special = (s.warp l).special := (frame ar i _ s l).2.2.2

theorem flashAttention_length : flashAttention.length = 1868 := by decide +kernel

/-! # Part 3: kernel A terminates -/

namespace TA

def v166 (P : Params) : BitVec 32 := P.b32 10 + 63
def v167 (P : Params) : BitVec 32 := (v166 P).sshiftRight 31
def v168 (P : Params) : BitVec 32 := v167 P >>> 26
def v169 (P : Params) : BitVec 32 := v166 P + v168 P
def v2 (P : Params) : BitVec 32 := (v169 P).sshiftRight 6
def v170 (P : Params) : BitVec 32 := (wide true (v166 P) * wide true 1272582903).extractLsb' 32 32
def v171 (P : Params) : BitVec 32 := v170 P >>> 31
def v172 (P : Params) : BitVec 32 := (v170 P).sshiftRight 11
def v173 (P : Params) : BitVec 32 := v172 P + v171 P
def v174 (P : Params) : BitVec 32 := (wide true (v2 P) * wide true 1272582903).extractLsb' 32 32
def v175 (P : Params) : BitVec 32 := v174 P >>> 31
def v176 (P : Params) : BitVec 32 := (v174 P).sshiftRight 5
def v177 (P : Params) : BitVec 32 := v176 P + v175 P
def v178 (P : Params) : BitVec 32 := v177 P * 108
def v179 (P : Params) : BitVec 32 := v2 P - v178 P
def v180 (P : Params) (z : BitVec 32) : BitVec 32 := if z.slt (v179 P) then 1 else 0
def v182 (P : Params) (z : BitVec 32) : BitVec 32 := v173 P + v180 P z
/-- the number of tiles of the block (register %r14) -/
def Nv (P : Params) (z : BitVec 32) : BitVec 32 := v182 P z * v2 P
/-- register %r15 -/
def Mv (P : Params) : BitVec 32 := v2 P + 4294967295
/-- the number of passes of the loop -/
def Nit (P : Params) (z : BitVec 32) : Nat := if (Nv P z).slt 1 then 0 else (Nv P z).toNat
/-- the loop counter (register %r1379 of lane 0) -/
def cnt (s : State) : BitVec 32 := (s.warp 0).r32 ⟨1379⟩

/-- the value of register %r1378 in pass `c` -/
def yS (M : BitVec 32) : Nat → BitVec 32
  | 0 => if M != 0 then 1 else 0
  | c + 1 => if yS M c == M then 0 else yS M c + 1

/-- the value of register %r1359 in pass `c` -/
def xS (M : BitVec 32) : Nat → BitVec 32
  | 0 => 0
  | c + 1 => yS M c

/-- the number of barriers of pass `c` -/
def bars (M : BitVec 32) (c : Nat) : Nat := if xS M c != M then 12 else 16

/-- the number of barriers before pass `c` -/
def Ef (M : BitVec 32) : Nat → Nat
  | 0 => 0
  | c + 1 => Ef M c + bars M c

theorem Ef_succ_ge (M : BitVec 32) (c : Nat) : Ef M c + 12 ≤ Ef M (c + 1) := by
  simp only [Ef, bars]; split <;> omega

theorem Ef_succ_16 (M : BitVec 32) (c : Nat) (h : (xS M c != M) = false) :
    Ef M (c + 1) = Ef M c + 16 := by
  simp only [Ef, bars, h]; rfl

theorem Ef_succ_12 (M : BitVec 32) (c : Nat) (h : (xS M c != M) = true) :
    Ef M (c + 1) = Ef M c + 12 := by
  simp only [Ef, bars, h]; rfl

theorem Ef_mono (M : BitVec 32) (c c' : Nat) (h : c ≤ c') : Ef M c ≤ Ef M c' := by
  induction c' with
  | zero => have : c = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ k ih =>
    by_cases hk : c = k + 1
    · subst hk; exact Nat.le_refl _
    · have h1 := ih (by omega)
      have h2 := Ef_succ_ge M k
      omega

theorem Nit_lt (P : Params) (z : BitVec 32) : Nit P z < 4294967296 := by
  unfold Nit; split
  · omega
  · exact (Nv P z).isLt

theorem Nit_of_false {P : Params} {z : BitVec 32} (h : (Nv P z).slt 1 = false) :
    Nit P z = (Nv P z).toNat := by
  unfold Nit; rw [h]; simp

theorem Nit_of_true {P : Params} {z : BitVec 32} (h : (Nv P z).slt 1 = true) : Nit P z = 0 := by
  unfold Nit; rw [h]; simp

theorem pos_of_slt (b : BitVec 32) (h : b.slt 1 = false) : 0 < b.toNat := by
  have h32 : (1 : BitVec 32).toInt = 1 := by decide
  rw [BitVec.slt_eq_decide, h32, BitVec.toInt_eq_toNat_cond] at h
  split at h <;> simp at h <;> omega

theorem Nit_pos {P : Params} {z : BitVec 32} (h : (Nv P z).slt 1 = false) : 0 < Nit P z := by
  rw [Nit_of_false h]; exact pos_of_slt _ h

attribute [irreducible] v166 v167 v168 v169 v2 v170 v171 v172 v173 v174 v175 v176 v177 v178 v179
  v180 v182 Nv Mv Nit

/-- facts about the registers that decide the control flow of kernel A -/
structure Inv (a : Nat) (s : State) : Prop where
  lt : a < 1868
  zu : ∀ l, (s.warp l).special SpecialReg.ctaidZ = zOf s
  c1 : 8 < a → a ≤ 29 → ∀ l, (s.warp l).r32 ⟨1⟩ = zOf s
  c165 : 13 < a → a ≤ 14 → ∀ l, (s.warp l).r32 ⟨165⟩ = s.params.b32 10
  c166 : 14 < a → a ≤ 19 → ∀ l, (s.warp l).r32 ⟨166⟩ = v166 s.params
  c167 : 15 < a → a ≤ 16 → ∀ l, (s.warp l).r32 ⟨167⟩ = v167 s.params
  c168 : 16 < a → a ≤ 17 → ∀ l, (s.warp l).r32 ⟨168⟩ = v168 s.params
  c169 : 17 < a → a ≤ 18 → ∀ l, (s.warp l).r32 ⟨169⟩ = v169 s.params
  c2 : 18 < a → a ≤ 108 → ∀ l, (s.warp l).r32 ⟨2⟩ = v2 s.params
  c170 : 19 < a → a ≤ 21 → ∀ l, (s.warp l).r32 ⟨170⟩ = v170 s.params
  c171 : 20 < a → a ≤ 22 → ∀ l, (s.warp l).r32 ⟨171⟩ = v171 s.params
  c172 : 21 < a → a ≤ 22 → ∀ l, (s.warp l).r32 ⟨172⟩ = v172 s.params
  c173 : 22 < a → a ≤ 31 → ∀ l, (s.warp l).r32 ⟨173⟩ = v173 s.params
  c174 : 23 < a → a ≤ 25 → ∀ l, (s.warp l).r32 ⟨174⟩ = v174 s.params
  c175 : 24 < a → a ≤ 26 → ∀ l, (s.warp l).r32 ⟨175⟩ = v175 s.params
  c176 : 25 < a → a ≤ 26 → ∀ l, (s.warp l).r32 ⟨176⟩ = v176 s.params
  c177 : 26 < a → a ≤ 27 → ∀ l, (s.warp l).r32 ⟨177⟩ = v177 s.params
  c178 : 27 < a → a ≤ 28 → ∀ l, (s.warp l).r32 ⟨178⟩ = v178 s.params
  c179 : 28 < a → a ≤ 29 → ∀ l, (s.warp l).r32 ⟨179⟩ = v179 s.params
  q1 : 29 < a → a ≤ 30 → ∀ l, (s.warp l).pred ⟨1⟩ = (zOf s).slt (v179 s.params)
  c180 : 30 < a → a ≤ 31 → ∀ l, (s.warp l).r32 ⟨180⟩ = v180 s.params (zOf s)
  c182 : 31 < a → a ≤ 107 → ∀ l, (s.warp l).r32 ⟨182⟩ = v182 s.params (zOf s)
  c14 : 107 < a → a ≤ 1867 → ∀ l, (s.warp l).r32 ⟨14⟩ = Nv s.params (zOf s)
  c15 : 108 < a → a ≤ 1867 → ∀ l, (s.warp l).r32 ⟨15⟩ = Mv s.params
  q2 : 111 < a → a ≤ 270 → ∀ l, (s.warp l).pred ⟨2⟩ = (Nv s.params (zOf s)).slt 1
  q5 : 193 < a → a ≤ 277 → ∀ l, (s.warp l).pred ⟨5⟩ = (Mv s.params != 0)
  pos : 270 < a → a ≤ 1863 → (Nv s.params (zOf s)).slt 1 = false
  i1378 : 277 < a → a ≤ 656 → ∀ l, (s.warp l).r32 ⟨1378⟩ = yS (Mv s.params) 0
  i1359 : 575 < a → a ≤ 656 → ∀ l, (s.warp l).r32 ⟨1359⟩ = 0
  i1379 : 655 < a → a ≤ 656 → ∀ l, (s.warp l).r32 ⟨1379⟩ = 0
  lc : 656 < a → a ≤ 1863 → ∀ l, (s.warp l).r32 ⟨1379⟩ = cnt s
  ltA : 656 < a → a ≤ 658 → (cnt s).toNat < Nit s.params (zOf s)
  leB : 658 < a → a ≤ 670 → (cnt s).toNat ≤ Nit s.params (zOf s)
  ltC : 670 < a → a ≤ 1863 → (cnt s).toNat < Nit s.params (zOf s)
  xA : 656 < a → a ≤ 658 → ∀ l, (s.warp l).r32 ⟨1359⟩ = xS (Mv s.params) (cnt s).toNat
  yA : 656 < a → a ≤ 658 → ∀ l, (s.warp l).r32 ⟨1378⟩ = yS (Mv s.params) (cnt s).toNat
  hA : 656 < a → a ≤ 658 → ∀ l, (s.warp l).r32 ⟨89⟩ = yS (Mv s.params) ((cnt s).toNat + 1)
  yB : 658 < a → a ≤ 669 → ∀ l, (s.warp l).r32 ⟨1378⟩ = xS (Mv s.params) (cnt s).toNat
  hB : 658 < a → a ≤ 669 → ∀ l, (s.warp l).r32 ⟨89⟩ = yS (Mv s.params) (cnt s).toNat
  q12 : 659 < a → a ≤ 670 → ∀ l, (s.warp l).pred ⟨12⟩ = (Nv s.params (zOf s) != cnt s)
  xBC : 660 < a → a ≤ 1863 → ∀ l, (s.warp l).r32 ⟨1359⟩ = xS (Mv s.params) (cnt s).toNat
  yC : 669 < a → a ≤ 1863 → ∀ l, (s.warp l).r32 ⟨1378⟩ = yS (Mv s.params) (cnt s).toNat
  q6 : 672 < a → a ≤ 673 → ∀ l, (s.warp l).pred ⟨6⟩ = (xS (Mv s.params) (cnt s).toNat != 0)
  q10 : 1567 < a → a ≤ 1569 → ∀ l, (s.warp l).pred ⟨10⟩ = (yS (Mv s.params) (cnt s).toNat == Mv s.params)
  c1186 : 1568 < a → a ≤ 1569 → ∀ l, (s.warp l).r32 ⟨1186⟩ = yS (Mv s.params) (cnt s).toNat + 1
  hC : 1569 < a → a ≤ 1863 → ∀ l, (s.warp l).r32 ⟨89⟩ = yS (Mv s.params) ((cnt s).toNat + 1)
  q11 : 1648 < a → a ≤ 1649 → ∀ l, (s.warp l).pred ⟨11⟩ = (xS (Mv s.params) (cnt s).toNat != Mv s.params)
  xM : 1649 < a → a ≤ 1863 → (xS (Mv s.params) (cnt s).toNat != Mv s.params) = false

def tr32 : List Nat := [1, 2, 14, 15, 89, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 182, 1186, 1359, 1378, 1379]
def trP : List Nat := [1, 2, 5, 6, 10, 11, 12]

/-- the two states agree on all registers that the invariant reads -/
structure FpEq (s s' : State) : Prop where
  par : s'.params = s.params
  sp : ∀ l, (s'.warp l).special = (s.warp l).special
  r : ∀ r, tr32.contains r = true → ∀ l, (s'.warp l).r32 ⟨r⟩ = (s.warp l).r32 ⟨r⟩
  p : ∀ p, trP.contains p = true → ∀ l, (s'.warp l).pred ⟨p⟩ = (s.warp l).pred ⟨p⟩

theorem FpEq.cnt {s s' : State} (e : FpEq s s') : cnt s' = cnt s := e.r 1379 (by decide) 0

theorem FpEq.zo {s s' : State} (e : FpEq s s') : zOf s' = zOf s := by
  unfold zOf; rw [e.sp 0]

theorem Inv.frame {a : Nat} {s s' : State} (h : Inv a s) (e : FpEq s s') : Inv a s' := by
  have hc := e.cnt
  have hz := e.zo
  have hp := e.par
  refine ⟨h.lt, fun l => by rw [e.sp l, hz]; exact h.zu l
    , fun h1 h2 l => by rw [e.r 1 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c1 h1 h2 l
    , fun h1 h2 l => by rw [e.r 165 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c165 h1 h2 l
    , fun h1 h2 l => by rw [e.r 166 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c166 h1 h2 l
    , fun h1 h2 l => by rw [e.r 167 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c167 h1 h2 l
    , fun h1 h2 l => by rw [e.r 168 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c168 h1 h2 l
    , fun h1 h2 l => by rw [e.r 169 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c169 h1 h2 l
    , fun h1 h2 l => by rw [e.r 2 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c2 h1 h2 l
    , fun h1 h2 l => by rw [e.r 170 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c170 h1 h2 l
    , fun h1 h2 l => by rw [e.r 171 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c171 h1 h2 l
    , fun h1 h2 l => by rw [e.r 172 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c172 h1 h2 l
    , fun h1 h2 l => by rw [e.r 173 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c173 h1 h2 l
    , fun h1 h2 l => by rw [e.r 174 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c174 h1 h2 l
    , fun h1 h2 l => by rw [e.r 175 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c175 h1 h2 l
    , fun h1 h2 l => by rw [e.r 176 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c176 h1 h2 l
    , fun h1 h2 l => by rw [e.r 177 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c177 h1 h2 l
    , fun h1 h2 l => by rw [e.r 178 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c178 h1 h2 l
    , fun h1 h2 l => by rw [e.r 179 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c179 h1 h2 l
    , fun h1 h2 l => by rw [e.p 1 (by decide) l]; (try simp only [hp, hz, hc]); exact h.q1 h1 h2 l
    , fun h1 h2 l => by rw [e.r 180 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c180 h1 h2 l
    , fun h1 h2 l => by rw [e.r 182 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c182 h1 h2 l
    , fun h1 h2 l => by rw [e.r 14 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c14 h1 h2 l
    , fun h1 h2 l => by rw [e.r 15 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c15 h1 h2 l
    , fun h1 h2 l => by rw [e.p 2 (by decide) l]; (try simp only [hp, hz, hc]); exact h.q2 h1 h2 l
    , fun h1 h2 l => by rw [e.p 5 (by decide) l]; (try simp only [hp, hz, hc]); exact h.q5 h1 h2 l
    , fun h1 h2 => by (try simp only [hp, hz, hc]); exact h.pos h1 h2
    , fun h1 h2 l => by rw [e.r 1378 (by decide) l]; (try simp only [hp, hz, hc]); exact h.i1378 h1 h2 l
    , fun h1 h2 l => by rw [e.r 1359 (by decide) l]; (try simp only [hp, hz, hc]); exact h.i1359 h1 h2 l
    , fun h1 h2 l => by rw [e.r 1379 (by decide) l]; (try simp only [hp, hz, hc]); exact h.i1379 h1 h2 l
    , fun h1 h2 l => by rw [e.r 1379 (by decide) l]; (try simp only [hp, hz, hc]); exact h.lc h1 h2 l
    , fun h1 h2 => by (try simp only [hp, hz, hc]); exact h.ltA h1 h2
    , fun h1 h2 => by (try simp only [hp, hz, hc]); exact h.leB h1 h2
    , fun h1 h2 => by (try simp only [hp, hz, hc]); exact h.ltC h1 h2
    , fun h1 h2 l => by rw [e.r 1359 (by decide) l]; (try simp only [hp, hz, hc]); exact h.xA h1 h2 l
    , fun h1 h2 l => by rw [e.r 1378 (by decide) l]; (try simp only [hp, hz, hc]); exact h.yA h1 h2 l
    , fun h1 h2 l => by rw [e.r 89 (by decide) l]; (try simp only [hp, hz, hc]); exact h.hA h1 h2 l
    , fun h1 h2 l => by rw [e.r 1378 (by decide) l]; (try simp only [hp, hz, hc]); exact h.yB h1 h2 l
    , fun h1 h2 l => by rw [e.r 89 (by decide) l]; (try simp only [hp, hz, hc]); exact h.hB h1 h2 l
    , fun h1 h2 l => by rw [e.p 12 (by decide) l]; (try simp only [hp, hz, hc]); exact h.q12 h1 h2 l
    , fun h1 h2 l => by rw [e.r 1359 (by decide) l]; (try simp only [hp, hz, hc]); exact h.xBC h1 h2 l
    , fun h1 h2 l => by rw [e.r 1378 (by decide) l]; (try simp only [hp, hz, hc]); exact h.yC h1 h2 l
    , fun h1 h2 l => by rw [e.p 6 (by decide) l]; (try simp only [hp, hz, hc]); exact h.q6 h1 h2 l
    , fun h1 h2 l => by rw [e.p 10 (by decide) l]; (try simp only [hp, hz, hc]); exact h.q10 h1 h2 l
    , fun h1 h2 l => by rw [e.r 1186 (by decide) l]; (try simp only [hp, hz, hc]); exact h.c1186 h1 h2 l
    , fun h1 h2 l => by rw [e.r 89 (by decide) l]; (try simp only [hp, hz, hc]); exact h.hC h1 h2 l
    , fun h1 h2 l => by rw [e.p 11 (by decide) l]; (try simp only [hp, hz, hc]); exact h.q11 h1 h2 l
    , fun h1 h2 => by (try simp only [hp, hz, hc]); exact h.xM h1 h2
    ⟩

def notLo (a : Nat) : Prop :=
  a ≠ 8 ∧ a ≠ 13 ∧ a ≠ 14 ∧ a ≠ 15 ∧ a ≠ 16 ∧ a ≠ 17 ∧ a ≠ 18 ∧ a ≠ 19 ∧ a ≠ 20 ∧ a ≠ 21 ∧ a ≠ 22 ∧ a ≠ 23 ∧ a ≠ 24 ∧ a ≠ 25 ∧ a ≠ 26 ∧ a ≠ 27 ∧ a ≠ 28 ∧ a ≠ 29 ∧ a ≠ 30 ∧ a ≠ 31 ∧ a ≠ 107 ∧ a ≠ 108 ∧ a ≠ 111 ∧ a ≠ 193 ∧ a ≠ 270 ∧ a ≠ 277 ∧ a ≠ 575 ∧ a ≠ 655 ∧ a ≠ 656 ∧ a ≠ 658 ∧ a ≠ 659 ∧ a ≠ 660 ∧ a ≠ 669 ∧ a ≠ 670 ∧ a ≠ 672 ∧ a ≠ 1567 ∧ a ≠ 1568 ∧ a ≠ 1569 ∧ a ≠ 1648 ∧ a ≠ 1649

theorem Inv.next {a : Nat} {s : State} (h : Inv a s) (hn : notLo a) (hl : a + 1 < 1868) :
    Inv (a + 1) s := by
  unfold notLo at hn
  exact ⟨hl, h.zu
    , fun h1 h2 => h.c1 (by omega) (by omega)
    , fun h1 h2 => h.c165 (by omega) (by omega)
    , fun h1 h2 => h.c166 (by omega) (by omega)
    , fun h1 h2 => h.c167 (by omega) (by omega)
    , fun h1 h2 => h.c168 (by omega) (by omega)
    , fun h1 h2 => h.c169 (by omega) (by omega)
    , fun h1 h2 => h.c2 (by omega) (by omega)
    , fun h1 h2 => h.c170 (by omega) (by omega)
    , fun h1 h2 => h.c171 (by omega) (by omega)
    , fun h1 h2 => h.c172 (by omega) (by omega)
    , fun h1 h2 => h.c173 (by omega) (by omega)
    , fun h1 h2 => h.c174 (by omega) (by omega)
    , fun h1 h2 => h.c175 (by omega) (by omega)
    , fun h1 h2 => h.c176 (by omega) (by omega)
    , fun h1 h2 => h.c177 (by omega) (by omega)
    , fun h1 h2 => h.c178 (by omega) (by omega)
    , fun h1 h2 => h.c179 (by omega) (by omega)
    , fun h1 h2 => h.q1 (by omega) (by omega)
    , fun h1 h2 => h.c180 (by omega) (by omega)
    , fun h1 h2 => h.c182 (by omega) (by omega)
    , fun h1 h2 => h.c14 (by omega) (by omega)
    , fun h1 h2 => h.c15 (by omega) (by omega)
    , fun h1 h2 => h.q2 (by omega) (by omega)
    , fun h1 h2 => h.q5 (by omega) (by omega)
    , fun h1 h2 => h.pos (by omega) (by omega)
    , fun h1 h2 => h.i1378 (by omega) (by omega)
    , fun h1 h2 => h.i1359 (by omega) (by omega)
    , fun h1 h2 => h.i1379 (by omega) (by omega)
    , fun h1 h2 => h.lc (by omega) (by omega)
    , fun h1 h2 => h.ltA (by omega) (by omega)
    , fun h1 h2 => h.leB (by omega) (by omega)
    , fun h1 h2 => h.ltC (by omega) (by omega)
    , fun h1 h2 => h.xA (by omega) (by omega)
    , fun h1 h2 => h.yA (by omega) (by omega)
    , fun h1 h2 => h.hA (by omega) (by omega)
    , fun h1 h2 => h.yB (by omega) (by omega)
    , fun h1 h2 => h.hB (by omega) (by omega)
    , fun h1 h2 => h.q12 (by omega) (by omega)
    , fun h1 h2 => h.xBC (by omega) (by omega)
    , fun h1 h2 => h.yC (by omega) (by omega)
    , fun h1 h2 => h.q6 (by omega) (by omega)
    , fun h1 h2 => h.q10 (by omega) (by omega)
    , fun h1 h2 => h.c1186 (by omega) (by omega)
    , fun h1 h2 => h.hC (by omega) (by omega)
    , fun h1 h2 => h.q11 (by omega) (by omega)
    , fun h1 h2 => h.xM (by omega) (by omega)
    ⟩

/-- splits `Inv (a + 1) (step ar i s)`: closes the fields that are out of range and the fields
of registers that the instruction does not write -/
local macro "inv_step" h:ident hp:ident hz:ident hc:ident ar:ident : tactic => `(tactic| (
  refine ⟨by omega, ?zu, ?c1, ?c165, ?c166, ?c167, ?c168, ?c169, ?c2, ?c170, ?c171, ?c172, ?c173, ?c174, ?c175, ?c176, ?c177, ?c178, ?c179, ?q1, ?c180, ?c182, ?c14, ?c15, ?q2, ?q5, ?pos, ?i1378, ?i1359, ?i1379, ?lc, ?ltA, ?leB, ?ltC, ?xA, ?yA, ?hA, ?yB, ?hB, ?q12, ?xBC, ?yC, ?q6, ?q10, ?c1186, ?hC, ?q11, ?xM⟩
  case' zu => first | (intro l; rw [special_step]; simp only [$hz:ident]; exact ($h).zu l) | skip
  case' c1 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c1 (by omega) (by omega) l) | skip
  case' c165 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c165 (by omega) (by omega) l) | skip
  case' c166 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c166 (by omega) (by omega) l) | skip
  case' c167 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c167 (by omega) (by omega) l) | skip
  case' c168 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c168 (by omega) (by omega) l) | skip
  case' c169 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c169 (by omega) (by omega) l) | skip
  case' c2 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c2 (by omega) (by omega) l) | skip
  case' c170 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c170 (by omega) (by omega) l) | skip
  case' c171 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c171 (by omega) (by omega) l) | skip
  case' c172 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c172 (by omega) (by omega) l) | skip
  case' c173 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c173 (by omega) (by omega) l) | skip
  case' c174 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c174 (by omega) (by omega) l) | skip
  case' c175 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c175 (by omega) (by omega) l) | skip
  case' c176 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c176 (by omega) (by omega) l) | skip
  case' c177 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c177 (by omega) (by omega) l) | skip
  case' c178 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c178 (by omega) (by omega) l) | skip
  case' c179 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c179 (by omega) (by omega) l) | skip
  case' q1 => first | (intros; omega) | (intro _ _ l; rw [frP $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).q1 (by omega) (by omega) l) | skip
  case' c180 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c180 (by omega) (by omega) l) | skip
  case' c182 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c182 (by omega) (by omega) l) | skip
  case' c14 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c14 (by omega) (by omega) l) | skip
  case' c15 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c15 (by omega) (by omega) l) | skip
  case' q2 => first | (intros; omega) | (intro _ _ l; rw [frP $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).q2 (by omega) (by omega) l) | skip
  case' q5 => first | (intros; omega) | (intro _ _ l; rw [frP $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).q5 (by omega) (by omega) l) | skip
  case' pos => first | (intros; omega) | (intro _ _; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).pos (by omega) (by omega)) | skip
  case' i1378 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).i1378 (by omega) (by omega) l) | skip
  case' i1359 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).i1359 (by omega) (by omega) l) | skip
  case' i1379 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).i1379 (by omega) (by omega) l) | skip
  case' lc => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).lc (by omega) (by omega) l) | skip
  case' ltA => first | (intros; omega) | (intro _ _; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).ltA (by omega) (by omega)) | skip
  case' leB => first | (intros; omega) | (intro _ _; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).leB (by omega) (by omega)) | skip
  case' ltC => first | (intros; omega) | (intro _ _; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).ltC (by omega) (by omega)) | skip
  case' xA => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).xA (by omega) (by omega) l) | skip
  case' yA => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).yA (by omega) (by omega) l) | skip
  case' hA => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).hA (by omega) (by omega) l) | skip
  case' yB => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).yB (by omega) (by omega) l) | skip
  case' hB => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).hB (by omega) (by omega) l) | skip
  case' q12 => first | (intros; omega) | (intro _ _ l; rw [frP $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).q12 (by omega) (by omega) l) | skip
  case' xBC => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).xBC (by omega) (by omega) l) | skip
  case' yC => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).yC (by omega) (by omega) l) | skip
  case' q6 => first | (intros; omega) | (intro _ _ l; rw [frP $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).q6 (by omega) (by omega) l) | skip
  case' q10 => first | (intros; omega) | (intro _ _ l; rw [frP $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).q10 (by omega) (by omega) l) | skip
  case' c1186 => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).c1186 (by omega) (by omega) l) | skip
  case' hC => first | (intros; omega) | (intro _ _ l; rw [fr32 $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).hC (by omega) (by omega) l) | skip
  case' q11 => first | (intros; omega) | (intro _ _ l; rw [frP $ar _ _ rfl]; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).q11 (by omega) (by omega) l) | skip
  case' xM => first | (intros; omega) | (intro _ _; (try simp only [$hp:ident, $hz:ident, $hc:ident]); exact ($h).xM (by omega) (by omega)) | skip))

/-- splits `Inv a' s` for a jump (the state is the same) -/
local macro "inv_same" h:ident : tactic => `(tactic| (
  refine ⟨by omega, ($h).zu, ?c1, ?c165, ?c166, ?c167, ?c168, ?c169, ?c2, ?c170, ?c171, ?c172, ?c173, ?c174, ?c175, ?c176, ?c177, ?c178, ?c179, ?q1, ?c180, ?c182, ?c14, ?c15, ?q2, ?q5, ?pos, ?i1378, ?i1359, ?i1379, ?lc, ?ltA, ?leB, ?ltC, ?xA, ?yA, ?hA, ?yB, ?hB, ?q12, ?xBC, ?yC, ?q6, ?q10, ?c1186, ?hC, ?q11, ?xM⟩
  case' c1 => first | (intros; omega) | (intro _ _ l; exact ($h).c1 (by omega) (by omega) l) | skip
  case' c165 => first | (intros; omega) | (intro _ _ l; exact ($h).c165 (by omega) (by omega) l) | skip
  case' c166 => first | (intros; omega) | (intro _ _ l; exact ($h).c166 (by omega) (by omega) l) | skip
  case' c167 => first | (intros; omega) | (intro _ _ l; exact ($h).c167 (by omega) (by omega) l) | skip
  case' c168 => first | (intros; omega) | (intro _ _ l; exact ($h).c168 (by omega) (by omega) l) | skip
  case' c169 => first | (intros; omega) | (intro _ _ l; exact ($h).c169 (by omega) (by omega) l) | skip
  case' c2 => first | (intros; omega) | (intro _ _ l; exact ($h).c2 (by omega) (by omega) l) | skip
  case' c170 => first | (intros; omega) | (intro _ _ l; exact ($h).c170 (by omega) (by omega) l) | skip
  case' c171 => first | (intros; omega) | (intro _ _ l; exact ($h).c171 (by omega) (by omega) l) | skip
  case' c172 => first | (intros; omega) | (intro _ _ l; exact ($h).c172 (by omega) (by omega) l) | skip
  case' c173 => first | (intros; omega) | (intro _ _ l; exact ($h).c173 (by omega) (by omega) l) | skip
  case' c174 => first | (intros; omega) | (intro _ _ l; exact ($h).c174 (by omega) (by omega) l) | skip
  case' c175 => first | (intros; omega) | (intro _ _ l; exact ($h).c175 (by omega) (by omega) l) | skip
  case' c176 => first | (intros; omega) | (intro _ _ l; exact ($h).c176 (by omega) (by omega) l) | skip
  case' c177 => first | (intros; omega) | (intro _ _ l; exact ($h).c177 (by omega) (by omega) l) | skip
  case' c178 => first | (intros; omega) | (intro _ _ l; exact ($h).c178 (by omega) (by omega) l) | skip
  case' c179 => first | (intros; omega) | (intro _ _ l; exact ($h).c179 (by omega) (by omega) l) | skip
  case' q1 => first | (intros; omega) | (intro _ _ l; exact ($h).q1 (by omega) (by omega) l) | skip
  case' c180 => first | (intros; omega) | (intro _ _ l; exact ($h).c180 (by omega) (by omega) l) | skip
  case' c182 => first | (intros; omega) | (intro _ _ l; exact ($h).c182 (by omega) (by omega) l) | skip
  case' c14 => first | (intros; omega) | (intro _ _ l; exact ($h).c14 (by omega) (by omega) l) | skip
  case' c15 => first | (intros; omega) | (intro _ _ l; exact ($h).c15 (by omega) (by omega) l) | skip
  case' q2 => first | (intros; omega) | (intro _ _ l; exact ($h).q2 (by omega) (by omega) l) | skip
  case' q5 => first | (intros; omega) | (intro _ _ l; exact ($h).q5 (by omega) (by omega) l) | skip
  case' pos => first | (intros; omega) | (intro _ _; exact ($h).pos (by omega) (by omega)) | skip
  case' i1378 => first | (intros; omega) | (intro _ _ l; exact ($h).i1378 (by omega) (by omega) l) | skip
  case' i1359 => first | (intros; omega) | (intro _ _ l; exact ($h).i1359 (by omega) (by omega) l) | skip
  case' i1379 => first | (intros; omega) | (intro _ _ l; exact ($h).i1379 (by omega) (by omega) l) | skip
  case' lc => first | (intros; omega) | (intro _ _ l; exact ($h).lc (by omega) (by omega) l) | skip
  case' ltA => first | (intros; omega) | (intro _ _; exact ($h).ltA (by omega) (by omega)) | skip
  case' leB => first | (intros; omega) | (intro _ _; exact ($h).leB (by omega) (by omega)) | skip
  case' ltC => first | (intros; omega) | (intro _ _; exact ($h).ltC (by omega) (by omega)) | skip
  case' xA => first | (intros; omega) | (intro _ _ l; exact ($h).xA (by omega) (by omega) l) | skip
  case' yA => first | (intros; omega) | (intro _ _ l; exact ($h).yA (by omega) (by omega) l) | skip
  case' hA => first | (intros; omega) | (intro _ _ l; exact ($h).hA (by omega) (by omega) l) | skip
  case' yB => first | (intros; omega) | (intro _ _ l; exact ($h).yB (by omega) (by omega) l) | skip
  case' hB => first | (intros; omega) | (intro _ _ l; exact ($h).hB (by omega) (by omega) l) | skip
  case' q12 => first | (intros; omega) | (intro _ _ l; exact ($h).q12 (by omega) (by omega) l) | skip
  case' xBC => first | (intros; omega) | (intro _ _ l; exact ($h).xBC (by omega) (by omega) l) | skip
  case' yC => first | (intros; omega) | (intro _ _ l; exact ($h).yC (by omega) (by omega) l) | skip
  case' q6 => first | (intros; omega) | (intro _ _ l; exact ($h).q6 (by omega) (by omega) l) | skip
  case' q10 => first | (intros; omega) | (intro _ _ l; exact ($h).q10 (by omega) (by omega) l) | skip
  case' c1186 => first | (intros; omega) | (intro _ _ l; exact ($h).c1186 (by omega) (by omega) l) | skip
  case' hC => first | (intros; omega) | (intro _ _ l; exact ($h).hC (by omega) (by omega) l) | skip
  case' q11 => first | (intros; omega) | (intro _ _ l; exact ($h).q11 (by omega) (by omega) l) | skip
  case' xM => first | (intros; omega) | (intro _ _; exact ($h).xM (by omega) (by omega)) | skip))

def Wf (a c k : Nat) : Nat :=
  if a ≤ 656 then 8589934592
  else if a ≤ 658 then 2 * (k - c) - 1
  else if a ≤ 670 then 2 * (k - c) + 1
  else if a ≤ 1863 then 2 * (k - c)
  else 0

def ep (a ec ec1 en : Nat) : Nat :=
  if a ≤ 656 then 0
  else if a ≤ 658 then ec1
  else if a ≤ 906 then ec
  else if a ≤ 959 then ec + 1
  else if a ≤ 1088 then ec + 2
  else if a ≤ 1146 then ec + 3
  else if a ≤ 1148 then ec + 4
  else if a ≤ 1150 then ec + 5
  else if a ≤ 1336 then ec + 6
  else if a ≤ 1369 then ec + 7
  else if a ≤ 1460 then ec + 8
  else if a ≤ 1518 then ec + 9
  else if a ≤ 1520 then ec + 10
  else if a ≤ 1522 then ec + 11
  else if a ≤ 1739 then ec + 12
  else if a ≤ 1760 then ec + 13
  else if a ≤ 1765 then ec + 14
  else if a ≤ 1786 then ec + 15
  else if a ≤ 1863 then ec + 16
  else if a ≤ 1866 then en
  else en + 1

theorem Wf_cases (a c k : Nat) :
    (a ≤ 656 ∧ Wf a c k = 8589934592) ∨ (656 < a ∧ a ≤ 658 ∧ Wf a c k = 2 * (k - c) - 1) ∨
    (658 < a ∧ a ≤ 670 ∧ Wf a c k = 2 * (k - c) + 1) ∨
    (670 < a ∧ a ≤ 1863 ∧ Wf a c k = 2 * (k - c)) ∨ (1863 < a ∧ Wf a c k = 0) := by
  unfold Wf
  repeat' split
  all_goals omega

theorem ep_cases (a ec ec1 en : Nat) :
    (a ≤ 656 ∧ ep a ec ec1 en = 0) ∨
    (656 < a ∧ a ≤ 658 ∧ ep a ec ec1 en = ec1) ∨
    (658 < a ∧ a ≤ 906 ∧ ep a ec ec1 en = ec) ∨
    (906 < a ∧ a ≤ 959 ∧ ep a ec ec1 en = ec + 1) ∨
    (959 < a ∧ a ≤ 1088 ∧ ep a ec ec1 en = ec + 2) ∨
    (1088 < a ∧ a ≤ 1146 ∧ ep a ec ec1 en = ec + 3) ∨
    (1146 < a ∧ a ≤ 1148 ∧ ep a ec ec1 en = ec + 4) ∨
    (1148 < a ∧ a ≤ 1150 ∧ ep a ec ec1 en = ec + 5) ∨
    (1150 < a ∧ a ≤ 1336 ∧ ep a ec ec1 en = ec + 6) ∨
    (1336 < a ∧ a ≤ 1369 ∧ ep a ec ec1 en = ec + 7) ∨
    (1369 < a ∧ a ≤ 1460 ∧ ep a ec ec1 en = ec + 8) ∨
    (1460 < a ∧ a ≤ 1518 ∧ ep a ec ec1 en = ec + 9) ∨
    (1518 < a ∧ a ≤ 1520 ∧ ep a ec ec1 en = ec + 10) ∨
    (1520 < a ∧ a ≤ 1522 ∧ ep a ec ec1 en = ec + 11) ∨
    (1522 < a ∧ a ≤ 1739 ∧ ep a ec ec1 en = ec + 12) ∨
    (1739 < a ∧ a ≤ 1760 ∧ ep a ec ec1 en = ec + 13) ∨
    (1760 < a ∧ a ≤ 1765 ∧ ep a ec ec1 en = ec + 14) ∨
    (1765 < a ∧ a ≤ 1786 ∧ ep a ec ec1 en = ec + 15) ∨
    (1786 < a ∧ a ≤ 1863 ∧ ep a ec ec1 en = ec + 16) ∨
    (1863 < a ∧ a ≤ 1866 ∧ ep a ec ec1 en = en) ∨
    (1866 < a ∧ ep a ec ec1 en = en + 1) := by
  unfold ep
  by_cases h0 : a ≤ 656
  · exact Or.inl ⟨h0, ite_eq_left h0⟩
  rw [ite_eq_right h0]; refine Or.inr ?_
  by_cases h1 : a ≤ 658
  · exact Or.inl ⟨by omega, h1, ite_eq_left h1⟩
  rw [ite_eq_right h1]; refine Or.inr ?_
  by_cases h2 : a ≤ 906
  · exact Or.inl ⟨by omega, h2, ite_eq_left h2⟩
  rw [ite_eq_right h2]; refine Or.inr ?_
  by_cases h3 : a ≤ 959
  · exact Or.inl ⟨by omega, h3, ite_eq_left h3⟩
  rw [ite_eq_right h3]; refine Or.inr ?_
  by_cases h4 : a ≤ 1088
  · exact Or.inl ⟨by omega, h4, ite_eq_left h4⟩
  rw [ite_eq_right h4]; refine Or.inr ?_
  by_cases h5 : a ≤ 1146
  · exact Or.inl ⟨by omega, h5, ite_eq_left h5⟩
  rw [ite_eq_right h5]; refine Or.inr ?_
  by_cases h6 : a ≤ 1148
  · exact Or.inl ⟨by omega, h6, ite_eq_left h6⟩
  rw [ite_eq_right h6]; refine Or.inr ?_
  by_cases h7 : a ≤ 1150
  · exact Or.inl ⟨by omega, h7, ite_eq_left h7⟩
  rw [ite_eq_right h7]; refine Or.inr ?_
  by_cases h8 : a ≤ 1336
  · exact Or.inl ⟨by omega, h8, ite_eq_left h8⟩
  rw [ite_eq_right h8]; refine Or.inr ?_
  by_cases h9 : a ≤ 1369
  · exact Or.inl ⟨by omega, h9, ite_eq_left h9⟩
  rw [ite_eq_right h9]; refine Or.inr ?_
  by_cases h10 : a ≤ 1460
  · exact Or.inl ⟨by omega, h10, ite_eq_left h10⟩
  rw [ite_eq_right h10]; refine Or.inr ?_
  by_cases h11 : a ≤ 1518
  · exact Or.inl ⟨by omega, h11, ite_eq_left h11⟩
  rw [ite_eq_right h11]; refine Or.inr ?_
  by_cases h12 : a ≤ 1520
  · exact Or.inl ⟨by omega, h12, ite_eq_left h12⟩
  rw [ite_eq_right h12]; refine Or.inr ?_
  by_cases h13 : a ≤ 1522
  · exact Or.inl ⟨by omega, h13, ite_eq_left h13⟩
  rw [ite_eq_right h13]; refine Or.inr ?_
  by_cases h14 : a ≤ 1739
  · exact Or.inl ⟨by omega, h14, ite_eq_left h14⟩
  rw [ite_eq_right h14]; refine Or.inr ?_
  by_cases h15 : a ≤ 1760
  · exact Or.inl ⟨by omega, h15, ite_eq_left h15⟩
  rw [ite_eq_right h15]; refine Or.inr ?_
  by_cases h16 : a ≤ 1765
  · exact Or.inl ⟨by omega, h16, ite_eq_left h16⟩
  rw [ite_eq_right h16]; refine Or.inr ?_
  by_cases h17 : a ≤ 1786
  · exact Or.inl ⟨by omega, h17, ite_eq_left h17⟩
  rw [ite_eq_right h17]; refine Or.inr ?_
  by_cases h18 : a ≤ 1863
  · exact Or.inl ⟨by omega, h18, ite_eq_left h18⟩
  rw [ite_eq_right h18]; refine Or.inr ?_
  by_cases h19 : a ≤ 1866
  · exact Or.inl ⟨by omega, h19, ite_eq_left h19⟩
  rw [ite_eq_right h19]; refine Or.inr ?_
  exact ⟨by omega, rfl⟩

def mu (a : Nat) (s : State) : Nat :=
  Wf a (cnt s).toNat (Nit s.params (zOf s)) * 2000 + (1868 - a) + 1

def epoch (a : Nat) (s : State) : Nat :=
  ep a (Ef (Mv s.params) (cnt s).toNat) (Ef (Mv s.params) ((cnt s).toNat + 1)) (Ef (Mv s.params) (Nit s.params (zOf s)))

def notEdge (a : Nat) : Prop :=
  a ≠ 656 ∧ a ≠ 658 ∧ a ≠ 670 ∧ a ≠ 906 ∧ a ≠ 959 ∧ a ≠ 1088 ∧ a ≠ 1146 ∧ a ≠ 1148 ∧ a ≠ 1150 ∧ a ≠ 1336 ∧ a ≠ 1369 ∧ a ≠ 1460 ∧ a ≠ 1518 ∧ a ≠ 1520 ∧ a ≠ 1522 ∧ a ≠ 1739 ∧ a ≠ 1760 ∧ a ≠ 1765 ∧ a ≠ 1786 ∧ a ≠ 1863 ∧ a ≠ 1866

theorem epoch_next {a : Nat} {s s' : State} (hp : s'.params = s.params) (hz : zOf s' = zOf s)
    (hc : cnt s' = cnt s) (hn : notEdge a) : epoch (a + 1) s' = epoch a s := by
  unfold notEdge at hn
  simp only [epoch, hc, hp, hz]
  generalize Ef (Mv s.params) (cnt s).toNat = ec
  generalize Ef (Mv s.params) ((cnt s).toNat + 1) = ec1
  generalize Ef (Mv s.params) (Nit s.params (zOf s)) = en
  have h1 := ep_cases a ec ec1 en
  have h2 := ep_cases (a + 1) ec ec1 en
  omega

theorem mu_next {a : Nat} {s s' : State} (hp : s'.params = s.params) (hz : zOf s' = zOf s)
    (hc : cnt s' = cnt s) (hn : notEdge a) (hl : a < 1868) : mu (a + 1) s' < mu a s := by
  unfold notEdge at hn
  simp only [mu, hc, hp, hz]
  have h1 := Wf_cases a (cnt s).toNat (Nit s.params (zOf s))
  have h2 := Wf_cases (a + 1) (cnt s).toNat (Nit s.params (zOf s))
  omega

def fpOK (i : Instr) : Bool :=
  (tr32.all fun r => !i.wr32 ⟨r⟩) && (trP.all fun p => !i.wrP ⟨p⟩)

theorem fpEq_of (ar : Arith) (i : Instr) (s : State) (h : fpOK i = true) : FpEq s (step ar i s) := by
  simp only [fpOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  refine ⟨step_params ar i s, special_step ar i s, fun r hr l => ?_, fun p hp l => ?_⟩
  · exact fr32 ar i _ (h.1 r (by simpa using hr)) s l
  · exact frP ar i _ (h.2 p (by simpa using hp)) s l

def spList : List Nat :=
  [8, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 107, 108, 111, 193, 270, 277, 575, 655, 656, 658, 659, 660, 669, 670, 672, 673, 906, 959, 1088, 1146, 1148, 1150, 1336, 1369, 1460, 1518, 1520, 1522, 1567, 1568, 1569, 1648, 1649, 1739, 1760, 1765, 1786, 1863, 1866, 1867]

def barList : List Nat := [906, 959, 1088, 1146, 1148, 1150, 1336, 1369, 1460, 1518, 1520, 1522, 1739, 1760, 1765, 1786, 1866]

def chkA (a : Nat) (i : Instr) : Bool :=
  (spList.contains a || (i.plain && fpOK i)) && (!i.isBar || barList.contains a)

theorem chkA_all : allIdx chkA 0 flashAttention = true := by decide +kernel

theorem chkA_get {a : Nat} {i : Instr} (h : flashAttention[a]? = some i) : chkA a i = true := by
  have := allIdx_get flashAttention 0 chkA_all a i h
  simpa using this

/-- result of a step of the certificate -/
def Good (ar : Arith) (a : Nat) (s : State) : Prop :=
  ∃ p s', warpStep ar flashAttention a s = some (p, s') ∧
    match p.status with
    | Status.running => Inv p.pc s' ∧ epoch p.pc s' = epoch a s ∧ mu p.pc s' < mu a s
    | Status.waiting => Inv (a + 1) s ∧ epoch (a + 1) s = epoch a s + 1 ∧ mu (a + 1) s < mu a s
    | Status.done => 0 < mu a s

theorem good_next (ar : Arith) {a : Nat} {s : State} {i : Instr} (hk : flashAttention[a]? = some i)
    (hp : i.plain = true)
    (h : Inv (a + 1) (step ar i s) ∧ epoch (a + 1) (step ar i s) = epoch a s ∧
      mu (a + 1) (step ar i s) < mu a s) : Good ar a s :=
  ⟨⟨a + 1, Status.running⟩, step ar i s, warpStep_next hk (control_plain i _ hp), h⟩

theorem good_next' (ar : Arith) {a : Nat} {s : State} {i : Instr} (hk : flashAttention[a]? = some i)
    (hc : i.control s.warp = some Control.next)
    (h : Inv (a + 1) (step ar i s) ∧ epoch (a + 1) (step ar i s) = epoch a s ∧
      mu (a + 1) (step ar i s) < mu a s) : Good ar a s :=
  ⟨⟨a + 1, Status.running⟩, step ar i s, warpStep_next hk hc, h⟩

theorem good_jump (ar : Arith) {a a' : Nat} {s : State} {i : Instr} {t : Label}
    (hk : flashAttention[a]? = some i) (hc : i.control s.warp = some (Control.jump t))
    (hf : findLabel flashAttention t = some a')
    (h : Inv a' s ∧ epoch a' s = epoch a s ∧ mu a' s < mu a s) : Good ar a s :=
  ⟨⟨a', Status.running⟩, s, warpStep_jump hk hc hf, h⟩

theorem good_bar (ar : Arith) {a k : Nat} {s : State} (hk : flashAttention[a]? = some (bar_sync k))
    (h : Inv (a + 1) s ∧ epoch (a + 1) s = epoch a s + 1 ∧ mu (a + 1) s < mu a s) : Good ar a s :=
  ⟨⟨a, Status.waiting⟩, s, warpStep_sync hk (control_bar k _), h⟩

/-- step of an instruction that writes one register of the invariant (not the loop counter) -/
theorem good_pure (ar : Arith) {a : Nat} {s : State} {i : Instr} (hk : flashAttention[a]? = some i)
    (hpl : i.plain = true) (hw : i.wr32 ⟨1379⟩ = false) (hn : notEdge a) (hl : a < 1868)
    (hinv : (step ar i s).params = s.params → zOf (step ar i s) = zOf s →
      cnt (step ar i s) = cnt s → Inv (a + 1) (step ar i s)) : Good ar a s :=
  have hp := step_params ar i s
  have hz := zOf_step ar i s
  have hc : cnt (step ar i s) = cnt s := fr32 ar i ⟨1379⟩ hw s 0
  good_next ar hk hpl ⟨hinv hp hz hc, epoch_next hp hz hc hn, mu_next hp hz hc hn hl⟩

theorem k8 : flashAttention[8]? = some (mov_u32 ⟨1⟩ (.special .ctaidZ)) := rfl
theorem k13 : flashAttention[13]? = some (ld_param_b32 ⟨165⟩ 10) := rfl
theorem k14 : flashAttention[14]? = some (add_s32 ⟨166⟩ (.reg ⟨165⟩) (.imm 63)) := rfl
theorem k15 : flashAttention[15]? = some (shr_s32 ⟨167⟩ (.reg ⟨166⟩) (.imm 31)) := rfl
theorem k16 : flashAttention[16]? = some (shr_u32 ⟨168⟩ (.reg ⟨167⟩) (.imm 26)) := rfl
theorem k17 : flashAttention[17]? = some (add_s32 ⟨169⟩ (.reg ⟨166⟩) (.reg ⟨168⟩)) := rfl
theorem k18 : flashAttention[18]? = some (shr_s32 ⟨2⟩ (.reg ⟨169⟩) (.imm 6)) := rfl
theorem k19 : flashAttention[19]? = some (mul_hi_s32 ⟨170⟩ (.reg ⟨166⟩) (.imm 1272582903)) := rfl
theorem k20 : flashAttention[20]? = some (shr_u32 ⟨171⟩ (.reg ⟨170⟩) (.imm 31)) := rfl
theorem k21 : flashAttention[21]? = some (shr_s32 ⟨172⟩ (.reg ⟨170⟩) (.imm 11)) := rfl
theorem k22 : flashAttention[22]? = some (add_s32 ⟨173⟩ (.reg ⟨172⟩) (.reg ⟨171⟩)) := rfl
theorem k23 : flashAttention[23]? = some (mul_hi_s32 ⟨174⟩ (.reg ⟨2⟩) (.imm 1272582903)) := rfl
theorem k24 : flashAttention[24]? = some (shr_u32 ⟨175⟩ (.reg ⟨174⟩) (.imm 31)) := rfl
theorem k25 : flashAttention[25]? = some (shr_s32 ⟨176⟩ (.reg ⟨174⟩) (.imm 5)) := rfl
theorem k26 : flashAttention[26]? = some (add_s32 ⟨177⟩ (.reg ⟨176⟩) (.reg ⟨175⟩)) := rfl
theorem k27 : flashAttention[27]? = some (mul_lo_s32 ⟨178⟩ (.reg ⟨177⟩) (.imm 108)) := rfl
theorem k28 : flashAttention[28]? = some (sub_s32 ⟨179⟩ (.reg ⟨2⟩) (.reg ⟨178⟩)) := rfl
theorem k29 : flashAttention[29]? = some (setp_lt_s32 ⟨1⟩ (.reg ⟨1⟩) (.reg ⟨179⟩)) := rfl
theorem k30 : flashAttention[30]? = some (selp_b32 ⟨180⟩ (.imm 1) (.imm 0) ⟨1⟩) := rfl
theorem k31 : flashAttention[31]? = some (add_s32 ⟨182⟩ (.reg ⟨173⟩) (.reg ⟨180⟩)) := rfl
theorem k107 : flashAttention[107]? = some (mul_lo_s32 ⟨14⟩ (.reg ⟨182⟩) (.reg ⟨2⟩)) := rfl
theorem k108 : flashAttention[108]? = some (add_s32 ⟨15⟩ (.reg ⟨2⟩) (.imm 4294967295)) := rfl
theorem k111 : flashAttention[111]? = some (setp_lt_s32 ⟨2⟩ (.reg ⟨14⟩) (.imm 1)) := rfl
theorem k193 : flashAttention[193]? = some (setp_ne_b32 ⟨5⟩ (.reg ⟨15⟩) (.imm 0)) := rfl
theorem k277 : flashAttention[277]? = some (selp_b32 ⟨1378⟩ (.imm 1) (.imm 0) ⟨5⟩) := rfl
theorem k575 : flashAttention[575]? = some (mov_b32 ⟨1359⟩ (.imm 0)) := rfl
theorem k659 : flashAttention[659]? = some (setp_ne_b32 ⟨12⟩ (.reg ⟨14⟩) (.reg ⟨1379⟩)) := rfl
theorem k660 : flashAttention[660]? = some (mov_b32 ⟨1359⟩ (.reg ⟨1378⟩)) := rfl
theorem k669 : flashAttention[669]? = some (mov_b32 ⟨1378⟩ (.reg ⟨89⟩)) := rfl
theorem k672 : flashAttention[672]? = some (setp_ne_b32 ⟨6⟩ (.reg ⟨1359⟩) (.imm 0)) := rfl
theorem k1567 : flashAttention[1567]? = some (setp_eq_b32 ⟨10⟩ (.reg ⟨1378⟩) (.reg ⟨15⟩)) := rfl
theorem k1568 : flashAttention[1568]? = some (add_s32 ⟨1186⟩ (.reg ⟨1378⟩) (.imm 1)) := rfl
theorem k1569 : flashAttention[1569]? = some (selp_b32 ⟨89⟩ (.imm 0) (.reg ⟨1186⟩) ⟨10⟩) := rfl
theorem k1648 : flashAttention[1648]? = some (setp_ne_b32 ⟨11⟩ (.reg ⟨1359⟩) (.reg ⟨15⟩)) := rfl
theorem k270 : flashAttention[270]? = some (guard ⟨2⟩ (bra ⟨7⟩)) := rfl
theorem k655 : flashAttention[655]? = some (mov_b32 ⟨1379⟩ (.reg ⟨1359⟩)) := rfl
theorem k656 : flashAttention[656]? = some (bra_uni ⟨2⟩) := rfl
theorem k658 : flashAttention[658]? = some (add_s32 ⟨1379⟩ (.reg ⟨1379⟩) (.imm 1)) := rfl
theorem k670 : flashAttention[670]? = some (guard_not ⟨12⟩ (bra ⟨7⟩)) := rfl
theorem k673 : flashAttention[673]? = some (guard ⟨6⟩ (bra ⟨4⟩)) := rfl
theorem k1649 : flashAttention[1649]? = some (guard ⟨11⟩ (bra ⟨6⟩)) := rfl
theorem k1863 : flashAttention[1863]? = some (bra_uni ⟨6⟩) := rfl
theorem k1867 : flashAttention[1867]? = some (ret) := rfl
theorem k906 : flashAttention[906]? = some (bar_sync 0) := rfl
theorem k959 : flashAttention[959]? = some (bar_sync 0) := rfl
theorem k1088 : flashAttention[1088]? = some (bar_sync 0) := rfl
theorem k1146 : flashAttention[1146]? = some (bar_sync 0) := rfl
theorem k1148 : flashAttention[1148]? = some (bar_sync 0) := rfl
theorem k1150 : flashAttention[1150]? = some (bar_sync 0) := rfl
theorem k1336 : flashAttention[1336]? = some (bar_sync 0) := rfl
theorem k1369 : flashAttention[1369]? = some (bar_sync 0) := rfl
theorem k1460 : flashAttention[1460]? = some (bar_sync 0) := rfl
theorem k1518 : flashAttention[1518]? = some (bar_sync 0) := rfl
theorem k1520 : flashAttention[1520]? = some (bar_sync 0) := rfl
theorem k1522 : flashAttention[1522]? = some (bar_sync 0) := rfl
theorem k1739 : flashAttention[1739]? = some (bar_sync 0) := rfl
theorem k1760 : flashAttention[1760]? = some (bar_sync 0) := rfl
theorem k1765 : flashAttention[1765]? = some (bar_sync 0) := rfl
theorem k1786 : flashAttention[1786]? = some (bar_sync 0) := rfl
theorem k1866 : flashAttention[1866]? = some (bar_sync 0) := rfl
theorem lbl2 : findLabel flashAttention ⟨2⟩ = some 671 := by decide +kernel
theorem lbl4 : findLabel flashAttention ⟨4⟩ = some 900 := by decide +kernel
theorem lbl6 : findLabel flashAttention ⟨6⟩ = some 657 := by decide +kernel
theorem lbl7 : findLabel flashAttention ⟨7⟩ = some 1864 := by decide +kernel

theorem g8 (ar : Arith) (s : State) (h : Inv 8 s) : Good ar 8 s := by
  refine good_pure ar k8 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c1 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, MovSrc32.read, h.zu l]

theorem g13 (ar : Arith) (s : State) (h : Inv 13 s) : Good ar 13 s := by
  refine good_pure ar k13 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c165 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read]

theorem g14 (ar : Arith) (s : State) (h : Inv 14 s) : Good ar 14 s := by
  refine good_pure ar k14 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c166 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c165 (by omega) (by omega) l, v166]

theorem g15 (ar : Arith) (s : State) (h : Inv 15 s) : Good ar 15 s := by
  refine good_pure ar k15 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c167 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c166 (by omega) (by omega) l, v167]

theorem g16 (ar : Arith) (s : State) (h : Inv 16 s) : Good ar 16 s := by
  refine good_pure ar k16 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c168 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c167 (by omega) (by omega) l, v168]

theorem g17 (ar : Arith) (s : State) (h : Inv 17 s) : Good ar 17 s := by
  refine good_pure ar k17 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c169 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c166 (by omega) (by omega) l, h.c168 (by omega) (by omega) l, v169]

theorem g18 (ar : Arith) (s : State) (h : Inv 18 s) : Good ar 18 s := by
  refine good_pure ar k18 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c2 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c169 (by omega) (by omega) l, v2]

theorem g19 (ar : Arith) (s : State) (h : Inv 19 s) : Good ar 19 s := by
  refine good_pure ar k19 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c170 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c166 (by omega) (by omega) l, v170]

theorem g20 (ar : Arith) (s : State) (h : Inv 20 s) : Good ar 20 s := by
  refine good_pure ar k20 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c171 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c170 (by omega) (by omega) l, v171]

theorem g21 (ar : Arith) (s : State) (h : Inv 21 s) : Good ar 21 s := by
  refine good_pure ar k21 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c172 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c170 (by omega) (by omega) l, v172]

theorem g22 (ar : Arith) (s : State) (h : Inv 22 s) : Good ar 22 s := by
  refine good_pure ar k22 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c173 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c172 (by omega) (by omega) l, h.c171 (by omega) (by omega) l, v173]

theorem g23 (ar : Arith) (s : State) (h : Inv 23 s) : Good ar 23 s := by
  refine good_pure ar k23 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c174 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c2 (by omega) (by omega) l, v174]

theorem g24 (ar : Arith) (s : State) (h : Inv 24 s) : Good ar 24 s := by
  refine good_pure ar k24 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c175 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c174 (by omega) (by omega) l, v175]

theorem g25 (ar : Arith) (s : State) (h : Inv 25 s) : Good ar 25 s := by
  refine good_pure ar k25 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c176 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c174 (by omega) (by omega) l, v176]

theorem g26 (ar : Arith) (s : State) (h : Inv 26 s) : Good ar 26 s := by
  refine good_pure ar k26 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c177 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c176 (by omega) (by omega) l, h.c175 (by omega) (by omega) l, v177]

theorem g27 (ar : Arith) (s : State) (h : Inv 27 s) : Good ar 27 s := by
  refine good_pure ar k27 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c178 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c177 (by omega) (by omega) l, v178]

theorem g28 (ar : Arith) (s : State) (h : Inv 28 s) : Good ar 28 s := by
  refine good_pure ar k28 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c179 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c2 (by omega) (by omega) l, h.c178 (by omega) (by omega) l, v179]

theorem g29 (ar : Arith) (s : State) (h : Inv 29 s) : Good ar 29 s := by
  refine good_pure ar k29 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case q1 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c1 (by omega) (by omega) l, h.c179 (by omega) (by omega) l]

theorem g30 (ar : Arith) (s : State) (h : Inv 30 s) : Good ar 30 s := by
  refine good_pure ar k30 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c180 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.q1 (by omega) (by omega) l, v180]

theorem g31 (ar : Arith) (s : State) (h : Inv 31 s) : Good ar 31 s := by
  refine good_pure ar k31 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c182 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c173 (by omega) (by omega) l, h.c180 (by omega) (by omega) l, v182]

theorem g107 (ar : Arith) (s : State) (h : Inv 107 s) : Good ar 107 s := by
  refine good_pure ar k107 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c14 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c182 (by omega) (by omega) l, h.c2 (by omega) (by omega) l, Nv]

theorem g108 (ar : Arith) (s : State) (h : Inv 108 s) : Good ar 108 s := by
  refine good_pure ar k108 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c15 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c2 (by omega) (by omega) l, Mv]

theorem g111 (ar : Arith) (s : State) (h : Inv 111 s) : Good ar 111 s := by
  refine good_pure ar k111 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case q2 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c14 (by omega) (by omega) l]

theorem g193 (ar : Arith) (s : State) (h : Inv 193 s) : Good ar 193 s := by
  refine good_pure ar k193 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case q5 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c15 (by omega) (by omega) l]

theorem g277 (ar : Arith) (s : State) (h : Inv 277 s) : Good ar 277 s := by
  refine good_pure ar k277 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case i1378 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.q5 (by omega) (by omega) l, yS]

theorem g575 (ar : Arith) (s : State) (h : Inv 575 s) : Good ar 575 s := by
  refine good_pure ar k575 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case i1359 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read]

theorem g659 (ar : Arith) (s : State) (h : Inv 659 s) : Good ar 659 s := by
  refine good_pure ar k659 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case q12 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.c14 (by omega) (by omega) l, h.lc (by omega) (by omega) l]

theorem g660 (ar : Arith) (s : State) (h : Inv 660 s) : Good ar 660 s := by
  refine good_pure ar k660 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case xBC =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.yB (by omega) (by omega) l]

theorem g669 (ar : Arith) (s : State) (h : Inv 669 s) : Good ar 669 s := by
  refine good_pure ar k669 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case yC =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.hB (by omega) (by omega) l]

theorem g672 (ar : Arith) (s : State) (h : Inv 672 s) : Good ar 672 s := by
  refine good_pure ar k672 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case q6 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.xBC (by omega) (by omega) l]

theorem g1567 (ar : Arith) (s : State) (h : Inv 1567 s) : Good ar 1567 s := by
  refine good_pure ar k1567 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case q10 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.yC (by omega) (by omega) l, h.c15 (by omega) (by omega) l]

theorem g1568 (ar : Arith) (s : State) (h : Inv 1568 s) : Good ar 1568 s := by
  refine good_pure ar k1568 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case c1186 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.yC (by omega) (by omega) l]

theorem g1569 (ar : Arith) (s : State) (h : Inv 1569 s) : Good ar 1569 s := by
  refine good_pure ar k1569 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case hC =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.q10 (by omega) (by omega) l, h.c1186 (by omega) (by omega) l, yS]

theorem g1648 (ar : Arith) (s : State) (h : Inv 1648 s) : Good ar 1648 s := by
  refine good_pure ar k1648 rfl rfl (by unfold notEdge; omega) (by omega) (fun hp hz hc => ?_)
  inv_step h hp hz hc ar
  case q11 =>
    intro _ _ l
    (try simp only [hp, hz, hc])
    simp [step, stepActive, onActive, Src.read, h.xBC (by omega) (by omega) l, h.c15 (by omega) (by omega) l]

theorem g270 (ar : Arith) (s : State) (h : Inv 270 s) : Good ar 270 s := by
  have hctl := control_guard_bra ⟨2⟩ ⟨7⟩ s.warp _ (h.q2 (by omega) (by omega))
  cases hb : (Nv s.params (zOf s)).slt 1 with
  | true =>
    rw [hb] at hctl
    refine good_jump ar k270 hctl lbl7 ⟨?_, ?_, ?_⟩
    · inv_same h
    · (simp [epoch, ep, Nit_of_true hb, Ef] <;> omega)
    · (simp [mu, Wf] <;> omega)
  | false =>
    rw [hb] at hctl
    have hs : step ar (guard ⟨2⟩ (bra ⟨7⟩)) s = s := rfl
    refine good_next' ar k270 hctl ?_
    rw [hs]
    refine ⟨?_, ?_, ?_⟩
    · inv_same h
    · (simp [epoch, ep] <;> omega)
    · (simp [mu, Wf] <;> omega)

theorem g655 (ar : Arith) (s : State) (h : Inv 655 s) : Good ar 655 s := by
  have hp := step_params ar (mov_b32 ⟨1379⟩ (.reg ⟨1359⟩)) s
  have hz := zOf_step ar (mov_b32 ⟨1379⟩ (.reg ⟨1359⟩)) s
  have hc : cnt (step ar (mov_b32 ⟨1379⟩ (.reg ⟨1359⟩)) s) = 0 := by
    simp [cnt, step, stepActive, onActive, Src.read, h.i1359 (by omega) (by omega) 0]
  refine good_next ar k655 rfl ⟨?_, ?_, ?_⟩
  · inv_step h hp hz hc ar
    case i1379 =>
      intro _ _ l
      simp [step, stepActive, onActive, Src.read, h.i1359 (by omega) (by omega) l]
  · (simp [epoch, ep] <;> omega)
  · (simp [mu, Wf] <;> omega)

theorem g656 (ar : Arith) (s : State) (h : Inv 656 s) : Good ar 656 s := by
  have hc0 : cnt s = 0 := h.i1379 (by omega) (by omega) 0
  have hpos := h.pos (by omega) (by omega)
  have hN := Nit_pos hpos
  have hNlt := Nit_lt s.params (zOf s)
  refine good_jump ar k656 (control_bra_uni _ _) lbl2 ⟨?_, ?_, ?_⟩
  · inv_same h
    case lc => intro _ _ l; rw [hc0]; exact h.i1379 (by omega) (by omega) l
    case ltC => intro _ _; rw [hc0]; exact hN
    case xBC => intro _ _ l; rw [hc0]; exact h.i1359 (by omega) (by omega) l
    case yC => intro _ _ l; rw [hc0]; exact h.i1378 (by omega) (by omega) l
  · (simp [epoch, ep, hc0, Ef] <;> omega)
  · (simp [mu, Wf, hc0] <;> omega)

theorem g658 (ar : Arith) (s : State) (h : Inv 658 s) : Good ar 658 s := by
  have hp := step_params ar (add_s32 ⟨1379⟩ (.reg ⟨1379⟩) (.imm 1)) s
  have hz := zOf_step ar (add_s32 ⟨1379⟩ (.reg ⟨1379⟩) (.imm 1)) s
  have eff : ∀ l, ((step ar (add_s32 ⟨1379⟩ (.reg ⟨1379⟩) (.imm 1)) s).warp l).r32 ⟨1379⟩ =
      cnt s + 1 := by
    intro l
    simp [step, stepActive, onActive, Src.read, h.lc (by omega) (by omega) l]
  have hc : cnt (step ar (add_s32 ⟨1379⟩ (.reg ⟨1379⟩) (.imm 1)) s) = cnt s + 1 := eff 0
  have hlt := h.ltA (by omega) (by omega)
  have hNlt := Nit_lt s.params (zOf s)
  have hn : (cnt s + 1).toNat = (cnt s).toNat + 1 := by
    rw [BitVec.toNat_add]; simp; omega
  refine good_next ar k658 rfl ⟨?_, ?_, ?_⟩
  · inv_step h hp hz hc ar
    case lc => intro _ _ l; rw [eff l, hc]
    case leB => intro _ _; rw [hc, hn, hp, hz]; omega
    case yB => intro _ _ l; rw [fr32 ar _ _ rfl, hc, hn, hp]; exact h.yA (by omega) (by omega) l
    case hB => intro _ _ l; rw [fr32 ar _ _ rfl, hc, hn, hp]; exact h.hA (by omega) (by omega) l
  · simp only [epoch, hc, hn, hp, hz]; (simp [ep] <;> omega)
  · simp only [mu, hc, hn, hp, hz]; (simp [Wf] <;> omega)

theorem g670 (ar : Arith) (s : State) (h : Inv 670 s) : Good ar 670 s := by
  have hctl := control_guard_not_bra ⟨12⟩ ⟨7⟩ s.warp _ (h.q12 (by omega) (by omega))
  have hle := h.leB (by omega) (by omega)
  have hNit := Nit_of_false (h.pos (by omega) (by omega))
  cases hb : (Nv s.params (zOf s) != cnt s) with
  | true =>
    rw [hb] at hctl
    have hne : Nv s.params (zOf s) ≠ cnt s := by simpa using hb
    have hne' : (Nv s.params (zOf s)).toNat ≠ (cnt s).toNat := fun e => hne (BitVec.eq_of_toNat_eq e)
    have hs : step ar (guard_not ⟨12⟩ (bra ⟨7⟩)) s = s := rfl
    refine good_next' ar k670 hctl ?_
    rw [hs]
    refine ⟨?_, ?_, ?_⟩
    · inv_same h
    · (simp [epoch, ep] <;> omega)
    · (simp [mu, Wf] <;> omega)
  | false =>
    rw [hb] at hctl
    have heq : Nv s.params (zOf s) = cnt s := by simpa using hb
    refine good_jump ar k670 hctl lbl7 ⟨?_, ?_, ?_⟩
    · inv_same h
    · (simp [epoch, ep, hNit, heq] <;> omega)
    · (simp [mu, Wf] <;> omega)

theorem g673 (ar : Arith) (s : State) (h : Inv 673 s) : Good ar 673 s := by
  have hctl := control_guard_bra ⟨6⟩ ⟨4⟩ s.warp _ (h.q6 (by omega) (by omega))
  cases hb : (xS (Mv s.params) (cnt s).toNat != 0) with
  | true =>
    rw [hb] at hctl
    refine good_jump ar k673 hctl lbl4 ⟨?_, ?_, ?_⟩
    · inv_same h
    · (simp [epoch, ep] <;> omega)
    · (simp [mu, Wf] <;> omega)
  | false =>
    rw [hb] at hctl
    have hs : step ar (guard ⟨6⟩ (bra ⟨4⟩)) s = s := rfl
    refine good_next' ar k673 hctl ?_
    rw [hs]
    refine ⟨?_, ?_, ?_⟩
    · inv_same h
    · (simp [epoch, ep] <;> omega)
    · (simp [mu, Wf] <;> omega)

theorem g1649 (ar : Arith) (s : State) (h : Inv 1649 s) : Good ar 1649 s := by
  have hctl := control_guard_bra ⟨11⟩ ⟨6⟩ s.warp _ (h.q11 (by omega) (by omega))
  have hlt := h.ltC (by omega) (by omega)
  cases hb : (xS (Mv s.params) (cnt s).toNat != Mv s.params) with
  | true =>
    rw [hb] at hctl
    refine good_jump ar k1649 hctl lbl6 ⟨?_, ?_, ?_⟩
    · inv_same h
      case xA => intro _ _ l; exact h.xBC (by omega) (by omega) l
      case yA => intro _ _ l; exact h.yC (by omega) (by omega) l
      case hA => intro _ _ l; exact h.hC (by omega) (by omega) l
    · (simp [epoch, ep, Ef_succ_12 _ _ hb] <;> omega)
    · (simp [mu, Wf] <;> omega)
  | false =>
    rw [hb] at hctl
    have hs : step ar (guard ⟨11⟩ (bra ⟨6⟩)) s = s := rfl
    refine good_next' ar k1649 hctl ?_
    rw [hs]
    refine ⟨?_, ?_, ?_⟩
    · inv_same h
    · (simp [epoch, ep] <;> omega)
    · (simp [mu, Wf] <;> omega)

theorem g1863 (ar : Arith) (s : State) (h : Inv 1863 s) : Good ar 1863 s := by
  have hlt := h.ltC (by omega) (by omega)
  have hxm := h.xM (by omega) (by omega)
  refine good_jump ar k1863 (control_bra_uni _ _) lbl6 ⟨?_, ?_, ?_⟩
  · inv_same h
    case xA => intro _ _ l; exact h.xBC (by omega) (by omega) l
    case yA => intro _ _ l; exact h.yC (by omega) (by omega) l
    case hA => intro _ _ l; exact h.hC (by omega) (by omega) l
  · (simp [epoch, ep, Ef_succ_16 _ _ hxm] <;> omega)
  · (simp [mu, Wf] <;> omega)

theorem gbar (ar : Arith) (a : Nat) (s : State) (h : Inv a s)
    (hk : flashAttention[a]? = some (bar_sync 0)) (ha : a ∈ barList) : Good ar a s := by
  simp [barList] at ha
  refine good_bar ar hk ⟨h.next (by unfold notLo; omega) (by omega), ?_, ?_⟩
  · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> (simp [epoch, ep] <;> omega)
  · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> (simp [mu, Wf] <;> omega)

theorem g1867 (ar : Arith) (s : State) : Good ar 1867 s :=
  ⟨⟨1867, Status.done⟩, s, warpStep_stop k1867 (control_ret _), by simp [mu]⟩


theorem good (ar : Arith) (a : Nat) (s : State) (h : Inv a s) : Good ar a s := by
  by_cases hsp : spList.contains a = true
  · simp [spList] at hsp
    rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact g8 ar s h
    · exact g13 ar s h
    · exact g14 ar s h
    · exact g15 ar s h
    · exact g16 ar s h
    · exact g17 ar s h
    · exact g18 ar s h
    · exact g19 ar s h
    · exact g20 ar s h
    · exact g21 ar s h
    · exact g22 ar s h
    · exact g23 ar s h
    · exact g24 ar s h
    · exact g25 ar s h
    · exact g26 ar s h
    · exact g27 ar s h
    · exact g28 ar s h
    · exact g29 ar s h
    · exact g30 ar s h
    · exact g31 ar s h
    · exact g107 ar s h
    · exact g108 ar s h
    · exact g111 ar s h
    · exact g193 ar s h
    · exact g270 ar s h
    · exact g277 ar s h
    · exact g575 ar s h
    · exact g655 ar s h
    · exact g656 ar s h
    · exact g658 ar s h
    · exact g659 ar s h
    · exact g660 ar s h
    · exact g669 ar s h
    · exact g670 ar s h
    · exact g672 ar s h
    · exact g673 ar s h
    · exact gbar ar _ s h k906 (by simp [barList])
    · exact gbar ar _ s h k959 (by simp [barList])
    · exact gbar ar _ s h k1088 (by simp [barList])
    · exact gbar ar _ s h k1146 (by simp [barList])
    · exact gbar ar _ s h k1148 (by simp [barList])
    · exact gbar ar _ s h k1150 (by simp [barList])
    · exact gbar ar _ s h k1336 (by simp [barList])
    · exact gbar ar _ s h k1369 (by simp [barList])
    · exact gbar ar _ s h k1460 (by simp [barList])
    · exact gbar ar _ s h k1518 (by simp [barList])
    · exact gbar ar _ s h k1520 (by simp [barList])
    · exact gbar ar _ s h k1522 (by simp [barList])
    · exact g1567 ar s h
    · exact g1568 ar s h
    · exact g1569 ar s h
    · exact g1648 ar s h
    · exact g1649 ar s h
    · exact gbar ar _ s h k1739 (by simp [barList])
    · exact gbar ar _ s h k1760 (by simp [barList])
    · exact gbar ar _ s h k1765 (by simp [barList])
    · exact gbar ar _ s h k1786 (by simp [barList])
    · exact g1863 ar s h
    · exact gbar ar _ s h k1866 (by simp [barList])
    · exact g1867 ar s
  · have hlt := h.lt
    have hk : flashAttention[a]? = some flashAttention[a] :=
      List.getElem?_eq_getElem (by rw [flashAttention_length]; exact hlt)
    have hc := chkA_get hk
    simp only [chkA, Bool.and_eq_true, Bool.or_eq_true, hsp] at hc
    have hc1 := hc.1.resolve_left (by decide)
    simp [spList] at hsp
    have e := fpEq_of ar _ s hc1.2
    exact good_next ar hk hc1.1 ⟨(h.frame e).next (by unfold notLo; omega) (by omega),
      epoch_next e.par e.zo e.cnt (by unfold notEdge; omega),
      mu_next e.par e.zo e.cnt (by unfold notEdge; omega) hlt⟩

theorem bar_of_sync {a : Nat} {w : WarpState} (h : atSync flashAttention a w) : a ∈ barList := by
  obtain ⟨i, hk, hc⟩ := h
  have h1 := chkA_get hk
  have h2 := control_sync_isBar i w hc
  simp only [chkA, Bool.and_eq_true, Bool.or_eq_true, h2, Bool.not_true] at h1
  simpa using h1.2

theorem ep_bar {a : Nat} {s : State} (h : Inv a s) (ha : a ∈ barList) :
    (a = 1866 ∧ epoch a s = Ef (Mv s.params) (Nit s.params (zOf s))) ∨
    ((cnt s).toNat < Nit s.params (zOf s) ∧ ∃ j,
      epoch a s = Ef (Mv s.params) (cnt s).toNat + j ∧
      Ef (Mv s.params) (cnt s).toNat + j < Ef (Mv s.params) ((cnt s).toNat + 1) ∧
      ((a = 906 ∧ j = 0) ∨ (a = 959 ∧ j = 1) ∨ (a = 1088 ∧ j = 2) ∨ (a = 1146 ∧ j = 3) ∨ (a = 1148 ∧ j = 4) ∨ (a = 1150 ∧ j = 5) ∨ (a = 1336 ∧ j = 6) ∨ (a = 1369 ∧ j = 7) ∨ (a = 1460 ∧ j = 8) ∨ (a = 1518 ∧ j = 9) ∨ (a = 1520 ∧ j = 10) ∨ (a = 1522 ∧ j = 11) ∨ (a = 1739 ∧ j = 12) ∨ (a = 1760 ∧ j = 13) ∨ (a = 1765 ∧ j = 14) ∨ (a = 1786 ∧ j = 15))) := by
  have hge := Ef_succ_ge (Mv s.params) (cnt s).toNat
  simp [barList] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · right; exact ⟨h.ltC (by omega) (by omega), 0, by simp [epoch, ep], by omega, by decide⟩
  · right; exact ⟨h.ltC (by omega) (by omega), 1, by simp [epoch, ep], by omega, by decide⟩
  · right; exact ⟨h.ltC (by omega) (by omega), 2, by simp [epoch, ep], by omega, by decide⟩
  · right; exact ⟨h.ltC (by omega) (by omega), 3, by simp [epoch, ep], by omega, by decide⟩
  · right; exact ⟨h.ltC (by omega) (by omega), 4, by simp [epoch, ep], by omega, by decide⟩
  · right; exact ⟨h.ltC (by omega) (by omega), 5, by simp [epoch, ep], by omega, by decide⟩
  · right; exact ⟨h.ltC (by omega) (by omega), 6, by simp [epoch, ep], by omega, by decide⟩
  · right; exact ⟨h.ltC (by omega) (by omega), 7, by simp [epoch, ep], by omega, by decide⟩
  · right; exact ⟨h.ltC (by omega) (by omega), 8, by simp [epoch, ep], by omega, by decide⟩
  · right; exact ⟨h.ltC (by omega) (by omega), 9, by simp [epoch, ep], by omega, by decide⟩
  · right; exact ⟨h.ltC (by omega) (by omega), 10, by simp [epoch, ep], by omega, by decide⟩
  · right; exact ⟨h.ltC (by omega) (by omega), 11, by simp [epoch, ep], by omega, by decide⟩
  · right
    have h16 := Ef_succ_16 _ _ (h.xM (by omega) (by omega))
    exact ⟨h.ltC (by omega) (by omega), 12, by simp [epoch, ep], by omega, by decide⟩
  · right
    have h16 := Ef_succ_16 _ _ (h.xM (by omega) (by omega))
    exact ⟨h.ltC (by omega) (by omega), 13, by simp [epoch, ep], by omega, by decide⟩
  · right
    have h16 := Ef_succ_16 _ _ (h.xM (by omega) (by omega))
    exact ⟨h.ltC (by omega) (by omega), 14, by simp [epoch, ep], by omega, by decide⟩
  · right
    have h16 := Ef_succ_16 _ _ (h.xM (by omega) (by omega))
    exact ⟨h.ltC (by omega) (by omega), 15, by simp [epoch, ep], by omega, by decide⟩
  · left; exact ⟨rfl, by simp [epoch, ep]⟩

theorem align (a : Nat) (s : State) (a' : Nat) (s' : State) (h : Inv a s) (h' : Inv a' s')
    (hp : s.params = s'.params) (hz : zOf s = zOf s') (hs : atSync flashAttention a s.warp)
    (hs' : atSync flashAttention a' s'.warp) (he : epoch a s = epoch a' s') : a = a' := by
  have h1 := ep_bar h (bar_of_sync hs)
  have h2 := ep_bar h' (bar_of_sync hs')
  rw [← hp, ← hz] at h2
  rw [he] at h1
  generalize epoch a' s' = e at h1 h2
  rcases h1 with ⟨ha, e1⟩ | ⟨hlt, j, e1, e2, hj⟩ <;>
    rcases h2 with ⟨ha', e1'⟩ | ⟨hlt', j', e1', e2', hj'⟩
  · omega
  · have := Ef_mono (Mv s.params) ((cnt s').toNat + 1) (Nit s.params (zOf s)) (by omega); omega
  · have := Ef_mono (Mv s.params) ((cnt s).toNat + 1) (Nit s.params (zOf s)) (by omega); omega
  · rcases Nat.lt_trichotomy (cnt s).toNat (cnt s').toNat with hcc | hcc | hcc
    · have := Ef_mono (Mv s.params) ((cnt s).toNat + 1) (cnt s').toNat (by omega); omega
    · rw [hcc] at e1 e2; omega
    · have := Ef_mono (Mv s.params) ((cnt s').toNat + 1) (cnt s).toNat (by omega); omega

end TA

/-- termination certificate of kernel A -/
def certA (ar : Arith) : TCert ar flashAttention where
  inv := TA.Inv
  epoch := TA.epoch
  mu := TA.mu
  inv_stable := fun _ _ _ _ h => { h with }
  epoch_stable := fun _ _ _ _ => rfl
  mu_stable := fun _ _ _ _ => rfl
  init := fun s hz => by
    refine ⟨by omega, hz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intros; omega)
  epoch_init := fun s => by simp [TA.epoch, TA.ep]
  step := TA.good ar
  align := TA.align

theorem flashAttention_terminates' : TerminatesA :=
  fun ar _ _ _ _ start hv => (certA ar).grid_terminates start hv

--- AGENT
