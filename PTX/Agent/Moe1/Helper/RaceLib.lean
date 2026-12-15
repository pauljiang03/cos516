--- AGENT
import DSL.Safety
import Agent.Moe1.Helper.StoreFrame

/-!
# RaceLib: kernel-independent lemmas for race freedom and memory safety

Part 1: an abstract machine for one lane (`lreg`, `lstep`, `runSeg`). It runs the integer
        instructions of a kernel on the registers of one lane and keeps the destination
        addresses of the async copies. It reads metadata from the immutable starting snapshot.
Part 2: the real execution agrees with the abstract machine on all registers that are
        not written by data instructions (`WSim`).
Part 3: a certificate (`Cert`) with the facts about the abstract machine that give
        `gridRaceFree` and `gridSafe`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RaceLib
open Instr

structure Inputs extends Params where
  mem : GlobalMem

/-! ## Part 1: registers -/

@[simp] theorem set32_r32 (s : LaneState) (d : Reg32) (v : BitVec 32) (r : Reg32) :
    (s.set32 d v).r32 r = if r = d then v else s.r32 r := rfl
@[simp] theorem set32_r16 (s : LaneState) (d : Reg32) (v : BitVec 32) : (s.set32 d v).r16 = s.r16 := rfl
@[simp] theorem set32_r64 (s : LaneState) (d : Reg32) (v : BitVec 32) : (s.set32 d v).r64 = s.r64 := rfl
@[simp] theorem set32_special (s : LaneState) (d : Reg32) (v : BitVec 32) :
    (s.set32 d v).special = s.special := rfl
@[simp] theorem set32_pred (s : LaneState) (d : Reg32) (v : BitVec 32) : (s.set32 d v).pred = s.pred := rfl
@[simp] theorem set16_r16 (s : LaneState) (d : Reg16) (v : BitVec 16) (r : Reg16) :
    (s.set16 d v).r16 r = if r = d then v else s.r16 r := rfl
@[simp] theorem set16_r32 (s : LaneState) (d : Reg16) (v : BitVec 16) : (s.set16 d v).r32 = s.r32 := rfl
@[simp] theorem set16_r64 (s : LaneState) (d : Reg16) (v : BitVec 16) : (s.set16 d v).r64 = s.r64 := rfl
@[simp] theorem set16_special (s : LaneState) (d : Reg16) (v : BitVec 16) :
    (s.set16 d v).special = s.special := rfl
@[simp] theorem set16_pred (s : LaneState) (d : Reg16) (v : BitVec 16) : (s.set16 d v).pred = s.pred := rfl
@[simp] theorem set64_r64 (s : LaneState) (d : Reg64) (v : BitVec 64) (r : Reg64) :
    (s.set64 d v).r64 r = if r = d then v else s.r64 r := rfl
@[simp] theorem set64_r32 (s : LaneState) (d : Reg64) (v : BitVec 64) : (s.set64 d v).r32 = s.r32 := rfl
@[simp] theorem set64_r16 (s : LaneState) (d : Reg64) (v : BitVec 64) : (s.set64 d v).r16 = s.r16 := rfl
@[simp] theorem set64_special (s : LaneState) (d : Reg64) (v : BitVec 64) :
    (s.set64 d v).special = s.special := rfl
@[simp] theorem set64_pred (s : LaneState) (d : Reg64) (v : BitVec 64) : (s.set64 d v).pred = s.pred := rfl
@[simp] theorem setPred_pred (s : LaneState) (d : PredReg) (v : Bool) (r : PredReg) :
    (s.setPred d v).pred r = if r = d then v else s.pred r := rfl
@[simp] theorem setPred_r32 (s : LaneState) (d : PredReg) (v : Bool) : (s.setPred d v).r32 = s.r32 := rfl
@[simp] theorem setPred_r16 (s : LaneState) (d : PredReg) (v : Bool) : (s.setPred d v).r16 = s.r16 := rfl
@[simp] theorem setPred_r64 (s : LaneState) (d : PredReg) (v : Bool) : (s.setPred d v).r64 = s.r64 := rfl
@[simp] theorem setPred_special (s : LaneState) (d : PredReg) (v : Bool) :
    (s.setPred d v).special = s.special := rfl

/-- the step of the integer instructions on the registers of one lane (other instructions: no change) -/
def lreg (P : Inputs) : Instr → LaneState → LaneState
  | mov_b32 dst src, s => s.set32 dst (src.read s.r32)
  | mov_u32 dst src, s => s.set32 dst (src.read s)
  | mov_b32_global_smem dst, s => s.set32 dst 0
  | add_s32 dst a b, s => s.set32 dst (a.read s.r32 + b.read s.r32)
  | add_s64 dst a b, s => s.set64 dst (a.read s.r64 + b.read s.r64)
  | mul_wide_u32 dst a b, s => s.set64 dst (wide false (a.read s.r32) * wide false (b.read s.r32))
  | mad_wide_u32 dst a b c, s =>
      s.set64 dst (wide false (a.read s.r32) * wide false (b.read s.r32) + c.read s.r64)
  | mad_wide_s32 dst a b c, s =>
      s.set64 dst (wide true (a.read s.r32) * wide true (b.read s.r32) + c.read s.r64)
  | sub_s32 dst a b, s => s.set32 dst (a.read s.r32 - b.read s.r32)
  | mul_lo_s32 dst a b, s => s.set32 dst (a.read s.r32 * b.read s.r32)
  | mad_lo_s32 dst a b c, s => s.set32 dst (a.read s.r32 * b.read s.r32 + c.read s.r32)
  | mul_wide_s32 dst a b, s => s.set64 dst (wide true (a.read s.r32) * wide true (b.read s.r32))
  | div_s32 dst a b, s => s.set32 dst ((a.read s.r32).sdiv (b.read s.r32))
  | rem_s32 dst a b, s => s.set32 dst ((a.read s.r32).srem (b.read s.r32))
  | min_s32 dst a b, s =>
      s.set32 dst (if (a.read s.r32).slt (b.read s.r32) then a.read s.r32 else b.read s.r32)
  | cvt_s64_s32 dst a, s => s.set64 dst (wide true (a.read s.r32))
  | cvt_u64_u32 dst a, s => s.set64 dst (wide false (a.read s.r32))
  | and_b32 dst a b, s => s.set32 dst (a.read s.r32 &&& b.read s.r32)
  | or_b32 dst a b, s => s.set32 dst (a.read s.r32 ||| b.read s.r32)
  | xor_b32 dst a b, s => s.set32 dst (a.read s.r32 ^^^ b.read s.r32)
  | shl_b32 dst a b, s => s.set32 dst (a.read s.r32 <<< (b.read s.r32).toNat)
  | shl_b64 dst a b, s => s.set64 dst (a.read s.r64 <<< (b.read s.r32).toNat)
  | shr_s32 dst a b, s => s.set32 dst ((a.read s.r32).sshiftRight (b.read s.r32).toNat)
  | shr_u32 dst a b, s => s.set32 dst (a.read s.r32 >>> (b.read s.r32).toNat)
  | bfe_u32 dst a pos len, s =>
      s.set32 dst (bfe32 false (a.read s.r32) (pos.read s.r32) (len.read s.r32))
  | bfe_s32 dst a pos len, s =>
      s.set32 dst (bfe32 true (a.read s.r32) (pos.read s.r32) (len.read s.r32))
  | ld_global_b32 dst a, s => s.set32 dst (P.mem.read32 (a.read s.r64))
  | ld_param_b32 dst k, s => s.set32 dst (P.b32 k)
  | ld_param_b64 dst k, s => s.set64 dst (P.b64 k)
  | setp_lt_s32 dst a b, s => s.setPred dst ((a.read s.r32).slt (b.read s.r32))
  | setp_gt_s32 dst a b, s => s.setPred dst ((b.read s.r32).slt (a.read s.r32))
  | setp_ne_b32 dst a b, s => s.setPred dst (a.read s.r32 != b.read s.r32)
  | setp_eq_b32 dst a b, s => s.setPred dst (a.read s.r32 == b.read s.r32)
  | and_pred dst a b, s => s.setPred dst (s.pred a && s.pred b)
  | selp_b32 dst a b c, s => s.set32 dst (if s.pred c then a.read s.r32 else b.read s.r32)
  | _, s => s

/-- 32 bit registers that `lreg` can write -/
def lw32 (r : Reg32) : Instr → Bool
  | mov_b32 d _ | mov_u32 d _ | mov_b32_global_smem d | add_s32 d _ _ | sub_s32 d _ _
  | mul_lo_s32 d _ _ | mad_lo_s32 d _ _ _ | div_s32 d _ _ | rem_s32 d _ _ | min_s32 d _ _
  | and_b32 d _ _ | or_b32 d _ _ | xor_b32 d _ _ | shl_b32 d _ _ | shr_s32 d _ _ | shr_u32 d _ _
  | bfe_u32 d _ _ _ | bfe_s32 d _ _ _ | ld_param_b32 d _ | ld_global_b32 d _ | selp_b32 d _ _ _ => r == d
  | _ => false

/-- 64 bit registers that `lreg` can write -/
def lw64 (r : Reg64) : Instr → Bool
  | add_s64 d _ _ | mul_wide_u32 d _ _ | mad_wide_u32 d _ _ _ | mad_wide_s32 d _ _ _
  | mul_wide_s32 d _ _ | cvt_s64_s32 d _ | cvt_u64_u32 d _ | shl_b64 d _ _ | ld_param_b64 d _ => r == d
  | _ => false

/-- predicate registers that `lreg` can write -/
def lwP (p : PredReg) : Instr → Bool
  | setp_lt_s32 d _ _ | setp_gt_s32 d _ _ | setp_ne_b32 d _ _ | setp_eq_b32 d _ _
  | and_pred d _ _ => p == d
  | _ => false

theorem lreg_special (P : Inputs) (i : Instr) (s : LaneState) : (lreg P i s).special = s.special := by
  cases i <;> rfl

theorem lreg_r32 (P : Inputs) (i : Instr) (s : LaneState) (r : Reg32) (h : lw32 r i = false) :
    (lreg P i s).r32 r = s.r32 r := by
  cases i <;> simp_all [lreg, lw32]

theorem lreg_r64 (P : Inputs) (i : Instr) (s : LaneState) (r : Reg64) (h : lw64 r i = false) :
    (lreg P i s).r64 r = s.r64 r := by
  cases i <;> simp_all [lreg, lw64]

theorem lreg_pred (P : Inputs) (i : Instr) (s : LaneState) (p : PredReg) (h : lwP p i = false) :
    (lreg P i s).pred p = s.pred p := by
  cases i <;> simp_all [lreg, lwP]

/-- abstract state of one lane: registers and the destination addresses of the open async copies -/
structure ALane where
  regs : LaneState
  pend : List (BitVec 32)
  grps : List (List (BitVec 32))

/-- destination addresses of all open copies of the lane -/
def ALane.dsts (a : ALane) : List (BitVec 32) := a.grps.flatten ++ a.pend

/-- one instruction on the abstract lane -/
def lstep (P : Inputs) (i : Instr) (a : ALane) : ALane :=
  match i with
  | cp_async_cg_shared_global dst _ _ => { a with pend := a.pend ++ [dst.read a.regs.r32] }
  | cp_async_commit_group => { a with pend := [], grps := a.grps ++ [a.pend] }
  | cp_async_wait_group n => { a with grps := a.grps.drop (a.grps.length - n) }
  | _ => { a with regs := lreg P i a.regs }

def isAsync : Instr → Bool
  | cp_async_cg_shared_global _ _ _ | cp_async_commit_group | cp_async_wait_group _ => true
  | _ => false

def isWait : Instr → Bool
  | cp_async_wait_group _ => true
  | _ => false

theorem lstep_regs (P : Inputs) (i : Instr) (a : ALane) : (lstep P i a).regs = lreg P i a.regs := by
  cases i <;> rfl

theorem set32_r32_self (s : LaneState) (r : Reg32) (v : BitVec 32) : (s.set32 r v).r32 r = v := by
  simp [LaneState.set32]

theorem set64_r64_self (s : LaneState) (r : Reg64) (v : BitVec 64) : (s.set64 r v).r64 r = v := by
  simp [LaneState.set64]

theorem setPred_pred_self (s : LaneState) (r : PredReg) (v : Bool) : (s.setPred r v).pred r = v := by
  simp [LaneState.setPred]

theorem lstep_async (P : Inputs) (i : Instr) (a : ALane) (h : isAsync i = false) :
    (lstep P i a).pend = a.pend ∧ (lstep P i a).grps = a.grps := by
  cases i <;> first | exact ⟨rfl, rfl⟩ | simp [isAsync] at h

/-- the instructions `K[lo]`, ..., `K[lo + n - 1]` on the abstract lane -/
def runSeg (P : Inputs) (K : List Instr) (lo : Nat) : Nat → ALane → ALane
  | 0, x => x
  | n + 1, x =>
      match K[lo + n]? with
      | some i => lstep P i (runSeg P K lo n x)
      | none => runSeg P K lo n x

theorem runSeg_succ (P : Inputs) (K : List Instr) (lo n : Nat) (x : ALane) (i : Instr)
    (h : K[lo + n]? = some i) : runSeg P K lo (n + 1) x = lstep P i (runSeg P K lo n x) := by
  simp only [runSeg, h]

theorem runSeg_at (P : Inputs) (K : List Instr) (lo m n p : Nat) (x : ALane) (i : Instr)
    (hm : m = n + 1) (hp : p = lo + n) (h : K[p]? = some i) :
    runSeg P K lo m x = lstep P i (runSeg P K lo n x) := by
  subst hm; subst hp; exact runSeg_succ P K lo n x i h

/-- no instruction with index in `[a, b)` satisfies `f` -/
def quiet (f : Instr → Bool) (K : List Instr) (a b : Nat) : Bool :=
  ((K.drop a).take (b - a)).all fun i => !f i

theorem quiet_get {f : Instr → Bool} {K : List Instr} {a b : Nat} (h : quiet f K a b = true)
    {p : Nat} {i : Instr} (h1 : a ≤ p) (h2 : p < b) (hk : K[p]? = some i) : f i = false := by
  unfold quiet at h
  rw [List.all_eq_true] at h
  have hm : i ∈ (K.drop a).take (b - a) := by
    apply List.mem_of_getElem? (i := p - a)
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show a + (p - a) = p by omega, hk]
  simpa using h i hm

/-- frame lemma for `runSeg`: a function of the lane that no instruction of `[lo + m, lo + e)` changes -/
theorem runSeg_frame {α : Type} (P : Inputs) (K : List Instr) (g : ALane → α) (f : Instr → Bool)
    (hg : ∀ i a, f i = false → g (lstep P i a) = g a)
    (lo m e : Nat) (x : ALane) (hq : quiet f K (lo + m) (lo + e) = true) :
    ∀ n, m ≤ n → n ≤ e → g (runSeg P K lo n x) = g (runSeg P K lo m x) := by
  intro n
  induction n with
  | zero => intro h1 _; rw [show m = 0 by omega]
  | succ n ih =>
    intro h1 h2
    by_cases hm : m = n + 1
    · rw [hm]
    · simp only [runSeg]
      cases hk : K[lo + n]? with
      | none => exact ih (by omega) (by omega)
      | some i =>
        simp only
        rw [hg i _ (quiet_get hq (by omega) (by omega) hk)]
        exact ih (by omega) (by omega)

theorem runSeg_r32 (P : Inputs) (K : List Instr) (r : Reg32) (lo m e : Nat) (x : ALane)
    (hq : quiet (lw32 r) K (lo + m) (lo + e) = true) (n : Nat) (h1 : m ≤ n) (h2 : n ≤ e) :
    (runSeg P K lo n x).regs.r32 r = (runSeg P K lo m x).regs.r32 r :=
  runSeg_frame P K (fun a => a.regs.r32 r) (lw32 r)
    (fun i a h => by simp only [lstep_regs]; exact lreg_r32 P i _ r h) lo m e x hq n h1 h2

theorem runSeg_r64 (P : Inputs) (K : List Instr) (r : Reg64) (lo m e : Nat) (x : ALane)
    (hq : quiet (lw64 r) K (lo + m) (lo + e) = true) (n : Nat) (h1 : m ≤ n) (h2 : n ≤ e) :
    (runSeg P K lo n x).regs.r64 r = (runSeg P K lo m x).regs.r64 r :=
  runSeg_frame P K (fun a => a.regs.r64 r) (lw64 r)
    (fun i a h => by simp only [lstep_regs]; exact lreg_r64 P i _ r h) lo m e x hq n h1 h2

theorem runSeg_pred (P : Inputs) (K : List Instr) (p : PredReg) (lo m e : Nat) (x : ALane)
    (hq : quiet (lwP p) K (lo + m) (lo + e) = true) (n : Nat) (h1 : m ≤ n) (h2 : n ≤ e) :
    (runSeg P K lo n x).regs.pred p = (runSeg P K lo m x).regs.pred p :=
  runSeg_frame P K (fun a => a.regs.pred p) (lwP p)
    (fun i a h => by simp only [lstep_regs]; exact lreg_pred P i _ p h) lo m e x hq n h1 h2

theorem runSeg_async (P : Inputs) (K : List Instr) (lo m e : Nat) (x : ALane)
    (hq : quiet isAsync K (lo + m) (lo + e) = true) (n : Nat) (h1 : m ≤ n) (h2 : n ≤ e) :
    ((runSeg P K lo n x).pend, (runSeg P K lo n x).grps) =
      ((runSeg P K lo m x).pend, (runSeg P K lo m x).grps) :=
  runSeg_frame P K (fun a => (a.pend, a.grps)) isAsync
    (fun i a h => by rw [(lstep_async P i a h).1, (lstep_async P i a h).2]) lo m e x hq n h1 h2

theorem runSeg_special (P : Inputs) (K : List Instr) (lo n : Nat) (x : ALane) :
    (runSeg P K lo n x).regs.special = x.regs.special := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runSeg]
    cases K[lo + n]? with
    | none => exact ih
    | some i => simp only [lstep_regs, lreg_special]; exact ih

/-- the open copies only grow when there is no `wait_group` -/
theorem lstep_dsts_prefix (P : Inputs) (i : Instr) (a : ALane) (h : isWait i = false) :
    a.dsts <+: (lstep P i a).dsts := by
  cases i with
  | cp_async_cg_shared_global dst src sz =>
    simp only [lstep, ALane.dsts]
    exact ⟨[dst.read a.regs.r32], by simp⟩
  | cp_async_commit_group =>
    simp only [lstep, ALane.dsts, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    exact List.prefix_refl _
  | cp_async_wait_group n => simp [isWait] at h
  | _ => exact List.prefix_refl _

theorem runSeg_dsts_prefix (P : Inputs) (K : List Instr) (lo m e : Nat) (x : ALane)
    (hq : quiet isWait K (lo + m) (lo + e) = true) :
    ∀ n, m ≤ n → n ≤ e → (runSeg P K lo m x).dsts <+: (runSeg P K lo n x).dsts := by
  intro n
  induction n with
  | zero => intro h1 _; rw [show m = 0 by omega]; exact List.prefix_refl _
  | succ n ih =>
    intro h1 h2
    by_cases hm : m = n + 1
    · rw [hm]; exact List.prefix_refl _
    · simp only [runSeg]
      cases hk : K[lo + n]? with
      | none => exact ih (by omega) (by omega)
      | some i =>
        exact List.IsPrefix.trans (ih (by omega) (by omega))
          (lstep_dsts_prefix P i _ (quiet_get hq (by omega) (by omega) hk))

/-- the same with a fixed lower bound for the check -/
theorem runSeg_dsts_prefix' (P : Inputs) (K : List Instr) (lo m0 e : Nat) (x : ALane)
    (hq : quiet isWait K (lo + m0) (lo + e) = true) (m : Nat) (h0 : m0 ≤ m) :
    ∀ n, m ≤ n → n ≤ e → (runSeg P K lo m x).dsts <+: (runSeg P K lo n x).dsts := by
  intro n
  induction n with
  | zero => intro h1 _; rw [show m = 0 by omega]; exact List.prefix_refl _
  | succ n ih =>
    intro h1 h2
    by_cases hm : m = n + 1
    · rw [hm]; exact List.prefix_refl _
    · simp only [runSeg]
      cases hk : K[lo + n]? with
      | none => exact ih (by omega) (by omega)
      | some i =>
        exact List.IsPrefix.trans (ih (by omega) (by omega))
          (lstep_dsts_prefix P i _ (quiet_get hq (by omega) (by omega) hk))

end RaceLib

/-! ## Part 2: the real execution agrees with the abstract machine -/

namespace RaceLib
open Instr

/-- registers of a real lane and of an abstract lane agree (not for the data registers `D`) -/
structure LSim (D : Reg32 → Bool) (r a : LaneState) : Prop where
  r32 : ∀ x, D x = false → r.r32 x = a.r32 x
  r64 : r.r64 = a.r64
  pred : r.pred = a.pred
  special : r.special = a.special

/-- abstract state of one warp -/
abbrev AW := Fin 32 → ALane

def AW.regs (aw : AW) : WarpState := fun l => (aw l).regs

def wstep (P : Inputs) (i : Instr) (aw : AW) : AW := fun l => lstep P i (aw l)

/-- the state that one warp sees agrees with the abstract warp -/
structure WSim (D : Reg32 → Bool) (s : State) (aw : AW) : Prop where
  lane : ∀ l, LSim D (s.warp l) (aw l).regs
  pend : ∀ l, (s.async l).pending.map (fun c => c.dst) = (aw l).pend
  grps : ∀ l, (s.async l).groups.map (fun g => g.map (fun c => c.dst)) = (aw l).grps

def sclean (D : Reg32 → Bool) : Src32 → Bool
  | .reg r => !D r
  | .imm _ => true

def mclean (D : Reg32 → Bool) : MovSrc32 → Bool
  | .src s => sclean D s
  | .special _ => true

/-- instructions that change no register and no async state -/
def nostate : Instr → Bool
  | label _ | bra _ | ret | bar_sync _ | st_shared_v4_b32 _ _ | st_global_v4_b32 _ _ => true
  | Instr.guard _ i | Instr.guard_not _ i => nostate i
  | _ => false

def isWeight : Instr → Bool
  | ld_global_b16 .. => true
  | _ => false

/-- the instruction is supported, and an integer instruction that writes a register outside `D`
reads no register of `D` -/
def ok (D : Reg32 → Bool) : Instr → Bool
  | mov_b32 dst src => D dst || sclean D src
  | mov_u32 dst src => D dst || mclean D src
  | mov_b32_global_smem _ => true
  | div_s32 dst a b | rem_s32 dst a b => sclean D b && (D dst || sclean D a)
  | add_s32 dst a b | sub_s32 dst a b | mul_lo_s32 dst a b
  | min_s32 dst a b | and_b32 dst a b | or_b32 dst a b | xor_b32 dst a b | shl_b32 dst a b
  | shr_s32 dst a b | shr_u32 dst a b | selp_b32 dst a b _ => D dst || (sclean D a && sclean D b)
  | mad_lo_s32 dst a b c | bfe_u32 dst a b c | bfe_s32 dst a b c =>
      D dst || (sclean D a && sclean D b && sclean D c)
  | add_s64 _ _ _ | ld_param_b32 _ _ | ld_param_b64 _ _ | and_pred _ _ _ => true
  | mul_wide_u32 _ a b | mul_wide_s32 _ a b | mad_wide_u32 _ a b _ | mad_wide_s32 _ a b _
  | setp_lt_s32 _ a b | setp_gt_s32 _ a b | setp_ne_b32 _ a b | setp_eq_b32 _ a b =>
      sclean D a && sclean D b
  | cvt_s64_s32 _ a | cvt_u64_u32 _ a => sclean D a
  | shl_b64 _ _ b => sclean D b
  | mov_u16 _ _ | mov_b16 _ _ | cvt_rn_f16_f32 _ _ | mov_b32_unpack _ _ => true
  | ld_global_b32 .. | ld_global_b16 .. => true
  | ld_shared_v2_b32 dst addr => D dst[0] && D dst[1] && !D addr.base
  | st_shared_v4_b16 addr _ | st_shared_v2_b32 addr _ => !D addr.base
  | cvt_f32_f16 dst _ | cvt_rn_f16x2_f32 dst _ _ | mul_f32 dst _ _ | mov_b32_pack dst _ => D dst
  | mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops =>
      D ops.d[0] && D ops.d[1] && D ops.d[2] && D ops.d[3]
  | ld_shared_v4_b32 dst addr | ldmatrix_sync_aligned_m8n8_x4_shared_b16 dst addr
  | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 dst addr =>
      D dst[0] && D dst[1] && D dst[2] && D dst[3] && !D addr.base
  | st_shared_v4_b32 addr _ => !D addr.base
  | st_global_v4_b32 _ _ => true
  | cp_async_cg_shared_global dst _ sz => !D dst.base && sclean D sz
  | cp_async_commit_group | cp_async_wait_group _ => true
  | label _ | bra _ | ret | bar_sync _ => true
  | Instr.guard _ i | Instr.guard_not _ i => (nostate i || isWeight i) && ok D i
  | _ => false

theorem sclean_read {D : Reg32 → Bool} {r a : LaneState} (h : LSim D r a) (src : Src32)
    (hc : sclean D src = true) : src.read r.r32 = src.read a.r32 := by
  cases src with
  | reg x => simp only [sclean, Bool.not_eq_true'] at hc; exact h.r32 x hc
  | imm v => rfl

theorem mclean_read {D : Reg32 → Bool} {r a : LaneState} (h : LSim D r a) (src : MovSrc32)
    (hc : mclean D src = true) : src.read r = src.read a := by
  cases src with
  | src x => exact sclean_read h x hc
  | special x => simp only [MovSrc32.read, h.special]

theorem LSim.set32 {D : Reg32 → Bool} {r a : LaneState} (h : LSim D r a) {d : Reg32}
    {v v' : BitVec 32} (hv : D d = true ∨ v = v') : LSim D (r.set32 d v) (a.set32 d v') := by
  refine ⟨fun x hx => ?_, h.r64, h.pred, h.special⟩
  simp only [set32_r32]
  split
  · next e =>
    rcases hv with hv | hv
    · rw [e, hv] at hx; cases hx
    · exact hv
  · exact h.r32 x hx

theorem LSim.set32_left {D : Reg32 → Bool} {r a : LaneState} (h : LSim D r a) {d : Reg32}
    (v : BitVec 32) (hd : D d = true) : LSim D (r.set32 d v) a := by
  refine ⟨fun x hx => ?_, h.r64, h.pred, h.special⟩
  simp only [set32_r32]
  split
  · next e => rw [e, hd] at hx; cases hx
  · exact h.r32 x hx

theorem LSim.set64 {D : Reg32 → Bool} {r a : LaneState} (h : LSim D r a) {d : Reg64}
    {v v' : BitVec 64} (hv : v = v') : LSim D (r.set64 d v) (a.set64 d v') := by
  refine ⟨h.r32, ?_, h.pred, h.special⟩
  funext x; simp only [set64_r64, h.r64, hv]

theorem LSim.setPred {D : Reg32 → Bool} {r a : LaneState} (h : LSim D r a) {d : PredReg}
    {v v' : Bool} (hv : v = v') : LSim D (r.setPred d v) (a.setPred d v') := by
  refine ⟨h.r32, h.r64, ?_, h.special⟩
  funext x; simp only [setPred_pred, h.pred, hv]

theorem LSim.set16_left {D : Reg32 → Bool} {r a : LaneState} (h : LSim D r a) (d : Reg16)
    (v : BitVec 16) : LSim D (r.set16 d v) a := ⟨h.r32, h.r64, h.pred, h.special⟩

theorem onActive_true {α : Type} (a b : Fin 32 → α) : onActive (fun _ => true) a b = b := by
  funext l; simp [onActive]

theorem nostate_step (ar : Arith) (i : Instr) (h : nostate i = true) : ∀ (act : Fin 32 → Bool) (s : State),
    (stepActive ar act i s).warp = s.warp ∧ (stepActive ar act i s).async = s.async := by
  induction i with
  | guard p i ih => intro act s; simp only [stepActive]; exact ih h _ _
  | guard_not p i ih => intro act s; simp only [stepActive]; exact ih h _ _
  | label _ | bra _ | ret | bar_sync _ | st_shared_v4_b32 _ _ | st_global_v4_b32 _ _ =>
    intro act s; simp [stepActive]
  | _ => simp [nostate] at h

theorem finIdxOf_none (d : Vector Reg32 4) (r : Reg32)
    (h0 : r ≠ d[0]) (h1 : r ≠ d[1]) (h2 : r ≠ d[2]) (h3 : r ≠ d[3]) : d.finIdxOf? r = none := by
  unfold Vector.finIdxOf?
  have : d.toArray.finIdxOf? r = none := by
    rw [Array.finIdxOf?_eq_none_iff]
    intro hm
    rw [Array.mem_iff_getElem] at hm
    obtain ⟨k, hk, hkr⟩ := hm
    have hk4 : k < 4 := by simpa using hk
    have e : d.toArray[k] = d[k] := rfl
    rw [e] at hkr
    match k, hk4 with
    | 0, _ => exact h0 hkr.symm
    | 1, _ => exact h1 hkr.symm
    | 2, _ => exact h2 hkr.symm
    | 3, _ => exact h3 hkr.symm
  rw [this]; rfl

theorem ne_of_D {D : Reg32 → Bool} {x d : Reg32} (hx : D x = false) (hd : D d = true) : x ≠ d := by
  intro e; rw [e, hd] at hx; cases hx

local macro "p32_1" hl:ident hok:ident : tactic => `(tactic| (
  simp only [ok, Bool.or_eq_true] at $hok:ident
  simp only [step, stepActive, onActive_true, lreg]
  refine LSim.set32 $hl ?_
  rcases $hok:ident with hd | hc
  · exact Or.inl hd
  · right; first | rw [sclean_read $hl _ hc] | rw [mclean_read $hl _ hc] ))

local macro "p32_2" hl:ident hok:ident : tactic => `(tactic| (
  simp only [ok, Bool.or_eq_true, Bool.and_eq_true] at $hok:ident
  simp only [step, stepActive, onActive_true, lreg]
  refine LSim.set32 $hl ?_
  rcases $hok:ident with hd | hc
  · exact Or.inl hd
  · right; simp only [sclean_read $hl _ hc.1, sclean_read $hl _ hc.2, ($hl).pred] ))

local macro "p32_3" hl:ident hok:ident : tactic => `(tactic| (
  simp only [ok, Bool.or_eq_true, Bool.and_eq_true] at $hok:ident
  simp only [step, stepActive, onActive_true, lreg]
  refine LSim.set32 $hl ?_
  rcases $hok:ident with hd | hc
  · exact Or.inl hd
  · right; rw [sclean_read $hl _ hc.1.1, sclean_read $hl _ hc.1.2, sclean_read $hl _ hc.2] ))

local macro "p64_2" hl:ident hok:ident : tactic => `(tactic| (
  simp only [ok, Bool.and_eq_true] at $hok:ident
  simp only [step, stepActive, onActive_true, lreg]
  refine LSim.set64 $hl ?_
  simp only [sclean_read $hl _ ($hok).1, sclean_read $hl _ ($hok).2, ($hl).r64] ))

local macro "p64_1" hl:ident hok:ident : tactic => `(tactic| (
  simp only [ok] at $hok:ident
  simp only [step, stepActive, onActive_true, lreg]
  refine LSim.set64 $hl ?_
  simp only [sclean_read $hl _ $hok, ($hl).r64] ))

local macro "pP_2" hl:ident hok:ident : tactic => `(tactic| (
  simp only [ok, Bool.and_eq_true] at $hok:ident
  simp only [step, stepActive, onActive_true, lreg]
  refine LSim.setPred $hl ?_
  rw [sclean_read $hl _ ($hok).1, sclean_read $hl _ ($hok).2] ))

/-- one instruction: registers of each lane -/
theorem sim_step_lane (ar : Arith) (D : Reg32 → Bool) (i : Instr) (hok : ok D i = true) (s : State)
    (l : Fin 32) (a : LaneState) (hl : LSim D (s.warp l) a) (m : GlobalMem)
    (hm : ∀ d b, i = ld_global_b32 d b → s.global.read32 (b.read a.r64) = m.read32 (b.read a.r64)) :
    LSim D ((step ar i s).warp l) (lreg ⟨s.params,m⟩ i a) := by
  cases i with
  | guard p i =>
    simp only [ok, Bool.and_eq_true] at hok
    simp only [step, stepActive]
    obtain hn|hn := (show nostate i = true ∨ isWeight i = true by simpa only [Bool.or_eq_true] using hok.1) -- hn|hn
    · rw [(nostate_step ar i hn _ s).1]; exact hl
    · cases i <;> simp [isWeight] at hn
      simp only [stepActive, onActive]
      split
      · exact LSim.set16_left hl _ _
      · exact hl
  | guard_not p i =>
    simp only [ok, Bool.and_eq_true] at hok
    simp only [step, stepActive]
    obtain hn|hn := (show nostate i = true ∨ isWeight i = true by simpa only [Bool.or_eq_true] using hok.1) -- hn|hn
    · rw [(nostate_step ar i hn _ s).1]; exact hl
    · cases i <;> simp [isWeight] at hn
      simp only [stepActive, onActive]
      split
      · exact LSim.set16_left hl _ _
      · exact hl
  | mov_b32 dst src => p32_1 hl hok
  | mov_u32 dst src => p32_1 hl hok
  | mov_b32_global_smem dst =>
    simp only [step, stepActive, onActive_true, lreg]; exact LSim.set32 hl (Or.inr rfl)
  | add_s32 dst a b => p32_2 hl hok
  | sub_s32 dst a b => p32_2 hl hok
  | mul_lo_s32 dst a b => p32_2 hl hok
  | div_s32 dst a b =>
    simp only [ok, Bool.or_eq_true, Bool.and_eq_true] at hok
    simp only [step, stepActive, onActive_true, lreg]
    refine LSim.set32 hl ?_
    rcases hok.2 with hd | hc
    · exact Or.inl hd
    · right; simp only [sclean_read hl _ hc, sclean_read hl _ hok.1]
  | rem_s32 dst a b =>
    simp only [ok, Bool.or_eq_true, Bool.and_eq_true] at hok
    simp only [step, stepActive, onActive_true, lreg]
    refine LSim.set32 hl ?_
    rcases hok.2 with hd | hc
    · exact Or.inl hd
    · right; simp only [sclean_read hl _ hc, sclean_read hl _ hok.1]
  | min_s32 dst a b => p32_2 hl hok
  | and_b32 dst a b => p32_2 hl hok
  | or_b32 dst a b => p32_2 hl hok
  | xor_b32 dst a b => p32_2 hl hok
  | shl_b32 dst a b => p32_2 hl hok
  | shr_s32 dst a b => p32_2 hl hok
  | shr_u32 dst a b => p32_2 hl hok
  | selp_b32 dst a b c => p32_2 hl hok
  | mad_lo_s32 dst a b c => p32_3 hl hok
  | bfe_u32 dst a b c => p32_3 hl hok
  | bfe_s32 dst a b c => p32_3 hl hok
  | add_s64 dst a b =>
    simp only [step, stepActive, onActive_true, lreg]
    exact LSim.set64 hl (by rw [hl.r64])
  | ld_param_b32 dst k =>
    simp only [step, stepActive, onActive_true, lreg]; exact LSim.set32 hl (Or.inr rfl)
  | ld_param_b64 dst k =>
    simp only [step, stepActive, onActive_true, lreg]; exact LSim.set64 hl rfl
  | and_pred dst a b =>
    simp only [step, stepActive, onActive_true, lreg]
    exact LSim.setPred hl (by rw [hl.pred])
  | mul_wide_u32 dst a b => p64_2 hl hok
  | mul_wide_s32 dst a b => p64_2 hl hok
  | mad_wide_u32 dst a b c => p64_2 hl hok
  | mad_wide_s32 dst a b c => p64_2 hl hok
  | setp_lt_s32 dst a b => pP_2 hl hok
  | setp_gt_s32 dst a b => pP_2 hl hok
  | setp_ne_b32 dst a b => pP_2 hl hok
  | setp_eq_b32 dst a b => pP_2 hl hok
  | cvt_s64_s32 dst a => p64_1 hl hok
  | cvt_u64_u32 dst a => p64_1 hl hok
  | shl_b64 dst a b => p64_1 hl hok
  | mov_u16 dst src =>
    simp only [step, stepActive, onActive_true]; exact LSim.set16_left hl _ _
  | mov_b16 dst src =>
    simp only [step, stepActive, onActive_true]; exact LSim.set16_left hl _ _
  | cvt_rn_f16_f32 dst src =>
    simp only [step, stepActive, onActive_true]; exact LSim.set16_left hl _ _
  | mov_b32_unpack dst src =>
    simp only [step, stepActive, onActive_true]
    exact LSim.set16_left (LSim.set16_left hl _ _) _ _
  | ld_global_b32 d b =>
    simp only [step, stepActive, onActive_true, lreg]
    refine LSim.set32 hl (.inr ?_)
    change s.global.read32 (b.read (s.warp l).r64) = _
    rw [hl.r64]; exact hm d b rfl
  | ld_global_b16 d b =>
    simp only [step, stepActive, onActive_true]; exact LSim.set16_left hl _ _
  | ld_shared_v2_b32 dst addr =>
    simp only [ok, Bool.and_eq_true] at hok
    simp only [step, stepActive, onActive_true]
    exact LSim.set32_left (LSim.set32_left hl _ hok.1.1) _ hok.1.2
  | cvt_f32_f16 dst _ | cvt_rn_f16x2_f32 dst _ _ | mul_f32 dst _ _ | mov_b32_pack dst _ =>
    simp only [ok] at hok
    simp only [step, stepActive, onActive_true]; exact LSim.set32_left hl _ hok
  | mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops =>
    simp only [ok, Bool.and_eq_true] at hok
    simp only [step, stepActive, onActive_true, stepMma]
    refine ⟨fun x hx => ?_, hl.r64, hl.pred, hl.special⟩
    simp only
    rw [finIdxOf_none ops.d x (ne_of_D hx hok.1.1.1) (ne_of_D hx hok.1.1.2) (ne_of_D hx hok.1.2)
      (ne_of_D hx hok.2)]
    exact hl.r32 x hx
  | ld_shared_v4_b32 dst addr =>
    simp only [ok, Bool.and_eq_true] at hok
    simp only [step, stepActive, onActive_true]
    exact LSim.set32_left (LSim.set32_left (LSim.set32_left (LSim.set32_left hl _ hok.1.1.1.1) _
      hok.1.1.1.2) _ hok.1.1.2) _ hok.1.2
  | ldmatrix_sync_aligned_m8n8_x4_shared_b16 dst addr =>
    simp only [ok, Bool.and_eq_true] at hok
    simp only [step, stepActive, onActive_true, stepLdmatrix]
    exact LSim.set32_left (LSim.set32_left (LSim.set32_left (LSim.set32_left hl _ hok.1.1.1.1) _
      hok.1.1.1.2) _ hok.1.1.2) _ hok.1.2
  | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 dst addr =>
    simp only [ok, Bool.and_eq_true] at hok
    simp only [step, stepActive, onActive_true, stepLdmatrix]
    exact LSim.set32_left (LSim.set32_left (LSim.set32_left (LSim.set32_left hl _ hok.1.1.1.1) _
      hok.1.1.1.2) _ hok.1.1.2) _ hok.1.2
  | st_shared_v4_b16 _ _ | st_shared_v2_b32 _ _ | st_shared_v4_b32 _ _ | st_global_v4_b32 _ _ | cp_async_wait_group _ =>
    simp only [step, stepActive, StoreFrame.warp]; exact hl
  | cp_async_cg_shared_global _ _ _
  | cp_async_commit_group | label _ | bra _ | ret | bar_sync _ => exact hl
  | _ => simp [ok] at hok

/-- one instruction: async state of each lane -/
theorem sim_step_async (m : GlobalMem) (ar : Arith) (D : Reg32 → Bool) (i : Instr) (hok : ok D i = true) (s : State)
    (aw : AW) (h : WSim D s aw) (l : Fin 32) :
    ((step ar i s).async l).pending.map (fun c => c.dst) = (lstep ⟨s.params,m⟩ i (aw l)).pend ∧
    ((step ar i s).async l).groups.map (fun g => g.map (fun c => c.dst)) =
      (lstep ⟨s.params,m⟩ i (aw l)).grps := by
  cases i with
  | guard p i =>
    simp only [ok, Bool.and_eq_true] at hok
    simp only [step, stepActive]
    obtain hn|hn := (show nostate i = true ∨ isWeight i = true by simpa only [Bool.or_eq_true] using hok.1) -- hn|hn
    · rw [(nostate_step ar i hn _ s).2]; exact ⟨h.pend l, h.grps l⟩
    · cases i <;> simp [isWeight] at hn
      exact ⟨h.pend l,h.grps l⟩
  | guard_not p i =>
    simp only [ok, Bool.and_eq_true] at hok
    simp only [step, stepActive]
    obtain hn|hn := (show nostate i = true ∨ isWeight i = true by simpa only [Bool.or_eq_true] using hok.1) -- hn|hn
    · rw [(nostate_step ar i hn _ s).2]; exact ⟨h.pend l, h.grps l⟩
    · cases i <;> simp [isWeight] at hn
      exact ⟨h.pend l,h.grps l⟩
  | cp_async_cg_shared_global dst src sz =>
    simp only [ok, Bool.and_eq_true, Bool.not_eq_true'] at hok
    simp only [step, stepActive, onActive_true, lstep, AsyncState.add, List.map_append, List.map_cons,
      List.map_nil, h.pend l, h.grps l, startCopy, Addr.read, (h.lane l).r32 _ hok.1]
    exact ⟨trivial, trivial⟩
  | cp_async_commit_group =>
    simp only [step, stepActive, onActive_true, lstep, AsyncState.commit, List.map_append,
      List.map_cons, List.map_nil, h.pend l, h.grps l]
    exact ⟨trivial, trivial⟩
  | cp_async_wait_group n =>
    simp only [step, stepActive, onActive_true, lstep, AsyncState.wait, List.map_drop, h.pend l,
      ← h.grps l, List.length_map]
    exact ⟨trivial, trivial⟩
  | st_shared_v4_b16 _ _ | st_shared_v2_b32 _ _ | st_shared_v4_b32 _ _ | st_global_v4_b32 _ _ =>
    simp only [step, stepActive, StoreFrame.async]; exact ⟨h.pend l, h.grps l⟩
  | _ => exact ⟨h.pend l, h.grps l⟩

theorem sim_step (ar : Arith) (D : Reg32 → Bool) (i : Instr) (hok : ok D i = true) (s : State)
    (aw : AW) (h : WSim D s aw) (m : GlobalMem)
    (hm : ∀ l d b, i = ld_global_b32 d b → s.global.read32 (b.read (aw l).regs.r64) = m.read32 (b.read (aw l).regs.r64)) :
    WSim D (step ar i s) (wstep ⟨s.params,m⟩ i aw) :=
  ⟨fun l => by
      simp only [wstep, lstep_regs]; exact sim_step_lane ar D i hok s l _ (h.lane l) m (hm l),
    fun l => (sim_step_async m ar D i hok s aw h l).1,
    fun l => (sim_step_async m ar D i hok s aw h l).2⟩

theorem lanes_congr (i : Instr) : ∀ (w1 w2 : WarpState) (act : Fin 32 → Bool),
    (∀ l, (w1 l).pred = (w2 l).pred) → i.lanes w1 act = i.lanes w2 act := by
  induction i with
  | guard p i ih => intro w1 w2 act h; simp only [Instr.lanes, h]; exact ih _ _ _ h
  | guard_not p i ih => intro w1 w2 act h; simp only [Instr.lanes, h]; exact ih _ _ _ h
  | _ => intro w1 w2 act _; rfl

theorem lanes_sim {D : Reg32 → Bool} {s : State} {aw : AW} (h : WSim D s aw) (i : Instr)
    (act : Fin 32 → Bool) : i.lanes s.warp act = i.lanes aw.regs act :=
  lanes_congr i _ _ act fun l => (h.lane l).pred

def noShfl (i : Instr) : Bool :=
  match i.core with
  | shfl_sync_bfly_b32 _ _ _ _ _ => false
  | _ => true

theorem ok_noShfl (D : Reg32 → Bool) (i : Instr) (h : ok D i = true) : noShfl i = true := by
  induction i with
  | guard p i ih =>
    simp only [ok, Bool.and_eq_true] at h; simp only [noShfl, Instr.core]; exact ih h.2
  | guard_not p i ih =>
    simp only [ok, Bool.and_eq_true] at h; simp only [noShfl, Instr.core]; exact ih h.2
  | shfl_sync_bfly_b32 _ _ _ _ _ => simp [ok] at h
  | _ => rfl

theorem control_sim {D : Reg32 → Bool} {s : State} {aw : AW} (h : WSim D s aw) (i : Instr)
    (hok : ok D i = true) : i.control s.warp = i.control aw.regs := by
  have hn := ok_noShfl D i hok
  unfold Instr.control
  rw [lanes_sim h i]
  unfold noShfl at hn
  split <;> first | rfl | simp_all

/-- a state that has the registers of the abstract warp (memory and async state are not used) -/
def AW.state (aw : AW) : State where
  warp := aw.regs
  shared := fun _ => 0
  global := fun _ => 0
  async := fun _ => { pending := [], groups := [], completed := 0 }
  params := { b32 := fun _ => 0, b64 := fun _ => 0 }

/-- Race exclusion and bounds use only access metadata. No equal-data exception is assumed. -/
def metaAcc (a : Access) : Access := { a with data := [] }

def ldRows (addr : Addr 32) (W : WarpState) : List Access :=
  (List.range 4).flatMap fun k =>
    (List.range 8).map fun i => ⟨.load, .shared (ldmatrixRowAddr addr W k i) 16, 16, []⟩

def aacc (i : Instr) (aw : AW) (lane : Fin 32) : List Access :=
  let s := (aw lane).regs
  match i with
  | cp_async_wait_group n =>
      (((aw lane).grps.take ((aw lane).grps.length - n)).flatten).map fun d =>
        Access.store (Range.shared d 16) 1 []
  | ld_global_b32 _ a => [⟨.load, .global (a.read s.r64) 4, 4, []⟩]
  | ld_global_b16 _ a => [⟨.load, .global (a.read s.r64) 2, 2, []⟩]
  | ld_shared_v2_b32 _ a => [⟨.load, .shared (a.read s.r32) 8, 8, []⟩]
  | st_shared_v4_b16 a _ | st_shared_v2_b32 a _ => [Access.store (.shared (a.read s.r32) 8) 8 []]
  | ld_shared_v4_b32 _ a => [⟨.load, .shared (a.read s.r32) 16, 16, []⟩]
  | st_shared_v4_b32 a _ => [Access.store (.shared (a.read s.r32) 16) 16 []]
  | st_global_v4_b32 a _ => [Access.store (.global (a.read s.r64) 16) 16 []]
  | ldmatrix_sync_aligned_m8n8_x4_shared_b16 _ a
  | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 _ a => ldRows a aw.regs
  | cp_async_cg_shared_global d a z =>
      [⟨.copyLoad, .global (a.read s.r64) (min (z.read s.r32).toNat 16), 16, []⟩,
       ⟨.copyStore, .shared (d.read s.r32) 16, 16, []⟩]
  | _ => []

def dynamicDefined (i : Instr) (s : State) (l : Fin 32) : Prop :=
  match i with
  | cp_async_cg_shared_global _ _ z => (z.read (s.warp l).r32).toNat ≤ 16
  | div_s32 _ _ b | rem_s32 _ _ b => b.read (s.warp l).r32 ≠ 0
  | _ => True

theorem defined_of (i : Instr) (s : State) (l : Fin 32) (hd : i.distinctDests = true)
    (h : dynamicDefined i s l) : i.defined s l := by
  cases i <;> exact ⟨hd, h⟩

theorem ok_core (D : Reg32 → Bool) (i : Instr) (h : ok D i = true) : ok D i.core = true := by
  induction i with
  | guard p i ih => simp only [ok, Bool.and_eq_true] at h; exact ih h.2
  | guard_not p i ih => simp only [ok, Bool.and_eq_true] at h; exact ih h.2
  | _ => exact h

def notGuard : Instr → Bool
  | Instr.guard _ _ | Instr.guard_not _ _ => false
  | _ => true

theorem core_notGuard (i : Instr) : notGuard i.core = true := by
  induction i with
  | guard p i ih => exact ih
  | guard_not p i ih => exact ih
  | _ => rfl

theorem acc_sim_aux (ar : Arith) {D : Reg32 → Bool} {s : State} {aw : AW} (h : WSim D s aw) (i : Instr)
    (hok : ok D i = true) (hc : notGuard i = true) (lane : Fin 32) : (i.accesses ar s lane).map metaAcc = aacc i aw lane := by
  have h64 : ∀ l, (s.warp l).r64 = (aw.state.warp l).r64 := fun l => (h.lane l).r64
  cases i with
  | guard p i => simp [notGuard] at hc
  | guard_not p i => simp [notGuard] at hc
  | ld_shared_v2_b32 dst addr | ld_shared_v4_b32 dst addr =>
    simp only [ok, Bool.and_eq_true, Bool.not_eq_true'] at hok
    simp only [aacc, Instr.accesses, Addr.read, (h.lane lane).r32 _ hok.2]; rfl
  | st_shared_v4_b16 addr src | st_shared_v2_b32 addr src | st_shared_v4_b32 addr src =>
    simp only [ok, Bool.not_eq_true'] at hok
    simp only [aacc, Instr.accesses, Addr.read, (h.lane lane).r32 _ hok]; rfl
  | ld_global_b16 _ addr | ld_global_b32 _ addr | st_global_v4_b32 addr _ =>
    simp only [aacc, Instr.accesses, Addr.read, h64]; rfl
  | ldmatrix_sync_aligned_m8n8_x4_shared_b16 dst addr =>
    simp only [ok, Bool.and_eq_true, Bool.not_eq_true'] at hok
    simp only [aacc, Instr.accesses, ldmatrixAccesses, ldRows, List.map_flatMap, List.map_map, Function.comp_def, metaAcc, State.load, ldmatrixRowAddr, Addr.read,
      (h.lane _).r32 _ hok.2]; rfl
  | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 dst addr =>
    simp only [ok, Bool.and_eq_true, Bool.not_eq_true'] at hok
    simp only [aacc, Instr.accesses, ldmatrixAccesses, ldRows, List.map_flatMap, List.map_map, Function.comp_def, metaAcc, State.load, ldmatrixRowAddr, Addr.read,
      (h.lane _).r32 _ hok.2]; rfl
  | cp_async_cg_shared_global dst src sz =>
    simp only [ok, Bool.and_eq_true, Bool.not_eq_true'] at hok
    simp only [aacc, Instr.accesses, startCopy, copySource, Addr.read, (h.lane lane).r32 _ hok.1, h64,
      sclean_read (h.lane lane) sz hok.2]; rfl
  | cp_async_wait_group n =>
    simp only [aacc, Instr.accesses, AsyncState.done, ← h.grps lane, List.length_map, ← List.map_take,
      ← List.map_flatten, List.map_map]
    rfl
  | atom_global_gpu_acq_rel_add_noftz_f16x2 _ _ _ | ld_global_v4_b32 _ _ | st_shared_b32 _ _
  => simp [ok] at hok
  | _ => rfl

/-- the accesses of the real step are the accesses of the abstract warp -/
theorem acc_sim (ar : Arith) {D : Reg32 → Bool} {s : State} {aw : AW} (h : WSim D s aw) (i : Instr)
    (hok : ok D i = true) (lane : Fin 32) : (i.core.accesses ar s lane).map metaAcc = aacc i.core aw lane :=
  acc_sim_aux ar h i.core (ok_core D i hok) (core_notGuard i) lane

theorem defined_sim {D : Reg32 → Bool} {s : State} {aw : AW} (h : WSim D s aw) (i : Instr)
    (hok : ok D i = true) (lane : Fin 32) : dynamicDefined i s lane ↔ dynamicDefined i aw.state lane := by
  cases i with
  | cp_async_cg_shared_global dst src sz =>
    simp only [ok, Bool.and_eq_true] at hok
    simp only [dynamicDefined, sclean_read (h.lane lane) sz hok.2]; rfl
  | div_s32 dst a b =>
    simp only [ok, Bool.and_eq_true] at hok
    simp only [dynamicDefined, sclean_read (h.lane lane) b hok.1]; rfl
  | rem_s32 dst a b =>
    simp only [ok, Bool.and_eq_true] at hok
    simp only [dynamicDefined, sclean_read (h.lane lane) b hok.1]; rfl
  | _ => exact Iff.rfl

/-- instructions with `Control.jump`, `sync`, `stop` have no access -/
def noAcc (i : Instr) : Bool :=
  match i with
  | ld_shared_v4_b32 _ _ | st_shared_v4_b32 _ _ | st_global_v4_b32 _ _
  | ldmatrix_sync_aligned_m8n8_x4_shared_b16 _ _ | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 _ _
  | atom_global_gpu_acq_rel_add_noftz_f16x2 _ _ _ | ld_global_b16 _ _ | ld_global_b32 _ _
  | ld_global_v4_b32 _ _ | ld_shared_v2_b32 _ _ | st_shared_b32 _ _ | st_shared_v2_b32 _ _
  | st_shared_v4_b16 _ _ | cp_async_cg_shared_global _ _ _ | cp_async_wait_group _ => false
  | _ => true

theorem noAcc_acc (ar : Arith) (i : Instr) (h : noAcc i = true) (s : State) (lane : Fin 32) :
    i.accesses ar s lane = [] := by
  cases i <;> first | rfl | simp [noAcc] at h

theorem noAcc_aacc (i : Instr) (h : noAcc i = true) (aw : AW) (lane : Fin 32) : aacc i aw lane = [] := by
  cases i <;> first | rfl | simp [noAcc] at h

end RaceLib

/-! ## Part 3: certificate for race freedom and memory safety -/

namespace RaceLib
open Instr

section Sched
variable {n : Nat} {ar : Arith} {K : List Instr}

theorem atBarrier_iff (c : Config n) : c.atBarrier = true ↔
    (∃ w, (c.pos w).status = Status.waiting) ∧ (∀ w, (c.pos w).status ≠ Status.running) ∧
    (∀ v w, (c.pos v).status = Status.waiting → (c.pos w).status = Status.waiting →
      (c.pos v).pc = (c.pos w).pc) := by
  simp [Config.atBarrier, List.any_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun v w hv hw => ?_⟩
    rcases h3 v w with h | h | h
    · exact absurd hv h
    · exact absurd hw h
    · exact h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, fun v w => ?_⟩
    by_cases hv : (c.pos v).status = Status.waiting
    · by_cases hw : (c.pos w).status = Status.waiting
      · exact Or.inr (Or.inr (h3 v w hv hw))
      · exact Or.inr (Or.inl hw)
    · exact Or.inl hv

theorem atBarrier_congr (c d : Config n) (h : c.pos = d.pos) : c.atBarrier = d.atBarrier := by
  unfold Config.atBarrier; rw [h]

theorem stepWarp_running (c : Config n) (w : Fin n) (h : (c.pos w).status = Status.running) :
    stepWarp ar K w c =
      (warpStep ar K (c.pos w).pc (c.block.view w)).map fun r => c.setWarp w r.1 r.2 := by
  simp [stepWarp, h]

theorem stepWarp_not_running (c : Config n) (w : Fin n) (h : (c.pos w).status ≠ Status.running) :
    stepWarp ar K w c = some c := by
  unfold stepWarp; split <;> simp_all

theorem release_block (c : Config n) : c.release.block = c.block := by
  unfold Config.release; split <;> rfl

theorem release_of_not (c : Config n) (h : c.atBarrier = false) : c.release = c := by
  simp [Config.release, h]

theorem release_pos_of (c : Config n) (h : c.atBarrier = true) (w : Fin n) :
    c.release.pos w = if (c.pos w).status = Status.waiting
      then { pc := (c.pos w).pc + 1, status := Status.running } else c.pos w := by
  simp [Config.release, h]

theorem release_atBarrier (c : Config n) : c.release.atBarrier = false := by
  cases hb : c.atBarrier with
  | false => rw [release_of_not c hb]; exact hb
  | true =>
    cases hr : c.release.atBarrier with
    | false => rfl
    | true =>
      obtain ⟨⟨w0, hw0⟩, _, _⟩ := (atBarrier_iff c).1 hb
      have h2 := ((atBarrier_iff c.release).1 hr).2.1 w0
      rw [release_pos_of c hb w0] at h2
      simp [hw0] at h2

theorem not_atBarrier_of_running (c : Config n) (w : Fin n)
    (h : (c.pos w).status = Status.running) : c.atBarrier = false := by
  cases hb : c.atBarrier with
  | false => rfl
  | true => exact absurd h (((atBarrier_iff c).1 hb).2.1 w)

theorem warpStep_cases {a : Nat} {s : State} {p : Pos} {s' : State}
    (h : warpStep ar K a s = some (p, s')) :
    ∃ i, K[a]? = some i ∧
      ((i.control s.warp = some Control.stop ∧ p = ⟨a, Status.done⟩ ∧ s' = s) ∨
       (i.control s.warp = some Control.sync ∧ p = ⟨a, Status.waiting⟩ ∧ s' = s) ∨
       (∃ t a', i.control s.warp = some (Control.jump t) ∧ findLabel K t = some a' ∧
          p = ⟨a', Status.running⟩ ∧ s' = s) ∨
       (i.control s.warp = some Control.next ∧ p = ⟨a + 1, Status.running⟩ ∧ s' = step ar i s)) := by
  unfold warpStep at h
  cases hk : K[a]? with
  | none => simp [hk] at h
  | some i =>
    refine ⟨i, rfl, ?_⟩
    simp only [hk] at h
    cases hc : i.control s.warp with
    | none => simp [hc] at h
    | some c =>
      simp only [hc] at h
      cases c with
      | next => simp at h; exact Or.inr (Or.inr (Or.inr ⟨rfl, h.1.symm, h.2.symm⟩))
      | jump t =>
        cases hf : findLabel K t with
        | none => simp [hf] at h
        | some a' =>
          simp [hf] at h
          exact Or.inr (Or.inr (Or.inl ⟨t, a', rfl, hf, h.1.symm, h.2.symm⟩))
      | stop => simp at h; exact Or.inl ⟨rfl, h.1.symm, h.2.symm⟩
      | sync => simp at h; exact Or.inr (Or.inl ⟨rfl, h.1.symm, h.2.symm⟩)

theorem step_params (ar : Arith) (i : Instr) : ∀ (act : Fin 32 → Bool) (s : State),
    (stepActive ar act i s).params = s.params := by
  induction i with
  | guard p i ih => intro act s; simp only [stepActive]; exact ih _ _
  | guard_not p i ih => intro act s; simp only [stepActive]; exact ih _ _
  | _ => intro act s; first | rfl | simp only [stepActive, StoreFrame.params]

/-- an instruction that does not go to the next instruction has no access -/
theorem control_noAcc (i : Instr) (w : WarpState) (c : Control) (h : i.control w = some c)
    (hc : c ≠ Control.next) : noAcc i.core = true := by
  unfold Instr.control at h
  split at h
  · next heq => rw [heq]; rfl
  · next heq => rw [heq]; rfl
  · next heq => rw [heq]; rfl
  · next heq => rw [heq]; rfl
  · cases hx : agree (i.lanes w fun _ => true) <;> simp [hx] at h; exact absurd h.symm hc
  · cases hx : agree (i.lanes w fun _ => true) <;> simp [hx] at h; exact absurd h.symm hc
  · cases hx : agree (i.lanes w fun _ => true) <;> simp [hx] at h; exact absurd h.symm hc
  · cases hx : agree (i.lanes w fun _ => true) with
    | none => simp [hx] at h
    | some b =>
      cases b <;> simp [hx] at h
      · exact absurd h.symm hc
      · exact absurd h.2.symm hc
  · simp at h; exact absurd h.symm hc

theorem events_not_running (c : Config n) (w : Fin n) (h : (c.pos w).status ≠ Status.running) :
    warpEvents ar K w c = [] := by
  unfold warpEvents; split <;> simp_all

theorem events_noAcc (c : Config n) (w : Fin n) (i : Instr) (hk : K[(c.pos w).pc]? = some i)
    (h : noAcc i.core = true) : warpEvents ar K w c = [] := by
  unfold warpEvents
  split
  · next instr hst hi =>
    rw [hk] at hi; cases hi
    simp [noAcc_acc ar i.core h]
  · rfl

theorem events_char (c : Config n) (w : Fin n) (i : Instr) (hk : K[(c.pos w).pc]? = some i)
    (f : Event n) (hf : f ∈ warpEvents ar K w c) :
    f.warp = w ∧ f.closed = false ∧ i.lanes (c.block.view w).warp (fun _ => true) f.lane = true ∧
      f.access ∈ i.core.accesses ar (c.block.view w) f.lane := by
  unfold warpEvents at hf
  split at hf
  · next instr hst hi =>
    rw [hk] at hi; cases hi
    rw [List.mem_flatMap] at hf
    obtain ⟨lane, _, hl⟩ := hf
    split at hl
    · next hact =>
      rw [List.mem_map] at hl
      obtain ⟨a, ha, rfl⟩ := hl
      exact ⟨rfl, rfl, hact, ha⟩
    · simp at hl
  · simp at hf

theorem overlap_isGlobal {r s : Range} (h : r.overlap s) : r.isGlobal = s.isGlobal := by
  cases r <;> cases s <;> simp [Range.overlap, Range.hasShared, Range.hasGlobal, Range.isGlobal] at h ⊢

theorem WSim.congr {D : Reg32 → Bool} {s t : State} {aw : AW} (h : WSim D s aw)
    (hw : t.warp = s.warp) (ha : t.async = s.async) : WSim D t aw :=
  ⟨fun l => by rw [hw]; exact h.lane l, fun l => by rw [ha]; exact h.pend l,
    fun l => by rw [ha]; exact h.grps l⟩

theorem dst_mem {number : Nat} {D : Reg32 → Bool} {s : State} {aw : AW} (h : WSim D s aw) (lane : Fin 32)
    (copy : AsyncCopy)
    (hop : (copy, number) ∈ (s.async lane).open) :
    copy.dst ∈ (aw lane).dsts := by
  have ho : copy ∈ (s.async lane).groups.flatten ∨ copy ∈ (s.async lane).pending := by
    rw [← List.mem_append]
    have hh := List.mem_map_of_mem (f := Prod.fst) hop
    simpa [AsyncState.open] using hh
  unfold ALane.dsts
  rw [← h.pend lane, ← h.grps lane, List.mem_append]
  rcases ho with ho | ho
  · left
    rw [List.mem_flatten] at ho ⊢
    obtain ⟨g, hg, hc⟩ := ho
    exact ⟨g.map (fun c => c.dst), List.mem_map_of_mem hg, List.mem_map_of_mem hc⟩
  · right; exact List.mem_map_of_mem ho

end Sched

/-- facts about the abstract machine of a kernel that give race freedom and memory safety.
`AI k w E pc aw`: warp `w` of block `k` can be at instruction `pc` with abstract state `aw`
after `E` barriers. `AllowS`: the accesses to shared memory that are permitted between barrier `E`
and the next barrier. `GOK`: the permitted accesses to global memory. `CopyOK`: the permitted
destinations of open copies. -/
structure Cert {gx gy gz n : Nat} (K : List Instr) (start : Grid gx gy gz n) (L : Launch) where
  D : Reg32 → Bool
  okK : ∀ (pc : Nat) (i : Instr), K[pc]? = some i → ok D i = true
  aw0 : BlockId gx gy gz → Fin n → AW
  sim0 : ∀ k w, WSim D ((start.view k).view w) (aw0 k w)
  AI : BlockId gx gy gz → Fin n → Nat → Nat → AW → Prop
  init : ∀ k w, AI k w 0 0 (aw0 k w)
  next : ∀ (k : BlockId gx gy gz) (w : Fin n) (E pc : Nat) (aw : AW) (i : Instr), AI k w E pc aw → K[pc]? = some i →
    i.control aw.regs = some Control.next → AI k w E (pc + 1) (wstep ⟨start.params,start.global⟩ i aw)
  jump : ∀ (k : BlockId gx gy gz) (w : Fin n) (E pc : Nat) (aw : AW) (i : Instr) (t : Label) (pc' : Nat), AI k w E pc aw → K[pc]? = some i →
    i.control aw.regs = some (Control.jump t) → findLabel K t = some pc' → AI k w E pc' aw
  pass : ∀ (k : BlockId gx gy gz) (w : Fin n) (E pc : Nat) (aw : AW) (i : Instr), AI k w E pc aw → K[pc]? = some i →
    i.control aw.regs = some Control.sync → AI k w (E + 1) (pc + 1) aw
  fin : ∀ (k : BlockId gx gy gz) (w w' : Fin n) (E pc pc' : Nat) (aw aw' : AW) (i i' : Instr), AI k w E pc aw → AI k w' E pc' aw' → K[pc]? = some i →
    K[pc']? = some i' → i.control aw.regs = some Control.stop →
    i'.control aw'.regs = some Control.sync → False
  distinct : ∀ (pc : Nat) (i : Instr), K[pc]? = some i → i.core.distinctDests = true
  syncPC : ∀ k w v E pc q aw av (i j : Instr), AI k w E pc aw → AI k v E q av →
    K[pc]? = some i → K[q]? = some j → (∃ b, i.core = .bar_sync b) →
    j.control av.regs = some Control.sync → pc = q
  noDone : ∀ k w v E pc q aw av (i j : Instr), AI k w E pc aw → AI k v E q av →
    K[pc]? = some i → K[q]? = some j → (∃ b, i.core = .bar_sync b) →
    j.control av.regs = some Control.stop → False
  returnOK : ∀ k w E pc aw (i : Instr), AI k w E pc aw → K[pc]? = some i → i.core = .ret →
    (∀ l, (aw l).dsts = []) ∧ ∀ v q av (j : Instr), AI k v E q av → K[q]? = some j →
      j.control av.regs = some Control.sync → False
  AllowS : BlockId gx gy gz → Nat → Fin n → Fin 32 → Access → Prop
  GOK : BlockId gx gy gz → Fin n → Fin 32 → Access → Prop
  load_nc : ∀ k w lane d j v l b, GOK k w lane ⟨.load,.global d 4,4,[]⟩ →
    GOK j v l (Access.store (.global b 16) 16 []) → ¬ (Range.global d 4).overlap (.global b 16)
  CopyOK : BlockId gx gy gz → Nat → Fin n → Fin 32 → BitVec 32 → Prop
  ev : ∀ (k : BlockId gx gy gz) (w : Fin n) (E pc : Nat) (aw : AW) (i : Instr) (lane : Fin 32) (a : Access), AI k w E pc aw → K[pc]? = some i →
    i.lanes aw.regs (fun _ => true) lane = true → a ∈ aacc i.core aw lane →
    (a.range.isGlobal = true → GOK k w lane a) ∧
    (a.range.isGlobal = false → a.kind ≠ AccessKind.copyLoad ∧ AllowS k E w lane a)
  allow_nc : ∀ (k : BlockId gx gy gz) (E : Nat) (w : Fin n) (l : Fin 32) (a : Access) (w' : Fin n) (l' : Fin 32) (a' : Access), AllowS k E w l a → AllowS k E w' l' a' → (w ≠ w' ∨ l ≠ l') →
    a.range.overlap a'.range → (a.write = true ∨ a'.write = true) → False
  gok_nc : ∀ (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32) (a : Access) (k' : BlockId gx gy gz) (w' : Fin n) (l' : Fin 32) (a' : Access), GOK k w l a → GOK k' w' l' a' → (k ≠ k' ∨ w ≠ w' ∨ l ≠ l') →
    a.range.overlap a'.range → (a.write = true ∨ a'.write = true) → False
  gok_self : ∀ (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32) (a a' : Access), GOK k w l a → GOK k w l a' → a.range.overlap a'.range →
    (a.write = true ∨ a'.write = true) → a.kind ≠ AccessKind.copyLoad
  copies : ∀ (k : BlockId gx gy gz) (w : Fin n) (E pc : Nat) (aw : AW) (lane : Fin 32) (d : BitVec 32), AI k w E pc aw → d ∈ (aw lane).dsts → CopyOK k E w lane d
  copy_nc : ∀ (k : BlockId gx gy gz) (E : Nat) (w : Fin n) (l : Fin 32) (d : BitVec 32) (w' : Fin n) (l' : Fin 32) (a : Access), CopyOK k E w l d → AllowS k E w' l' a → (w ≠ w' ∨ l ≠ l') →
    a.range.overlap (Range.shared d 16) → False
  own3 : ∀ (k : BlockId gx gy gz) (w : Fin n) (E pc : Nat) (aw : AW) (i : Instr) (lane : Fin 32) (a : Access) (d : BitVec 32), AI k w E pc aw → K[pc]? = some i →
    i.control aw.regs = some Control.next → i.lanes aw.regs (fun _ => true) lane = true →
    a ∈ aacc i.core aw lane → d ∈ (aw lane).dsts → d ∈ (lstep ⟨start.params,start.global⟩ i (aw lane)).dsts →
    a.range.overlap (Range.shared d 16) → False
  safe : ∀ (k : BlockId gx gy gz) (w : Fin n) (E pc : Nat) (aw : AW) (i : Instr) (lane : Fin 32), AI k w E pc aw → K[pc]? = some i →
    i.lanes aw.regs (fun _ => true) lane = true →
    dynamicDefined i.core aw.state lane ∧ ∀ a, a ∈ aacc i.core aw lane → a.safe L

namespace Cert
variable {gx gy gz n : Nat} {K : List Instr} {start : Grid gx gy gz n} {L : Launch}
variable (C : Cert K start L)

/-- invariant of one warp -/
def WInv (k : BlockId gx gy gz) (w : Fin n) (E : Nat) (p : Pos) (s : State) : Prop :=
  ∃ aw, C.AI k w E p.pc aw ∧ WSim C.D s aw ∧
    (p.status = Status.waiting → ∃ i, K[p.pc]? = some i ∧ i.control aw.regs = some Control.sync) ∧
    (p.status = Status.done → ∃ i, K[p.pc]? = some i ∧ i.control aw.regs = some Control.stop)

/-- invariant of the log of one block -/
def LogInv (k : BlockId gx gy gz) (E : Nat) (lg : List (Event n)) : Prop :=
  ∀ e, e ∈ lg → (e.access.range.isGlobal = true → C.GOK k e.warp e.lane (metaAcc e.access)) ∧
    (e.access.range.isGlobal = false →
      e.access.kind ≠ AccessKind.copyLoad ∧ (e.closed = true ∨ C.AllowS k E e.warp e.lane (metaAcc e.access)))

/-- invariant of one block -/
def BInv (k : BlockId gx gy gz) (c : Config n) (lg : List (Event n)) : Prop :=
  c.block.params = start.params ∧ c.atBarrier = false ∧
  ∃ E, (∀ w, C.WInv k w E (c.pos w) (c.block.view w)) ∧ C.LogInv k E lg

theorem winv_set {k : BlockId gx gy gz} {E : Nat} {c : Config n} {w : Fin n} {p : Pos} {s' : State}
    (hW : ∀ v, C.WInv k v E (c.pos v) (c.block.view v))
    (hw : ∃ aw, C.AI k w E p.pc aw ∧ WSim C.D s' aw ∧
      (p.status = Status.waiting → ∃ i, K[p.pc]? = some i ∧ i.control aw.regs = some Control.sync) ∧
      (p.status = Status.done → ∃ i, K[p.pc]? = some i ∧ i.control aw.regs = some Control.stop)) :
    ∀ v, C.WInv k v E ((c.setWarp w p s').pos v) ((c.setWarp w p s').block.view v) := by
  intro v
  by_cases hv : v = w
  · subst hv
    obtain ⟨aw, h1, h2, h3, h4⟩ := hw
    have hp : (c.setWarp v p s').pos v = p := by simp [Config.setWarp]
    rw [hp]
    exact ⟨aw, h1, h2.congr (by simp [Config.setWarp, Block.update, Block.view])
      (by simp [Config.setWarp, Block.update, Block.view]), h3, h4⟩
  · obtain ⟨aw, h1, h2, h3, h4⟩ := hW v
    have hp : (c.setWarp w p s').pos v = c.pos v := by simp [Config.setWarp, hv]
    rw [hp]
    exact ⟨aw, h1, h2.congr (by simp [Config.setWarp, Block.update, Block.view, hv])
      (by simp [Config.setWarp, Block.update, Block.view, hv]), h3, h4⟩

theorem logInv_append {k : BlockId gx gy gz} {E : Nat} {lg lg' : List (Event n)}
    (h : C.LogInv k E lg) (h' : C.LogInv k E lg') : C.LogInv k E (lg ++ lg') := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · exact h e he
  · exact h' e he

/-- one step of one warp keeps the invariant of the block and is no race in the block -/
def Stable (m : GlobalMem) := ∀ k w l d, C.GOK k w l ⟨.load,.global d 4,4,[]⟩ →
  m.read32 d = start.global.read32 d

theorem block_step (ar : Arith) (k : BlockId gx gy gz) (c : Config n) (lg : List (Event n))
    (hI : C.BInv k c lg) (hm : C.Stable c.block.global) (w : Fin n) (b : Config n) (hs : stepWarp ar K w c = some b) :
    C.BInv k b.release
      (if b.atBarrier then closeLog b (lg ++ warpEvents ar K w c) else lg ++ warpEvents ar K w c) ∧
    ¬ raceStep ar K w c b lg ∧
    (∀ f, f ∈ warpEvents ar K w c → f.access.range.isGlobal = true → C.GOK k w f.lane (metaAcc f.access)) := by
  obtain ⟨hpar, hnb, E, hW, hL⟩ := hI
  by_cases hr : (c.pos w).status = Status.running
  · rw [stepWarp_running c w hr] at hs
    cases hws : warpStep ar K (c.pos w).pc (c.block.view w) with
    | none => simp [hws] at hs
    | some r =>
      obtain ⟨p, s'⟩ := r
      simp only [hws, Option.map_some, Option.some.injEq] at hs
      subst hs
      obtain ⟨aw, hAI, hsim, -, -⟩ := hW w
      obtain ⟨i, hk, hcase⟩ := warpStep_cases hws
      have hok := C.okK _ _ hk
      have hctl : i.control (c.block.view w).warp = i.control aw.regs := control_sim hsim i hok
      have hparb : ∀ (p : Pos) (s' : State), (c.setWarp w p s').block.params = start.params :=
        fun _ _ => hpar
      -- the cases without events
      have quietCase : ∀ (ctl : Control), i.control aw.regs = some ctl → ctl ≠ Control.next →
          s' = c.block.view w →
          (∃ E', (∀ v, C.WInv k v E' ((c.setWarp w p s').release.pos v)
              ((c.setWarp w p s').release.block.view v)) ∧
            C.LogInv k E' (if (c.setWarp w p s').atBarrier then closeLog (c.setWarp w p s') lg
              else lg)) →
          C.BInv k (c.setWarp w p s').release
            (if (c.setWarp w p s').atBarrier then
              closeLog (c.setWarp w p s') (lg ++ warpEvents ar K w c)
             else lg ++ warpEvents ar K w c) ∧
          ¬ raceStep ar K w c (c.setWarp w p s') lg ∧
          (∀ f, f ∈ warpEvents ar K w c → f.access.range.isGlobal = true →
            C.GOK k w f.lane (metaAcc f.access)) := by
        intro ctl hc hne _ hE
        have hev : warpEvents ar K w c = [] :=
          events_noAcc c w i hk (control_noAcc i _ ctl hc hne)
        rw [hev, List.append_nil]
        refine ⟨⟨by rw [release_block]; exact hpar, release_atBarrier _, hE⟩, ?_, ?_⟩
        · rintro (⟨e, f, _, hf, _⟩ | ⟨f, g, hf, _⟩ | ⟨f, v, lane, number, copy, hf, _⟩) <;>
            (rw [hev] at hf; simp at hf)
        · intro f hf; simp at hf
      rcases hcase with ⟨hc, hp, hs'⟩ | ⟨hc, hp, hs'⟩ | ⟨t, a', hc, hlab, hp, hs'⟩ | ⟨hc, hp, hs'⟩
      · -- stop
        rw [hctl] at hc
        refine quietCase _ hc (by simp) hs' ?_
        have hW' := C.winv_set (w := w) (p := p) (s' := s') hW
          ⟨aw, by rw [hp]; exact hAI, by rw [hs']; exact hsim,
            (by rw [hp]; intro h; cases h), by rw [hp]; intro _; exact ⟨i, hk, hc⟩⟩
        have hnb' : (c.setWarp w p s').atBarrier = false := by
          cases hb : (c.setWarp w p s').atBarrier with
          | false => rfl
          | true =>
            obtain ⟨⟨v, hv⟩, _, _⟩ := (atBarrier_iff _).1 hb
            obtain ⟨awv, hAIv, _, hwv, _⟩ := hW' v
            obtain ⟨iv, hkv, hcv⟩ := hwv hv
            obtain ⟨aww, hAIw, _, _, hdw⟩ := hW' w
            have hpw : (c.setWarp w p s').pos w = p := by simp [Config.setWarp]
            rw [hpw] at hAIw hdw
            obtain ⟨iw, hkw, hcw⟩ := hdw (by rw [hp])
            exact absurd (C.fin k w v E _ _ aww awv iw iv hAIw hAIv hkw hkv hcw hcv) id
        rw [release_of_not _ hnb', hnb']
        exact ⟨E, hW', hL⟩
      · -- sync
        rw [hctl] at hc
        refine quietCase _ hc (by simp) hs' ?_
        have hW' := C.winv_set (w := w) (p := p) (s' := s') hW
          ⟨aw, by rw [hp]; exact hAI, by rw [hs']; exact hsim,
            by rw [hp]; intro _; exact ⟨i, hk, hc⟩, by rw [hp]; intro h; cases h⟩
        cases hb : (c.setWarp w p s').atBarrier with
        | false =>
          rw [release_of_not _ hb]
          exact ⟨E, hW', hL⟩
        | true =>
          have hall : ∀ v, ((c.setWarp w p s').pos v).status = Status.waiting := by
            intro v
            have hnr := ((atBarrier_iff _).1 hb).2.1 v
            cases hst : ((c.setWarp w p s').pos v).status with
            | running => exact absurd hst hnr
            | waiting => rfl
            | done =>
              obtain ⟨awv, hAIv, _, _, hdv⟩ := hW' v
              obtain ⟨iv, hkv, hcv⟩ := hdv hst
              obtain ⟨aww, hAIw, _, hww, _⟩ := hW' w
              have hpw : (c.setWarp w p s').pos w = p := by simp [Config.setWarp]
              rw [hpw] at hAIw hww
              obtain ⟨iw, hkw, hcw⟩ := hww (by rw [hp])
              exact absurd (C.fin k v w E _ _ awv aww iv iw hAIv hAIw hkv hkw hcv hcw) id
          refine ⟨E + 1, fun v => ?_, ?_⟩
          · rw [release_pos_of _ hb v, release_block]
            simp only [hall v, ↓reduceIte]
            obtain ⟨awv, hAIv, hsimv, hwv, _⟩ := hW' v
            obtain ⟨iv, hkv, hcv⟩ := hwv (hall v)
            exact ⟨awv, C.pass k v E _ awv iv hAIv hkv hcv, hsimv,
              fun h => (by cases h), fun h => (by cases h)⟩
          · intro e he
            simp only [↓reduceIte, closeLog, List.mem_map] at he
            obtain ⟨e0, he0, rfl⟩ := he
            have h0 := hL e0 he0
            by_cases hcp : e0.access.kind ≠ AccessKind.copyLoad
            · have hif : (if ((c.setWarp w p s').pos e0.warp).status = Status.waiting ∧
                  e0.access.kind ≠ AccessKind.copyLoad then ({ e0 with closed := true } : Event n) else e0) =
                  { e0 with closed := true } := by
                simp [hall e0.warp, hcp]
              rw [hif]
              exact ⟨h0.1, fun _ => ⟨hcp, Or.inl rfl⟩⟩
            · have hif : (if ((c.setWarp w p s').pos e0.warp).status = Status.waiting ∧
                  e0.access.kind ≠ AccessKind.copyLoad then ({ e0 with closed := true } : Event n) else e0) =
                  e0 := by
                rw [ite_eq_right_iff]
                intro h
                exact absurd h.2 hcp
              rw [hif]
              exact ⟨h0.1, fun hg => absurd (h0.2 hg).1 hcp⟩
      · -- jump
        rw [hctl] at hc
        refine quietCase _ hc (by simp) hs' ?_
        have hW' := C.winv_set (w := w) (p := p) (s' := s') hW
          ⟨aw, by rw [hp]; exact C.jump k w E _ aw i t a' hAI hk hc hlab, by rw [hs']; exact hsim,
            (by rw [hp]; intro h; cases h), by rw [hp]; intro h; cases h⟩
        have hnb' : (c.setWarp w p s').atBarrier = false :=
          not_atBarrier_of_running _ w (by simp [Config.setWarp, hp])
        rw [release_of_not _ hnb', hnb']
        exact ⟨E, hW', hL⟩
      · -- next
        rw [hctl] at hc
        have hst : (c.block.view w).params = start.params := hpar
        have hsim' : WSim C.D s' (wstep ⟨start.params,start.global⟩ i aw) := by
          rw [hs', ← hst]
          apply sim_step ar C.D i hok _ aw hsim
          rintro l d b rfl
          exact hm k w l _ ((C.ev k w E _ aw _ l ⟨.load,.global (b.read (aw l).regs.r64) 4,4,[]⟩ hAI hk rfl (by simp [Instr.core,aacc])).1 rfl)
        have hW' := C.winv_set (w := w) (p := p) (s' := s') hW
          ⟨wstep ⟨start.params,start.global⟩ i aw, by rw [hp]; exact C.next k w E _ aw i hAI hk hc, hsim',
            (by rw [hp]; intro h; cases h), by rw [hp]; intro h; cases h⟩
        have hnb' : (c.setWarp w p s').atBarrier = false :=
          not_atBarrier_of_running _ w (by simp [Config.setWarp, hp])
        -- facts about the new events
        have hevs : ∀ f, f ∈ warpEvents ar K w c → f.warp = w ∧
            i.lanes aw.regs (fun _ => true) f.lane = true ∧ metaAcc f.access ∈ aacc i.core aw f.lane := by
          intro f hf
          obtain ⟨h1, _, h3, h4⟩ := events_char c w i hk f hf
          rw [lanes_sim hsim] at h3
          rw [← acc_sim ar hsim i hok]
          exact ⟨h1, h3, List.mem_map_of_mem h4⟩
        have hevL : C.LogInv k E (warpEvents ar K w c) := by
          intro f hf
          obtain ⟨h1, h3, h4⟩ := hevs f hf
          have := C.ev k w E _ aw i f.lane (metaAcc f.access) hAI hk h3 h4
          rw [h1]
          exact ⟨this.1, fun hg => ⟨(this.2 hg).1, Or.inr (this.2 hg).2⟩⟩
        refine ⟨⟨by rw [release_block]; exact hpar, release_atBarrier _, ?_⟩, ?_, ?_⟩
        · rw [release_of_not _ hnb', hnb']
          exact ⟨E, hW', C.logInv_append hL hevL⟩
        · rintro (⟨e, f, he, hf, hconf, hnord⟩ | ⟨f, g, hf, hg, hne, hconf, -⟩ |
            ⟨f, v, lane, number, copy, hf, hb, ha, hov⟩)
          · -- rule 1
            obtain ⟨hfw, hfl, hfa⟩ := hevs f hf
            have hfev := C.ev k w E _ aw i f.lane (metaAcc f.access) hAI hk hfl hfa
            have hel := hL e he
            have hgl := overlap_isGlobal hconf.1
            apply hnord
            cases hge : e.access.range.isGlobal with
            | true =>
              have hgf : f.access.range.isGlobal = true := by rw [← hgl, hge]
              by_cases same : e.warp = w ∧ e.lane = f.lane
              · have hGe := hel.1 hge
                rw [same.1, same.2] at hGe
                exact Or.inl ⟨by rw [same.1, hfw], same.2,
                  C.gok_self k w f.lane (metaAcc e.access) (metaAcc f.access) hGe (hfev.1 hgf) hconf.1 hconf.2⟩
              · exfalso
                refine C.gok_nc k e.warp e.lane (metaAcc e.access) k w f.lane (metaAcc f.access) (hel.1 hge) (hfev.1 hgf)
                  (Or.inr ?_) hconf.1 hconf.2
                by_cases hw' : e.warp = w
                · exact Or.inr fun hl' => same ⟨hw', hl'⟩
                · exact Or.inl hw'
            | false =>
              have hgf : f.access.range.isGlobal = false := by rw [← hgl, hge]
              obtain ⟨hcp, hcl | hal⟩ := hel.2 hge
              · exact Or.inr hcl
              · by_cases same : e.warp = w ∧ e.lane = f.lane
                · exact Or.inl ⟨by rw [same.1, hfw], same.2, hcp⟩
                · exfalso
                  refine C.allow_nc k E e.warp e.lane (metaAcc e.access) w f.lane (metaAcc f.access) hal (hfev.2 hgf).2
                    ?_ hconf.1 hconf.2
                  by_cases hw' : e.warp = w
                  · exact Or.inr fun hl' => same ⟨hw', hl'⟩
                  · exact Or.inl hw'
          · -- rule 2
            obtain ⟨_, hfl, hfa⟩ := hevs f hf
            obtain ⟨_, hgl, hga⟩ := hevs g hg
            have hfev := C.ev k w E _ aw i f.lane (metaAcc f.access) hAI hk hfl hfa
            have hgev := C.ev k w E _ aw i g.lane (metaAcc g.access) hAI hk hgl hga
            have hglob := overlap_isGlobal hconf.1
            cases hge : f.access.range.isGlobal with
            | true =>
              exact C.gok_nc k w f.lane (metaAcc f.access) k w g.lane (metaAcc g.access) (hfev.1 hge)
                (hgev.1 (by simp only [metaAcc, ← hglob, hge])) (Or.inr (Or.inr hne)) hconf.1 hconf.2
            | false =>
              exact C.allow_nc k E w f.lane (metaAcc f.access) w g.lane (metaAcc g.access) (hfev.2 hge).2
                (hgev.2 (by simp only [metaAcc, ← hglob, hge])).2 (Or.inr hne) hconf.1 hconf.2
          · -- rule 3
            obtain ⟨_, hfl, hfa⟩ := hevs f hf
            have hfev := C.ev k w E _ aw i f.lane (metaAcc f.access) hAI hk hfl hfa
            have hgf : f.access.range.isGlobal = false := by rw [overlap_isGlobal hov]; rfl
            by_cases same : v = w ∧ lane = f.lane
            · obtain ⟨rfl, rfl⟩ := same
              have h1 : copy.dst ∈ (aw f.lane).dsts := dst_mem hsim f.lane copy hb
              have h2 : copy.dst ∈ (lstep ⟨start.params,start.global⟩ i (aw f.lane)).dsts := by
                refine dst_mem (number := number) hsim' f.lane copy ?_
                have : (c.setWarp v p s').block.async v = s'.async := by
                  simp [Config.setWarp, Block.update]
                unfold Block.copyOpen at ha
                rw [this] at ha
                exact ha
              exact C.own3 k v E _ aw i f.lane (metaAcc f.access) copy.dst hAI hk hc hfl hfa h1 h2 hov
            · obtain ⟨awv, hAIv, hsimv, _, _⟩ := hW v
              have h1 : copy.dst ∈ (awv lane).dsts := dst_mem hsimv lane copy hb
              refine C.copy_nc k E v lane copy.dst w f.lane (metaAcc f.access)
                (C.copies k v E _ awv lane copy.dst hAIv h1) (hfev.2 hgf).2 ?_ hov
              by_cases hv' : v = w
              · exact Or.inr fun hl' => same ⟨hv', hl'⟩
              · exact Or.inl hv'
        · intro f hf hg
          obtain ⟨_, hfl, hfa⟩ := hevs f hf
          exact (C.ev k w E _ aw i f.lane (metaAcc f.access) hAI hk hfl hfa).1 hg
  · rw [stepWarp_not_running c w hr] at hs
    cases hs
    have hev : warpEvents ar K w c = [] := events_not_running c w hr
    rw [hev, List.append_nil, release_of_not _ hnb, hnb]
    refine ⟨⟨hpar, hnb, E, hW, hL⟩, ?_, ?_⟩
    · rintro (⟨e, f, _, hf, _⟩ | ⟨f, g, hf, _⟩ | ⟨f, v, lane, number, copy, hf, _⟩) <;>
        (rw [hev] at hf; simp at hf)
    · intro f hf; simp at hf

theorem block_safe (ar : Arith) (k : BlockId gx gy gz) (c : Config n) (lg : List (Event n))
    (hI : C.BInv k c lg) (w : Fin n) : safeStep ar L K w c := by
  obtain ⟨_, _, E, hW, _⟩ := hI
  obtain ⟨aw, hAI, hsim, _, _⟩ := hW w
  unfold safeStep
  split
  · next instr hst hk =>
    constructor
    · unfold Config.safeControl
      split
      · next b he =>
        intro v
        obtain ⟨av, hv, _, wait, done⟩ := hW v
        constructor
        · intro hd
          obtain ⟨j, hj, hc⟩ := done hd
          exact C.noDone _ _ _ _ _ _ _ _ _ _ hAI hv hk hj ⟨b, he⟩ hc
        · intro hw
          obtain ⟨j, hj, hc⟩ := wait hw
          exact (C.syncPC _ _ _ _ _ _ _ _ _ _ hAI hv hk hj ⟨b, he⟩ hc).symm
      · next he =>
        obtain ⟨hd, hn⟩ := C.returnOK _ _ _ _ _ _ hAI hk he
        constructor
        · intro v hw
          obtain ⟨av, hv, _, wait, _⟩ := hW v
          obtain ⟨j, hj, hc⟩ := wait hw
          exact hn _ _ _ _ hv hj hc
        · intro l
          apply List.eq_nil_iff_forall_not_mem.mpr
          rintro ⟨copy, number⟩ hm
          have hh := dst_mem hsim l copy (number := number) hm
          rw [hd] at hh
          cases hh
      · trivial
    intro lane hl
    have hok := C.okK _ _ hk
    rw [lanes_sim hsim] at hl
    obtain ⟨h1, h2⟩ := C.safe k w E _ aw instr lane hAI hk hl
    refine ⟨defined_of _ _ _ (C.distinct _ _ hk) ((defined_sim hsim instr.core (ok_core _ _ hok) lane).2 h1), fun a ha => ?_⟩
    apply h2 (metaAcc a)
    rw [← acc_sim ar hsim instr hok]
    exact List.mem_map_of_mem ha
  · trivial

/-- invariant of the grid -/
def GInv (c : GridConfig gx gy gz n) (log : BlockId gx gy gz → List (Event n)) : Prop :=
  C.Stable c.grid.global ∧ ∀ k, C.BInv k (c.view k) (log k)

theorem ginv_start : C.GInv (GridConfig.start start) (fun _ => []) := by
  refine ⟨fun _ _ _ _ _ => rfl, ?_⟩
  intro k
  refine ⟨rfl, ?_, 0, fun w => ⟨C.aw0 k w, C.init k w, C.sim0 k w, ?_, ?_⟩, ?_⟩
  · cases hb : ((GridConfig.start start).view k).atBarrier with
    | false => rfl
    | true =>
      obtain ⟨⟨w, hw⟩, _, _⟩ := (atBarrier_iff _).1 hb
      cases hw
  · intro h; cases h
  · intro h; cases h
  · intro e he; simp at he

theorem view_setBlock_self (c : GridConfig gx gy gz n) (k : BlockId gx gy gz) (b : Config n)
    (h : b.block.params = c.grid.params) : (c.setBlock k b).view k = b := by
  obtain ⟨⟨bw, ba, bs, bg, bp⟩, bpos⟩ := b
  simp only at h
  simp [GridConfig.setBlock, GridConfig.view, Grid.update, Grid.view, h]

theorem binv_other (c : GridConfig gx gy gz n) (k j : BlockId gx gy gz) (b : Config n)
    (lg : List (Event n)) (hj : j ≠ k) (h : C.BInv j (c.view j) lg) :
    C.BInv j ((c.setBlock k b).view j) lg := by
  obtain ⟨hpar, hnb, E, hW, hL⟩ := h
  have hpos : ((c.setBlock k b).view j).pos = (c.view j).pos := by
    simp [GridConfig.setBlock, GridConfig.view, hj]
  refine ⟨hpar, by rw [atBarrier_congr _ _ hpos]; exact hnb, E, fun w => ?_, hL⟩
  obtain ⟨aw, h1, h2, h3, h4⟩ := hW w
  rw [hpos]
  exact ⟨aw, h1, h2.congr (by simp [GridConfig.setBlock, GridConfig.view, Grid.update, Grid.view,
      Block.view, hj])
    (by simp [GridConfig.setBlock, GridConfig.view, Grid.update, Grid.view, Block.view, hj]),
    h3, h4⟩

theorem grid_params (c : GridConfig gx gy gz n) (log : BlockId gx gy gz → List (Event n))
    (h : C.GInv c log) (k : BlockId gx gy gz) : c.grid.params = start.params := (h.2 k).1

theorem foldKeep {α β γ : Type} (f : α → β → α) (g : α → γ) (xs : List β) (s : α)
    (h : ∀ a b, b ∈ xs → g (f a b) = g a) : g (xs.foldl f s) = g s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih _ (fun a b hb => h a b (List.mem_cons_of_mem _ hb)), h _ _ (by simp)]

theorem writeKeep (m : GlobalMem) (d b : BitVec 64) (xs : List (BitVec 8)) (hl : xs.length = 16)
    (hn : ¬ (Range.global d 4).overlap (.global b 16)) :
    (m.writeBytes b xs).read32 d = m.read32 d := by
  unfold Mem.read32
  congr 1
  apply List.map_congr_left
  intro i hi
  apply foldKeep _ (fun q : GlobalMem => q (d + BitVec.ofNat 64 i))
  rintro a ⟨x,j⟩ hj
  have hj' := (List.mem_zipIdx hj).2.1
  simp only [Mem.write8]
  apply ite_eq_right
  intro eq
  exact hn (.inr ⟨_,⟨i,List.mem_range.mp hi,rfl⟩,j,by omega,eq.symm⟩)

theorem dataLen (x : List Reg32) (s : LaneState) :
    (x.flatMap (fun r => bytes32 (s.r32 r))).length = x.length * 4 := by
  induction x with
  | nil => rfl
  | cons r x ih => rw [List.flatMap_cons,List.length_append,ih,List.length_cons]; simp [bytes32]; omega

theorem frameG (ar : Arith) (s : State) (D : Reg32 → Bool) (d : BitVec 64) (i : Instr)
    (hok : ok D i = true) (act : Fin 32 → Bool)
    (h : ∀ l b v, i.core = st_global_v4_b32 b v → i.lanes s.warp act l = true →
      ¬ (Range.global d 4).overlap (.global (b.read (s.warp l).r64) 16)) :
    (stepActive ar act i s).global.read32 d = s.global.read32 d := by
  induction i generalizing act with
  | guard p i ih | guard_not p i ih =>
    simp only [ok,Bool.and_eq_true] at hok
    exact ih hok.2 _ h
  | st_global_v4_b32 b v =>
    apply StoreFrame.fold _ (fun q : State => q.global.read32 d)
    intro a l
    split
    · next hl =>
      apply writeKeep _ _ _ (v.toList.flatMap (fun r => bytes32 ((s.warp l).r32 r)))
      · rw [dataLen]; simp
      · exact h l b v rfl hl
    · rfl
  | st_shared_v4_b16 _ _ | st_shared_v2_b32 _ _ | st_shared_v4_b32 _ _ =>
    apply StoreFrame.fold _ (fun q : State => q.global.read32 d)
    intro a l
    split <;> rfl
  | cp_async_wait_group n =>
    apply StoreFrame.fold _ (fun q : State => q.global.read32 d)
    intro a l
    split
    · apply foldKeep _ (fun q : State => q.global.read32 d)
      intro c b hb
      simp only [Instr.accesses,List.mem_map] at hb
      obtain ⟨x,_,rfl⟩ := hb
      rfl
    · rfl
  | _ => first | rfl | simp [ok] at hok

theorem preserve (ar : Arith) (k : BlockId gx gy gz) (c : Config n) (lg : List (Event n))
    (hI : C.BInv k c lg) (hm : C.Stable c.block.global) (w : Fin n) (b : Config n)
    (hs : stepWarp ar K w c = some b) : C.Stable b.release.block.global := by
  rw [release_block]
  by_cases hr : (c.pos w).status = Status.running
  · rw [stepWarp_running c w hr] at hs
    cases hws : warpStep ar K (c.pos w).pc (c.block.view w) with
    | none => simp [hws] at hs
    | some r =>
      obtain ⟨p,t⟩ := r
      simp only [hws,Option.map_some,Option.some.injEq] at hs
      subst hs
      obtain ⟨_,_,E,hW,_⟩ := hI
      obtain ⟨aw,hAI,hsim,_,_⟩ := hW w
      obtain ⟨i,hk,hcase⟩ := warpStep_cases hws
      rcases hcase with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,_,_,_,rfl⟩|⟨_,_,rfl⟩
      · exact hm
      · exact hm
      · exact hm
      intro j v l d hd
      apply Eq.trans _ (hm j v l d hd)
      apply frameG ar (c.block.view w) C.D d i (C.okK _ _ hk) (fun _ => true)
      intro lane a src eq hl
      apply C.load_nc j v l d k w lane _ hd
      rw [lanes_sim hsim] at hl
      refine (C.ev k w E _ aw i lane _ hAI hk hl ?_).1 rfl
      simp only [eq,aacc,Addr.read,(hsim.lane lane).r64,List.mem_singleton]
  · rw [stepWarp_not_running c w hr] at hs
    cases hs; exact hm

theorem trace_inv (ar : Arith) : ∀ (sched : List (BlockId gx gy gz × Fin n))
    (c : GridConfig gx gy gz n) (log : BlockId gx gy gz → List (Event n))
    (c' : GridConfig gx gy gz n) (log' : BlockId gx gy gz → List (Event n)),
    C.GInv c log → traceGrid ar K sched c log = some (c', log') → C.GInv c' log' := by
  intro sched
  induction sched with
  | nil =>
    intro c log c' log' h ht
    simp only [traceGrid, Option.some.injEq, Prod.mk.injEq] at ht
    rw [← ht.1, ← ht.2]; exact h
  | cons kw rest ih =>
    intro c log c' log' h ht
    obtain ⟨k, w⟩ := kw
    simp only [traceGrid] at ht
    cases hs : stepWarp ar K w (c.view k) with
    | none => simp [hs] at ht
    | some b =>
      simp only [hs, Option.bind_some] at ht
      refine ih _ _ _ _ ?_ ht
      obtain ⟨hB, _, _⟩ := C.block_step ar k (c.view k) (log k) (h.2 k) h.1 w b hs
      refine ⟨C.preserve ar _ _ _ (h.2 k) h.1 w b hs, ?_⟩
      intro j
      by_cases hj : j = k
      · subst hj
        rw [view_setBlock_self c j b.release (by rw [hB.1]; exact ((h.2 j).1).symm)]
        simp only [↓reduceIte]
        exact hB
      · simp only [hj, ↓reduceIte]
        exact C.binv_other c k j b.release (log j) hj (h.2 j)

theorem trace_run (ar : Arith) : ∀ (sched : List (BlockId gx gy gz × Fin n))
    (c : GridConfig gx gy gz n) (log : BlockId gx gy gz → List (Event n)) (c' : GridConfig gx gy gz n),
    runGrid ar K sched c = some c' → ∃ log', traceGrid ar K sched c log = some (c', log') := by
  intro sched
  induction sched with
  | nil =>
    intro c log c' h
    simp only [runGrid, Option.some.injEq] at h
    exact ⟨log, by simp [traceGrid, h]⟩
  | cons kw rest ih =>
    intro c log c' h
    obtain ⟨k, w⟩ := kw
    simp only [runGrid] at h
    cases hs : stepWarp ar K w (c.view k) with
    | none => simp [hs] at h
    | some b =>
      simp only [hs, Option.bind_some] at h
      obtain ⟨log', hl⟩ := ih _ (fun j =>
        if j = k then
          (if b.atBarrier then closeLog b (log k ++ warpEvents ar K w (c.view k))
           else log k ++ warpEvents ar K w (c.view k))
        else log j) _ h
      exact ⟨log', by simp only [traceGrid, hs, Option.bind_some]; exact hl⟩

/-- a certificate gives race freedom -/
theorem raceFree (C : Cert K start L) (ar : Arith) : gridRaceFree ar K start := by
  intro sched c log ht k w b hs
  have hG := C.trace_inv ar sched _ _ c log C.ginv_start ht
  obtain ⟨_, hrace, hglob⟩ := C.block_step ar k (c.view k) (log k) (hG.2 k) hG.1 w b hs
  refine ⟨hrace, ?_⟩
  rintro ⟨j, e, f, hjk, he, hf, hge, hconf⟩
  obtain ⟨_, _, E, _, hLj⟩ := hG.2 j
  have hgf : f.access.range.isGlobal = true := by rw [← overlap_isGlobal hconf.1, hge]
  exact C.gok_nc j e.warp e.lane (metaAcc e.access) k w f.lane (metaAcc f.access) ((hLj e he).1 hge) (hglob f hf hgf)
    (Or.inl hjk) hconf.1 hconf.2

/-- a certificate gives memory safety -/
theorem safeGrid (C : Cert K start L) (ar : Arith) : _root_.gridSafe ar L K start := by
  intro sched c hr k w
  obtain ⟨log, ht⟩ := trace_run ar sched _ (fun _ => []) c hr
  have hG := C.trace_inv ar sched _ _ c log C.ginv_start ht
  exact C.block_safe ar k (c.view k) (log k) (hG.2 k) w

end Cert
end RaceLib

/-! ## Part 4: helpers for a certificate of a kernel -/

namespace RaceLib
open Instr

/-- all instructions that satisfy `f` have their index in `l` (the list starts at index `p`) -/
def checkFrom (f : Instr → Bool) (l : List Nat) : List Instr → Nat → Bool
  | [], _ => true
  | i :: r, p => (!f i || l.contains p) && checkFrom f l r (p + 1)

theorem checkFrom_sound (f : Instr → Bool) (l : List Nat) : ∀ (K : List Instr) (p0 : Nat),
    checkFrom f l K p0 = true → ∀ (n : Nat) (i : Instr), K[n]? = some i → f i = true → (p0 + n) ∈ l
  | [], _, _, n, i, h, _ => by simp at h
  | a :: r, p0, hc, n, i, h, hf => by
      simp only [checkFrom, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        rcases hc.1 with h1 | h1
        · rw [hf] at h1; cases h1
        · simpa using h1
      | succ m =>
        have := checkFrom_sound f l r (p0 + 1) hc.2 m i (by simpa using h) hf
        rw [show p0 + (m + 1) = p0 + 1 + m by omega]; exact this

theorem all_get (f : Instr → Bool) (K : List Instr) (h : K.all f = true) (pc : Nat) (i : Instr)
    (hk : K[pc]? = some i) : f i = true :=
  List.all_eq_true.1 h i (List.mem_of_getElem? hk)

def isBar (i : Instr) : Bool := match i.core with | bar_sync _ => true | _ => false
def isRet (i : Instr) : Bool := match i.core with | ret => true | _ => false
def isBra (i : Instr) : Bool := match i.core with | bra _ => true | bra_uni _ => true | _ => false

theorem control_sync (i : Instr) (w : WarpState) (h : i.control w = some Control.sync) :
    isBar i = true := by
  unfold Instr.control at h
  unfold isBar
  split at h
  · cases hx : agree (i.lanes w fun _ => true) with
    | none => simp [hx] at h
    | some b => cases b <;> simp [hx] at h
  · cases hx : agree (i.lanes w fun _ => true) with
    | none => simp [hx] at h
    | some b => cases b <;> simp [hx] at h
  · cases hx : agree (i.lanes w fun _ => true) with
    | none => simp [hx] at h
    | some b => cases b <;> simp [hx] at h
  · next heq => rw [heq]
  · cases hx : agree (i.lanes w fun _ => true) <;> simp [hx] at h
  · cases hx : agree (i.lanes w fun _ => true) <;> simp [hx] at h
  · cases hx : agree (i.lanes w fun _ => true) <;> simp [hx] at h
  · cases hx : agree (i.lanes w fun _ => true) with
    | none => simp [hx] at h
    | some b => cases b <;> simp [hx] at h
  · simp at h

theorem control_stop (i : Instr) (w : WarpState) (h : i.control w = some Control.stop) :
    isRet i = true := by
  unfold Instr.control at h
  unfold isRet
  split at h
  · cases hx : agree (i.lanes w fun _ => true) with
    | none => simp [hx] at h
    | some b => cases b <;> simp [hx] at h
  · cases hx : agree (i.lanes w fun _ => true) with
    | none => simp [hx] at h
    | some b => cases b <;> simp [hx] at h
  · next heq => rw [heq]
  · cases hx : agree (i.lanes w fun _ => true) with
    | none => simp [hx] at h
    | some b => cases b <;> simp [hx] at h
  · cases hx : agree (i.lanes w fun _ => true) <;> simp [hx] at h
  · cases hx : agree (i.lanes w fun _ => true) <;> simp [hx] at h
  · cases hx : agree (i.lanes w fun _ => true) <;> simp [hx] at h
  · cases hx : agree (i.lanes w fun _ => true) with
    | none => simp [hx] at h
    | some b => cases b <;> simp [hx] at h
  · simp at h

/-- a jump is a `bra` and all lanes take it -/
theorem control_jump (i : Instr) (w : WarpState) (t : Label)
    (h : i.control w = some (Control.jump t)) :
    isBra i = true ∧ agree (i.lanes w fun _ => true) = some true := by
  unfold Instr.control at h
  unfold isBra
  split at h
  · next heq =>
    cases hx : agree (i.lanes w fun _ => true) with
    | none => simp [hx] at h
    | some b => cases b <;> simp [hx] at h; rw [heq]; exact ⟨rfl, rfl⟩
  · next heq =>
    cases hx : agree (i.lanes w fun _ => true) with
    | none => simp [hx] at h
    | some b => cases b <;> simp [hx] at h; rw [heq]; exact ⟨rfl, rfl⟩
  · cases hx : agree (i.lanes w fun _ => true) with
    | none => simp [hx] at h
    | some b => cases b <;> simp [hx] at h
  · cases hx : agree (i.lanes w fun _ => true) with
    | none => simp [hx] at h
    | some b => cases b <;> simp [hx] at h
  · cases hx : agree (i.lanes w fun _ => true) <;> simp [hx] at h
  · cases hx : agree (i.lanes w fun _ => true) <;> simp [hx] at h
  · cases hx : agree (i.lanes w fun _ => true) <;> simp [hx] at h
  · cases hx : agree (i.lanes w fun _ => true) with
    | none => simp [hx] at h
    | some b => cases b <;> simp [hx] at h
  · simp at h

theorem agree_true_all (act : Fin 32 → Bool) (h : agree act = some true) (l : Fin 32) :
    act l = true := by
  unfold agree at h
  split at h
  · next ha => exact List.all_eq_true.1 ha l (List.mem_finRange l)
  · split at h <;> simp at h

theorem agree_false_all (act : Fin 32 → Bool) (h : agree act = some false) (l : Fin 32) :
    act l = false := by
  unfold agree at h
  split at h
  · simp at h
  · split at h
    · next ha => simpa using List.all_eq_true.1 ha l (List.mem_finRange l)
    · simp at h

/-- a guarded `bra` that goes to the next instruction: no lane takes it -/
theorem control_bra_next (p : PredReg) (t : Label) (w : WarpState)
    (h : (Instr.guard p (bra t)).control w = some Control.next) (l : Fin 32) :
    (w l).pred p = false := by
  simp only [Instr.control, Instr.core, Instr.lanes, Bool.true_and] at h
  cases hx : agree (fun lane => (w lane).pred p) with
  | none => rw [hx] at h; simp at h
  | some b =>
    cases b with
    | true => rw [hx] at h; simp at h
    | false => exact agree_false_all _ hx l

theorem control_bra_jump (p : PredReg) (t : Label) (w : WarpState) (t' : Label)
    (h : (Instr.guard p (bra t)).control w = some (Control.jump t')) (l : Fin 32) :
    (w l).pred p = true ∧ t' = t := by
  simp only [Instr.control, Instr.core, Instr.lanes, Bool.true_and] at h
  cases hx : agree (fun lane => (w lane).pred p) with
  | none => rw [hx] at h; simp at h
  | some b =>
    cases b with
    | false => rw [hx] at h; simp at h
    | true =>
      rw [hx] at h
      simp at h
      exact ⟨agree_true_all _ hx l, h.symm⟩

theorem control_bar (k : Nat) (w : WarpState) : (bar_sync k).control w = some Control.sync := by
  simp only [Instr.control, Instr.core, Instr.lanes]
  have : agree (fun _ : Fin 32 => true) = some true := by decide
  rw [this]; rfl

theorem LSim.rfl' (D : Reg32 → Bool) (r : LaneState) : LSim D r r := ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

def isDiv (i : Instr) : Bool :=
  match i with
  | div_s32 _ _ _ | rem_s32 _ _ _ => true
  | _ => false

/-- `defined` is true for the instructions without accesses and without division -/
theorem noAcc_defined (i : Instr) (h : noAcc i = true) (hd : isDiv i = false) (s : State)
    (lane : Fin 32) : dynamicDefined i s lane := by
  cases i <;> first | trivial | simp [noAcc] at h | simp [isDiv] at hd

theorem ldm_mem (addr : Addr 32) (W : WarpState) (a : Access) (h : a ∈ ldRows addr W) :
    ∃ l : Fin 32, a = ⟨.load, Range.shared (addr.read (W l).r32) 16, 16, []⟩ := by
  unfold ldRows at h
  rw [List.mem_flatMap] at h
  obtain ⟨k, _, h⟩ := h
  rw [List.mem_map] at h
  obtain ⟨i, _, rfl⟩ := h
  exact ⟨Fin.ofNat 32 (8 * k + i), rfl⟩

theorem overlap_shared {d d' : BitVec 32} {n n' : Nat}
    (h : (Range.shared d n).overlap (Range.shared d' n')) (hd : d.toNat + n ≤ 2 ^ 32)
    (hd' : d'.toNat + n' ≤ 2 ^ 32) : d.toNat < d'.toNat + n' ∧ d'.toNat < d.toNat + n := by
  rcases h with ⟨a, ⟨i, hi, h1⟩, ⟨i', hi', h2⟩⟩ | ⟨a, h1, _⟩
  · have h3 := congrArg BitVec.toNat (h1.trans h2.symm)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h3
    omega
  · exact absurd h1 id

theorem overlap_global {d d' : BitVec 64} {n n' : Nat}
    (h : (Range.global d n).overlap (Range.global d' n')) (hd : d.toNat + n ≤ 2 ^ 64)
    (hd' : d'.toNat + n' ≤ 2 ^ 64) : d.toNat < d'.toNat + n' ∧ d'.toNat < d.toNat + n := by
  rcases h with ⟨a, h1, _⟩ | ⟨a, ⟨i, hi, h1⟩, ⟨i', hi', h2⟩⟩
  · exact absurd h1 id
  · have h3 := congrArg BitVec.toNat (h1.trans h2.symm)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h3
    omega

/-- two buffers that do not overlap as ranges are apart as intervals of numbers -/
theorem apart_of_not_overlap {d d' : BitVec 64} {n n' : Nat}
    (h : ¬ (Range.global d n).overlap (Range.global d' n')) (hd : d.toNat + n ≤ 2 ^ 64)
    (hd' : d'.toNat + n' ≤ 2 ^ 64) (hn : 0 < n) (hn' : 0 < n') :
    d.toNat + n ≤ d'.toNat ∨ d'.toNat + n' ≤ d.toNat := by
  refine Classical.byContradiction fun hc => h (Or.inr ?_)
  have h1 : d'.toNat < d.toNat + n := by omega
  have h2 : d.toNat < d'.toNat + n' := by omega
  by_cases hle : d.toNat ≤ d'.toNat
  · refine ⟨d', ⟨d'.toNat - d.toNat, by omega, ?_⟩, ⟨0, by omega, ?_⟩⟩
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  · refine ⟨d, ⟨0, by omega, ?_⟩, ⟨d.toNat - d'.toNat, by omega, ?_⟩⟩
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega

theorem lstep_cp (P : Inputs) (d : Addr 32) (s : Addr 64) (z : Src32) (Y : ALane) :
    (lstep P (cp_async_cg_shared_global d s z) Y).pend = Y.pend ++ [d.read Y.regs.r32] ∧
    (lstep P (cp_async_cg_shared_global d s z) Y).grps = Y.grps := ⟨rfl, rfl⟩

theorem lstep_commit (P : Inputs) (Y : ALane) :
    (lstep P cp_async_commit_group Y).pend = [] ∧
    (lstep P cp_async_commit_group Y).grps = Y.grps ++ [Y.pend] := ⟨rfl, rfl⟩

theorem lstep_wait (P : Inputs) (n : Nat) (Y : ALane) :
    (lstep P (cp_async_wait_group n) Y).pend = Y.pend ∧
    (lstep P (cp_async_wait_group n) Y).grps = Y.grps.drop (Y.grps.length - n) := ⟨rfl, rfl⟩

theorem runSeg_pend (P : Inputs) (K : List Instr) (lo m e : Nat) (x : ALane)
    (hq : quiet isAsync K (lo + m) (lo + e) = true) (n : Nat) (h1 : m ≤ n) (h2 : n ≤ e) :
    (runSeg P K lo n x).pend = (runSeg P K lo m x).pend :=
  congrArg Prod.fst (runSeg_async P K lo m e x hq n h1 h2)

theorem runSeg_grps (P : Inputs) (K : List Instr) (lo m e : Nat) (x : ALane)
    (hq : quiet isAsync K (lo + m) (lo + e) = true) (n : Nat) (h1 : m ≤ n) (h2 : n ≤ e) :
    (runSeg P K lo n x).grps = (runSeg P K lo m x).grps :=
  congrArg Prod.snd (runSeg_async P K lo m e x hq n h1 h2)

theorem dsts_cp (P : Inputs) (d : Addr 32) (s : Addr 64) (z : Src32) (Y : ALane) :
    (lstep P (cp_async_cg_shared_global d s z) Y).dsts = Y.dsts ++ [d.read Y.regs.r32] := by
  simp [ALane.dsts, lstep]

/-- a completed copy is not open after the `wait_group` (if no destination is there two times) -/
theorem wait_done_ne (P : Inputs) (n : Nat) (Y : ALane) (hn : Y.dsts.Nodup) (c d : BitVec 32)
    (hc : c ∈ (Y.grps.take (Y.grps.length - n)).flatten)
    (hd : d ∈ (lstep P (cp_async_wait_group n) Y).dsts) : c ≠ d := by
  intro hcd
  subst hcd
  have hsplit : Y.dsts = (Y.grps.take (Y.grps.length - n)).flatten ++
      ((Y.grps.drop (Y.grps.length - n)).flatten ++ Y.pend) := by
    simp only [ALane.dsts]
    rw [← List.append_assoc, ← List.flatten_append, List.take_append_drop]
  rw [hsplit] at hn
  have hdis := (List.nodup_append.1 hn).2.2
  have hd' : c ∈ (Y.grps.drop (Y.grps.length - n)).flatten ++ Y.pend := by
    simpa [ALane.dsts, lstep] using hd
  exact hdis c hc c hd' rfl

end RaceLib
--- AGENT
