--- AGENT
import Agent.Plain.Helper.Epoch
import Agent.Plain.Helper.Stages
set_option autoImplicit false
set_option maxRecDepth 100000
open Instr
/-! # Part 4: two states that agree on all registers but some ignored ones -/

structure LaneEq (e16 : Reg16 → Bool) (e32 : Reg32 → Bool) (a b : LaneState) : Prop where
  r16 : ∀ r, e16 r = false → a.r16 r = b.r16 r
  r32 : ∀ r, e32 r = false → a.r32 r = b.r32 r
  r64 : a.r64 = b.r64
  special : a.special = b.special
  pred : a.pred = b.pred

structure StEq (e16 : Reg16 → Bool) (e32 : Reg32 → Bool) (s t : State) : Prop where
  lane : ∀ l, LaneEq e16 e32 (s.warp l) (t.warp l)
  shared : s.shared = t.shared
  global : s.global = t.global
  async : s.async = t.async
  params : s.params = t.params

section Congr
variable {e16 : Reg16 → Bool} {e32 : Reg32 → Bool}

theorem LaneEq.set32 {a b : LaneState} (h : LaneEq e16 e32 a b) {d : Reg32} {va vb : BitVec 32}
    (hv : va = vb) : LaneEq e16 e32 (a.set32 d va) (b.set32 d vb) := by
  subst hv
  refine ⟨h.r16, fun r hr => ?_, h.r64, h.special, h.pred⟩
  simp only [set32_r32]; split
  · rfl
  · exact h.r32 r hr

theorem LaneEq.set16 {a b : LaneState} (h : LaneEq e16 e32 a b) {d : Reg16} {va vb : BitVec 16}
    (hv : va = vb) : LaneEq e16 e32 (a.set16 d va) (b.set16 d vb) := by
  subst hv
  refine ⟨fun r hr => ?_, h.r32, h.r64, h.special, h.pred⟩
  simp only [set16_r16]; split
  · rfl
  · exact h.r16 r hr

theorem LaneEq.set64 {a b : LaneState} (h : LaneEq e16 e32 a b) {d : Reg64} {va vb : BitVec 64}
    (hv : va = vb) : LaneEq e16 e32 (a.set64 d va) (b.set64 d vb) := by
  subst hv
  refine ⟨h.r16, h.r32, ?_, h.special, h.pred⟩
  funext r; simp only [set64_r64, h.r64]

theorem LaneEq.setPred {a b : LaneState} (h : LaneEq e16 e32 a b) {d : PredReg} {va vb : Bool}
    (hv : va = vb) : LaneEq e16 e32 (a.setPred d va) (b.setPred d vb) := by
  subst hv
  refine ⟨h.r16, h.r32, h.r64, h.special, ?_⟩
  funext r; simp only [setPred_pred, h.pred]

/-- a write to an ignored register on one side only -/
theorem LaneEq.set32_left {a b : LaneState} (h : LaneEq e16 e32 a b) {d : Reg32} (v : BitVec 32)
    (hd : e32 d = true) : LaneEq e16 e32 (a.set32 d v) b := by
  refine ⟨h.r16, fun r hr => ?_, h.r64, h.special, h.pred⟩
  simp only [set32_r32]; split
  · next e => rw [e, hd] at hr; cases hr
  · exact h.r32 r hr

theorem LaneEq.set32_right {a b : LaneState} (h : LaneEq e16 e32 a b) {d : Reg32} (v : BitVec 32)
    (hd : e32 d = true) : LaneEq e16 e32 a (b.set32 d v) := by
  refine ⟨h.r16, fun r hr => ?_, h.r64, h.special, h.pred⟩
  simp only [set32_r32]; split
  · next e => rw [e, hd] at hr; cases hr
  · exact h.r32 r hr

theorem LaneEq.set16_left {a b : LaneState} (h : LaneEq e16 e32 a b) {d : Reg16} (v : BitVec 16)
    (hd : e16 d = true) : LaneEq e16 e32 (a.set16 d v) b := by
  refine ⟨fun r hr => ?_, h.r32, h.r64, h.special, h.pred⟩
  simp only [set16_r16]; split
  · next e => rw [e, hd] at hr; cases hr
  · exact h.r16 r hr

theorem StEq.onAct {s t : State} (h : StEq e16 e32 s t) {act : Fin 32 → Bool}
    {fa fb : Fin 32 → LaneState} (hf : ∀ l, LaneEq e16 e32 (fa l) (fb l)) :
    StEq e16 e32 { s with warp := onActive act s.warp fa } { t with warp := onActive act t.warp fb } := by
  refine ⟨fun l => ?_, h.shared, h.global, h.async, h.params⟩
  simp only [onActive]; split
  · exact hf l
  · exact h.lane l

def Src.ok {w : Nat} (d : Reg w → Bool) : Src w → Bool
  | .reg r => !d r
  | .imm _ => true

def MovSrc32.ok (d : Reg32 → Bool) : MovSrc32 → Bool
  | .src s => s.ok d
  | .special _ => true

def vok {n : Nat} (d : Reg32 → Bool) (v : Vector Reg32 n) : Bool :=
  (List.finRange n).all fun i => !d v[i]

theorem Src.rc32 {a b : LaneState} (h : LaneEq e16 e32 a b) (src : Src32)
    (hs : src.ok e32 = true) : src.read a.r32 = src.read b.r32 := by
  cases src with
  | reg r => simp only [Src.ok, Bool.not_eq_true'] at hs; exact h.r32 r hs
  | imm v => rfl

theorem Src.rc16 {a b : LaneState} (h : LaneEq e16 e32 a b) (src : Src16)
    (hs : src.ok e16 = true) : src.read a.r16 = src.read b.r16 := by
  cases src with
  | reg r => simp only [Src.ok, Bool.not_eq_true'] at hs; exact h.r16 r hs
  | imm v => rfl

theorem MovSrc32.rc {a b : LaneState} (h : LaneEq e16 e32 a b) (src : MovSrc32)
    (hs : src.ok e32 = true) : src.read a = src.read b := by
  cases src with
  | src x => exact Src.rc32 h x hs
  | special x => simp only [MovSrc32.read, h.special]

theorem readRegs_congr {n : Nat} (v : Vector Reg32 n) (w1 w2 : WarpState) (l : Fin 32)
    (h : ∀ r, e32 r = false → (w1 l).r32 r = (w2 l).r32 r) (hv : vok e32 v = true) :
    readRegs w1 l v = readRegs w2 l v := by
  unfold readRegs
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_map]
  apply h
  simp only [vok, List.all_eq_true, Bool.not_eq_true'] at hv
  exact hv ⟨i, hi⟩ (List.mem_finRange _)

theorem StEq.applyAcc {s t : State} (h : StEq e16 e32 s t) (a : Access) :
    StEq e16 e32 (s.apply a) (t.apply a) := by
  unfold State.apply
  split <;> exact ⟨h.lane, by simp only [h.shared], by simp only [h.global], h.async, h.params⟩

theorem StEq.foldAcc {s t : State} (h : StEq e16 e32 s t) (xs : List Access) :
    StEq e16 e32 (xs.foldl State.apply s) (xs.foldl State.apply t) := by
  induction xs generalizing s t with
  | nil => exact h
  | cons a xs ih => exact ih (h.applyAcc a)

theorem StEq.stores {s t : State} (h : StEq e16 e32 s t) (ar : Arith) (act : Fin 32 → Bool)
    (i : Instr) (ha : ∀ l, i.accesses ar s l = i.accesses ar t l) :
    StEq e16 e32 (stepStores ar act i s) (stepStores ar act i t) := by
  let f := fun (r : State) (l : Fin 32) =>
    if act l then (i.accesses ar t l).foldl State.apply r else r
  have hf : ∀ (xs : List (Fin 32)) (a b : State), StEq e16 e32 a b →
      StEq e16 e32 (xs.foldl f a) (xs.foldl f b) := by
    intro xs
    induction xs with
    | nil => exact fun _ _ he => he
    | cons l xs ih =>
      intro a b he
      simp only [List.foldl_cons]
      apply ih
      unfold f
      split
      · exact he.foldAcc _
      · exact he
  simp only [stepStores, ha]
  exact hf _ _ _ h

theorem bytes_congr {s t : State} (h : StEq e16 e32 s t) (src : Vector Reg32 4) (l : Fin 32)
    (hv : vok e32 src = true) :
    (src.toList.flatMap fun r => bytes32 ((s.warp l).r32 r)) =
    (src.toList.flatMap fun r => bytes32 ((t.warp l).r32 r)) := by
  have he := congrArg (fun v : Vector (BitVec 32) 4 => v.toList.flatMap bytes32)
    (readRegs_congr src _ _ l (h.lane l).r32 hv)
  simpa [Vector.toList, Vector.map, readRegs, List.flatMap_map, Function.comp_def] using he

def matrixBytes (a : Addr 32) (s : State) (_ : Fin 32) : List (BitVec 8) :=
  ((ldmatrixAccesses a s).filter fun x => !x.write).flatMap Access.data

theorem matrixBytes_eq {s t : State} (h : StEq e16 e32 s t) (addr : Addr 32) (hs : e32 addr.base = false) :
    matrixBytes addr s = matrixBytes addr t := by
  funext l
  simp only [matrixBytes, ldmatrixAccesses, ldmatrixRowAddr, Addr.read, (h.lane _).r32 _ hs,
    State.load, State.read, h.shared]

/-- registers that an instruction reads are not ignored -/
def Instr.safe (e16 : Reg16 → Bool) (e32 : Reg32 → Bool) : Instr → Bool
  | mov_u16 _ src | mov_b16 _ src => src.ok e16
  | mov_b32 _ src => src.ok e32
  | mov_u32 _ src => src.ok e32
  | mov_b32_pack _ src => !e16 src[0] && !e16 src[1]
  | mov_b32_unpack _ src => src.ok e32
  | add_s32 _ a b | sub_s32 _ a b | mul_lo_s32 _ a b | div_s32 _ a b | rem_s32 _ a b
  | min_s32 _ a b | and_b32 _ a b | or_b32 _ a b | xor_b32 _ a b | shl_b32 _ a b
  | shr_s32 _ a b | shr_u32 _ a b | add_f32 _ a b | mul_wide_u32 _ a b | mul_wide_s32 _ a b
  | setp_lt_s32 _ a b | setp_gt_s32 _ a b | setp_ne_b32 _ a b => a.ok e32 && b.ok e32
  | mad_wide_u32 _ a b _ | mad_wide_s32 _ a b _ => a.ok e32 && b.ok e32
  | mad_lo_s32 _ a b c | bfe_u32 _ a b c | bfe_s32 _ a b c => a.ok e32 && b.ok e32 && c.ok e32
  | cvt_s64_s32 _ a | cvt_rn_f16_f32 _ a => a.ok e32
  | shl_b64 _ _ b => b.ok e32
  | selp_b32 _ a b _ => a.ok e32 && b.ok e32
  | mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops =>
      vok e32 ops.a && vok e32 ops.b && vok e32 ops.c
  | ld_shared_v4_b32 _ addr | ldmatrix_sync_aligned_m8n8_x4_shared_b16 _ addr
  | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 _ addr => !e32 addr.base
  | st_shared_v4_b32 addr src => !e32 addr.base && vok e32 src
  | st_global_v4_b32 _ src => vok e32 src
  | cp_async_cg_shared_global dst _ sz => !e32 dst.base && sz.ok e32
  | atom_global_gpu_acq_rel_add_noftz_f16x2 _ _ _ | cvt_u64_u32 _ _ | mul_hi_s32 _ _ _
  | sub_f32 _ _ _ | mul_f32 _ _ _ | max_f32 _ _ _ | div_full_f32 _ _ _ | fma_rn_f32 _ _ _ _
  | ex2_approx_ftz_f32 _ _ | cvt_f32_f16 _ _ | cvt_rn_f16x2_f32 _ _ _ | ld_global_b16 _ _
  | ld_global_b32 _ _ | ld_global_v4_b32 _ _ | ld_shared_v2_b32 _ _ | st_shared_b32 _ _
  | st_shared_v2_b32 _ _ | st_shared_v4_b16 _ _ | shfl_sync_bfly_b32 _ _ _ _ _ | setp_eq_b32 _ _ _
  | bra_uni _ => false
  | guard _ i | guard_not _ i => i.safe e16 e32
  | _ => true

local macro "pl_tac" h:ident hs:ident : tactic => `(tactic| (
  try simp only [Instr.safe, Bool.and_eq_true] at $hs:ident
  simp only [stepActive]
  refine StEq.onAct $h (fun l => ?_)
  have hl := ($h).lane l
  first
    | exact LaneEq.set32 hl (by simp [Src.rc32 hl, Src.rc16 hl, MovSrc32.rc hl, hl.r64, hl.special, hl.pred, ($h).params, *])
    | exact LaneEq.set64 hl (by simp [Src.rc32 hl, Src.rc16 hl, MovSrc32.rc hl, hl.r64, hl.special, hl.pred, ($h).params, *])
    | exact LaneEq.set16 hl (by simp [Src.rc32 hl, Src.rc16 hl, MovSrc32.rc hl, hl.r64, hl.special, hl.pred, ($h).params, *])
    | exact LaneEq.setPred hl (by simp [Src.rc32 hl, Src.rc16 hl, MovSrc32.rc hl, hl.r64, hl.special, hl.pred, ($h).params, *])))

theorem stepActive_congr (ar : Arith) (i : Instr) : ∀ (act : Fin 32 → Bool) (s t : State),
    i.safe e16 e32 = true → StEq e16 e32 s t →
    StEq e16 e32 (stepActive ar act i s) (stepActive ar act i t) := by
  induction i with
  | guard p i ih =>
    intro act s t hs h
    have e : (fun lane => act lane && (s.warp lane).pred p) =
        (fun lane => act lane && (t.warp lane).pred p) := funext fun l => by rw [(h.lane l).pred]
    simp only [stepActive, e]
    exact ih _ _ _ hs h
  | guard_not p i ih =>
    intro act s t hs h
    have e : (fun lane => act lane && !(s.warp lane).pred p) =
        (fun lane => act lane && !(t.warp lane).pred p) := funext fun l => by rw [(h.lane l).pred]
    simp only [stepActive, e]
    exact ih _ _ _ hs h
  | label _ => intro act s t _ h; exact h
  | bra _ => intro act s t _ h; exact h
  | ret => intro act s t _ h; exact h
  | bar_sync _ => intro act s t _ h; exact h
  | mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops =>
    intro act s t hs h
    simp only [Instr.safe, Bool.and_eq_true] at hs
    simp only [stepActive]
    refine StEq.onAct h (fun l => ?_)
    have hin : ops.readInputs s.warp = ops.readInputs t.warp := by
      funext l'
      simp only [MmaOperands.readInputs]
      rw [readRegs_congr ops.a _ _ l' (h.lane l').r32 hs.1.1,
        readRegs_congr ops.b _ _ l' (h.lane l').r32 hs.1.2,
        readRegs_congr ops.c _ _ l' (h.lane l').r32 hs.2]
    simp only [stepMma, hin]
    refine ⟨(h.lane l).r16, fun r hr => ?_, (h.lane l).r64, (h.lane l).special, (h.lane l).pred⟩
    simp only
    split
    · rfl
    · exact (h.lane l).r32 r hr
  | ld_shared_v4_b32 dst addr =>
    intro act s t hs h
    simp only [Instr.safe, Bool.not_eq_true'] at hs
    simp only [stepActive]
    refine StEq.onAct h (fun l => ?_)
    have hl := h.lane l
    have ea : addr.read (s.warp l).r32 = addr.read (t.warp l).r32 := by
      simp only [Addr.read, hl.r32 _ hs]
    simp only [Instr.loaded, Instr.accesses, State.load, State.read, ea, h.shared]
    exact LaneEq.set32 (LaneEq.set32 (LaneEq.set32 (LaneEq.set32 hl rfl) rfl) rfl) rfl
  | st_shared_v4_b32 addr src =>
    intro act s t hs h
    simp only [Instr.safe, Bool.and_eq_true, Bool.not_eq_true'] at hs
    simp only [stepActive]
    apply h.stores
    intro l
    simp only [Instr.accesses, Addr.read, (h.lane l).r32 _ hs.1, bytes_congr h src l hs.2]
  | st_global_v4_b32 addr src =>
    intro act s t hs h
    simp only [Instr.safe] at hs
    simp only [stepActive]
    apply h.stores
    intro l
    simp only [Instr.accesses, Addr.read, (h.lane l).r64, bytes_congr h src l hs]
  | ldmatrix_sync_aligned_m8n8_x4_shared_b16 dst addr =>
    intro act s t hs h
    simp only [Instr.safe, Bool.not_eq_true'] at hs
    simp only [stepActive]
    refine StEq.onAct h (fun l => ?_)
    change LaneEq e16 e32 (stepLdmatrix false dst (matrixBytes addr s) s.warp l)
      (stepLdmatrix false dst (matrixBytes addr t) t.warp l)
    rw [matrixBytes_eq h addr hs]
    simp only [stepLdmatrix]
    exact LaneEq.set32 (LaneEq.set32 (LaneEq.set32 (LaneEq.set32 (h.lane l) rfl) rfl) rfl) rfl
  | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 dst addr =>
    intro act s t hs h
    simp only [Instr.safe, Bool.not_eq_true'] at hs
    simp only [stepActive]
    refine StEq.onAct h (fun l => ?_)
    change LaneEq e16 e32 (stepLdmatrix true dst (matrixBytes addr s) s.warp l)
      (stepLdmatrix true dst (matrixBytes addr t) t.warp l)
    rw [matrixBytes_eq h addr hs]
    simp only [stepLdmatrix]
    exact LaneEq.set32 (LaneEq.set32 (LaneEq.set32 (LaneEq.set32 (h.lane l) rfl) rfl) rfl) rfl
  | cp_async_cg_shared_global dst src sz =>
    intro act s t hs h
    simp only [Instr.safe, Bool.and_eq_true, Bool.not_eq_true'] at hs
    simp only [stepActive]
    refine ⟨h.lane, h.shared, h.global, ?_, h.params⟩
    funext l
    simp only [onActive, h.async, h.global, startCopy, copySource, State.read, Addr.read, (h.lane l).r32 _ hs.1,
      (h.lane l).r64, Src.rc32 (h.lane l) sz hs.2]
  | cp_async_commit_group =>
    intro act s t _ h
    simp only [stepActive]
    exact ⟨h.lane, h.shared, h.global, by simp only [h.async], h.params⟩
  | cp_async_wait_group n =>
    intro act s t _ h
    simp only [stepActive]
    have hh := h.stores ar act (cp_async_wait_group n) (by intro l; simp [Instr.accesses, h.async])
    exact ⟨hh.lane, hh.shared, hh.global, by simp only [h.async], hh.params⟩
  | mov_b32_unpack dst src =>
    intro act s t hs h
    simp only [Instr.safe] at hs
    simp only [stepActive]
    refine StEq.onAct h (fun l => ?_)
    have hl := h.lane l
    rw [Src.rc32 hl src hs]
    exact LaneEq.set16 (LaneEq.set16 hl rfl) rfl
  | mov_b32_pack dst src =>
    intro act s t hs h
    simp only [Instr.safe, Bool.and_eq_true, Bool.not_eq_true'] at hs
    simp only [stepActive]
    refine StEq.onAct h (fun l => ?_)
    have hl := h.lane l
    exact LaneEq.set32 hl (by rw [hl.r16 _ hs.1, hl.r16 _ hs.2])
  | atom_global_gpu_acq_rel_add_noftz_f16x2 _ _ _ | cvt_u64_u32 _ _ | mul_hi_s32 _ _ _
  | sub_f32 _ _ _ | mul_f32 _ _ _ | max_f32 _ _ _ | div_full_f32 _ _ _ | fma_rn_f32 _ _ _ _
  | ex2_approx_ftz_f32 _ _ | cvt_f32_f16 _ _ | cvt_rn_f16x2_f32 _ _ _ | ld_global_b16 _ _
  | ld_global_b32 _ _ | ld_global_v4_b32 _ _ | ld_shared_v2_b32 _ _ | st_shared_b32 _ _
  | st_shared_v2_b32 _ _ | st_shared_v4_b16 _ _ | shfl_sync_bfly_b32 _ _ _ _ _ | setp_eq_b32 _ _ _
  | bra_uni _ =>
    intro act s t hs h; simp [Instr.safe] at hs
  | _ => intro act s t hs h; pl_tac h hs

end Congr

theorem safe_core_ne_bra_uni (e16 : Reg16 → Bool) (e32 : Reg32 → Bool) (i : Instr) (t : Label)
    (h : i.safe e16 e32 = true) : i.core ≠ bra_uni t := by
  induction i with
  | guard p i ih => simp only [Instr.safe] at h; simp only [Instr.core]; exact ih h
  | guard_not p i ih => simp only [Instr.safe] at h; simp only [Instr.core]; exact ih h
  | bra_uni _ => simp [Instr.safe] at h
  | _ => simp [Instr.core]

/-! # Part 5: kernel B is kernel A with some instructions removed and some changed -/

namespace OPT

/-- one fragment register of mma: kernel A splits it into two 16 bit registers `lo`, `hi`,
packs it again into `p`; `x0` and `x1` are the registers that ldmatrix writes in kernel A -/
structure Chan where
  lo : Nat
  hi : Nat
  p : Nat
  x0 : Nat
  x1 : Nat
  a0 : Nat
  u : Nat
  q : Nat
  a1 : Nat
  v : Nat
  deriving DecidableEq

def chans : List Chan := [
  ⟨32, 31, 157, 16, 215, 202, 276, 344, 414, 415⟩,
  ⟨30, 29, 158, 17, 216, 202, 275, 345, 414, 416⟩,
  ⟨28, 27, 159, 18, 217, 202, 274, 346, 414, 417⟩,
  ⟨26, 25, 160, 19, 218, 202, 273, 347, 414, 418⟩,
  ⟨24, 23, 163, 20, 219, 203, 272, 348, 419, 420⟩,
  ⟨22, 21, 164, 21, 220, 203, 271, 349, 419, 421⟩,
  ⟨20, 19, 165, 22, 221, 203, 270, 350, 419, 422⟩,
  ⟨18, 17, 166, 23, 222, 203, 269, 351, 419, 423⟩,
  ⟨16, 15, 161, 28, 224, 213, 268, 352, 425, 426⟩,
  ⟨14, 13, 162, 29, 225, 213, 267, 353, 425, 427⟩,
  ⟨12, 11, 167, 30, 226, 213, 266, 354, 425, 428⟩,
  ⟨10, 9, 168, 31, 227, 213, 265, 355, 425, 429⟩,
  ⟨8, 7, 169, 34, 229, 216, 264, 356, 431, 432⟩,
  ⟨6, 5, 170, 35, 230, 216, 263, 357, 431, 433⟩,
  ⟨4, 3, 171, 36, 231, 216, 262, 358, 431, 434⟩,
  ⟨2, 1, 172, 37, 232, 216, 261, 359, 431, 435⟩]

/-- what kernel A holds for one fragment register at a program point -/
inductive CS where
  | none    -- no relation
  | f0      -- register x0 of A holds the value of register p of B
  | f1      -- register x1 of A holds the value of register p of B
  | halves  -- registers hi, lo of A hold the two halves of register p of B
  | agree   -- register p of A is equal to register p of B
  deriving DecidableEq

def Chan.st (c : Chan) (a : Nat) : CS :=
  if a ≤ c.a0 then CS.none
  else if a ≤ c.u then CS.f0
  else if a ≤ c.q then CS.halves
  else if a ≤ c.a1 then CS.agree
  else if a ≤ c.v then CS.f1
  else if a ≤ 450 then CS.halves
  else CS.none

def Chan.xof (c : Chan) (st : CS) : Nat :=
  match st with
  | CS.f1 => c.x1
  | _ => c.x0

inductive Kind where
  | gen
  | wait
  | unpack (c : Chan) (st : CS)
  | pack (c : Chan)
  | ldm (dB : Vector Reg32 4)

def ldms : List (Nat × Vector Reg32 4) := [
  (202, #v[⟨157⟩, ⟨158⟩, ⟨159⟩, ⟨160⟩]), (203, #v[⟨163⟩, ⟨164⟩, ⟨165⟩, ⟨166⟩]),
  (213, #v[⟨161⟩, ⟨162⟩, ⟨167⟩, ⟨168⟩]), (216, #v[⟨169⟩, ⟨170⟩, ⟨171⟩, ⟨172⟩]),
  (414, #v[⟨157⟩, ⟨158⟩, ⟨159⟩, ⟨160⟩]), (419, #v[⟨163⟩, ⟨164⟩, ⟨165⟩, ⟨166⟩]),
  (425, #v[⟨161⟩, ⟨162⟩, ⟨167⟩, ⟨168⟩]), (431, #v[⟨169⟩, ⟨170⟩, ⟨171⟩, ⟨172⟩])]

def kind (a : Nat) : Kind :=
  if a == 335 || a == 336 || a == 411 then Kind.wait else
  match chans.find? (fun c => c.u == a) with
  | some c => Kind.unpack c CS.f0
  | none =>
  match chans.find? (fun c => c.v == a) with
  | some c => Kind.unpack c CS.f1
  | none =>
  match chans.find? (fun c => c.q == a) with
  | some c => Kind.pack c
  | none =>
  match ldms.find? (fun g => g.1 == a) with
  | some g => Kind.ldm g.2
  | none => Kind.gen

def rem (a : Nat) : Bool :=
  match kind a with
  | Kind.wait | Kind.unpack _ _ | Kind.pack _ => true
  | _ => false

def rep (a : Nat) (i : Instr) : Instr :=
  match kind a with
  | Kind.ldm dB =>
    (match i with
     | ldmatrix_sync_aligned_m8n8_x4_shared_b16 _ addr =>
        ldmatrix_sync_aligned_m8n8_x4_shared_b16 dB addr
     | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 _ addr =>
        ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 dB addr
     | _ => i)
  | _ => i

def optFrom : Nat → List Instr → List Instr
  | _, [] => []
  | a, i :: is => if rem a then optFrom (a + 1) is else rep a i :: optFrom (a + 1) is

def fFrom (a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (if rem a then 0 else 1) + fFrom (a + 1) k

def f (a : Nat) : Nat := fFrom 0 a

theorem B_eq : Ring.packed = optFrom 0 merged := by rfl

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

theorem B_get {a : Nat} {i : Instr} (h : merged[a]? = some i) (hr : rem a = false) :
    Ring.packed[f a]? = some (rep a i) := by
  have := optFrom_get merged 0 a i h (by simpa using hr)
  rw [B_eq]
  simpa [f] using this

/-! ## the relation between a warp of A and a warp of B -/

def link (c : Chan) (st : CS) (sA sB : State) : Prop :=
  match st with
  | CS.none => True
  | CS.f0 => ∀ l, (sA.warp l).r32 ⟨c.x0⟩ = (sB.warp l).r32 ⟨c.p⟩
  | CS.f1 => ∀ l, (sA.warp l).r32 ⟨c.x1⟩ = (sB.warp l).r32 ⟨c.p⟩
  | CS.halves => ∀ l, (sA.warp l).r16 ⟨c.hi⟩ ++ (sA.warp l).r16 ⟨c.lo⟩ = (sB.warp l).r32 ⟨c.p⟩
  | CS.agree => ∀ l, (sA.warp l).r32 ⟨c.p⟩ = (sB.warp l).r32 ⟨c.p⟩

def d16 (r : Reg16) : Bool := decide (1 ≤ r.id) && decide (r.id ≤ 32)

def d32 (r : Reg32) : Bool := chans.any fun c => r.id == c.p || r.id == c.x0 || r.id == c.x1

def dyn (a : Nat) (r : Reg32) : Bool :=
  chans.any fun c => (r.id == c.p && c.st a != CS.agree) || r.id == c.x0 || r.id == c.x1

def asyncRange (a : Nat) : Bool :=
  (decide (193 ≤ a) && decide (a ≤ 336)) || (decide (411 ≤ a) && decide (a ≤ 450))

/-- relation between the state of a warp of A at instruction `a` and of the same warp of B -/
structure Rs (a : Nat) (sA sB : State) : Prop where
  eq : StEq d16 d32 sA sB
  links : ∀ c ∈ chans, link c (c.st a) sA sB
  asy : asyncRange a = true → ∀ l, (sA.async l).groups.length ≤ 6

theorem StEq.mono {e16 : Reg16 → Bool} {e32 e32' : Reg32 → Bool} {s t : State}
    (hm : ∀ r, e32 r = false → e32' r = false) (h : StEq e16 e32' s t) : StEq e16 e32 s t :=
  ⟨fun l => ⟨(h.lane l).r16, fun r hr => (h.lane l).r32 r (hm r hr), (h.lane l).r64,
    (h.lane l).special, (h.lane l).pred⟩, h.shared, h.global, h.async, h.params⟩

theorem dyn_le (a : Nat) (r : Reg32) (h : d32 r = false) : dyn a r = false := by
  simp only [d32, dyn, List.any_eq_false] at h ⊢
  intro c hc
  have := h c hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, not_or] at this ⊢
  exact ⟨⟨fun h1 => this.1.1 h1.1, this.1.2⟩, this.2⟩

theorem dyn_of {a : Nat} {sA sB : State} (h : StEq d16 d32 sA sB)
    (hl : ∀ c ∈ chans, link c (c.st a) sA sB) : StEq d16 (dyn a) sA sB := by
  refine ⟨fun l => ⟨(h.lane l).r16, fun r hr => ?_, (h.lane l).r64, (h.lane l).special,
    (h.lane l).pred⟩, h.shared, h.global, h.async, h.params⟩
  cases hd : d32 r with
  | false => exact (h.lane l).r32 r hd
  | true =>
    simp only [d32, List.any_eq_true] at hd
    obtain ⟨c, hc, hcr⟩ := hd
    simp only [dyn, List.any_eq_false] at hr
    have hx := hr c hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_and,
      Decidable.not_not] at hx hcr
    have hp : r.id = c.p := by
      rcases hcr with (h1 | h1) | h1
      · exact h1
      · exact absurd h1 hx.1.2
      · exact absurd h1 hx.2
    have hlk := hl c hc
    rw [hx.1.1 hp] at hlk
    have er : r = ⟨c.p⟩ := by cases r; simp only at hp; rw [hp]
    rw [er]; exact hlk l

def fAok (c : Chan) (i : Instr) : Bool :=
  !i.wr16 ⟨c.lo⟩ && !i.wr16 ⟨c.hi⟩ && !i.wr32 ⟨c.p⟩ && !i.wr32 ⟨c.x0⟩ && !i.wr32 ⟨c.x1⟩

theorem link_frame (c : Chan) (st : CS) {sA sB sA' sB' : State} (h : link c st sA sB)
    (hA16 : ∀ l, (sA'.warp l).r16 ⟨c.hi⟩ = (sA.warp l).r16 ⟨c.hi⟩ ∧
      (sA'.warp l).r16 ⟨c.lo⟩ = (sA.warp l).r16 ⟨c.lo⟩)
    (hA32 : ∀ l, (sA'.warp l).r32 ⟨c.p⟩ = (sA.warp l).r32 ⟨c.p⟩ ∧
      (sA'.warp l).r32 ⟨c.x0⟩ = (sA.warp l).r32 ⟨c.x0⟩ ∧
      (sA'.warp l).r32 ⟨c.x1⟩ = (sA.warp l).r32 ⟨c.x1⟩)
    (hB : ∀ l, (sB'.warp l).r32 ⟨c.p⟩ = (sB.warp l).r32 ⟨c.p⟩) : link c st sA' sB' := by
  cases st with
  | none => trivial
  | f0 => simp only [link] at h ⊢; intro l; rw [(hA32 l).2.1, hB l]; exact h l
  | f1 => simp only [link] at h ⊢; intro l; rw [(hA32 l).2.2, hB l]; exact h l
  | halves => simp only [link] at h ⊢; intro l; rw [(hA16 l).1, (hA16 l).2, hB l]; exact h l
  | agree => simp only [link] at h ⊢; intro l; rw [(hA32 l).1, hB l]; exact h l

theorem link_stepA (ar : Arith) (c : Chan) (st : CS) {sA sB : State} (iA : Instr)
    (h : link c st sA sB) (hf : fAok c iA = true) : link c st (step ar iA sA) sB := by
  simp only [fAok, Bool.and_eq_true, Bool.not_eq_true'] at hf
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hf
  exact link_frame c st h
    (fun l => ⟨(frame ar iA _ sA l).2.1 _ h2, (frame ar iA _ sA l).2.1 _ h1⟩)
    (fun l => ⟨(frame ar iA _ sA l).1 _ h3, (frame ar iA _ sA l).1 _ h4, (frame ar iA _ sA l).1 _ h5⟩)
    (fun _ => rfl)

theorem link_stepB (ar : Arith) (c : Chan) (st : CS) {sA sB : State} (iB : Instr)
    (h : link c st sA sB) (hf : iB.wr32 ⟨c.p⟩ = false) : link c st sA (step ar iB sB) :=
  link_frame c st h (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun l => (frame ar iB _ sB l).1 _ hf)

def keepOK (a a' : Nat) (c : Chan) : Bool := c.st a' == c.st a || c.st a' == CS.none

theorem keep_link {a a' : Nat} {c : Chan} (hk : keepOK a a' c = true) {sA sB : State}
    (h : link c (c.st a) sA sB) : link c (c.st a') sA sB := by
  simp only [keepOK, Bool.or_eq_true, beq_iff_eq] at hk
  rcases hk with e | e
  · rw [e]; exact h
  · rw [e]; trivial

def compat (a a' : Nat) : Bool := chans.all fun c => keepOK a a' c

theorem Rs.weaken {a a' : Nat} {sA sB : State} (h : Rs a sA sB) (hc : compat a a' = true)
    (ha : asyncRange a' = true → asyncRange a = true) : Rs a' sA sB :=
  ⟨h.eq, fun c hm => keep_link (List.all_eq_true.1 hc c hm) (h.links c hm), fun h' => h.asy (ha h')⟩

def frameOK (i : Instr) : Bool := chans.all fun c => fAok c i

def isWait6 (i : Instr) : Bool :=
  match i with
  | cp_async_wait_group n => n == 6
  | _ => false

theorem isWait6_eq {i : Instr} (h : isWait6 i = true) : i = cp_async_wait_group 6 := by
  unfold isWait6 at h
  split at h
  · simp only [beq_iff_eq] at h; rw [h]
  · cases h

def asyncOK (a a' : Nat) (i : Instr) : Bool :=
  !asyncRange a' || (asyncRange a && i.noCommit) || isWait6 i

/-- step of an instruction that is the same in A and in B -/
theorem gen_step (ar : Arith) {a : Nat} {i : Instr} {sA sB : State} (hR : Rs a sA sB)
    (hsafe : i.safe d16 (dyn a) = true) (hfr : frameOK i = true)
    (hcompat : compat a (a + 1) = true) (hasy : asyncOK a (a + 1) i = true) :
    Rs (a + 1) (step ar i sA) (step ar i sB) := by
  refine ⟨?_, ?_, ?_⟩
  · exact StEq.mono (dyn_le a) (stepActive_congr ar i _ _ _ hsafe (dyn_of hR.eq hR.links))
  · intro c hm
    have hf := List.all_eq_true.1 hfr c hm
    have hk := List.all_eq_true.1 hcompat c hm
    have hf' := hf
    simp only [fAok, Bool.and_eq_true, Bool.not_eq_true'] at hf'
    exact keep_link hk (link_stepB ar c _ i (link_stepA ar c _ i (hR.links c hm) hf) hf'.1.1.2)
  · intro h' l
    simp only [asyncOK, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hasy
    rcases hasy with (h1 | h1) | h1
    · rw [h1] at h'; cases h'
    · exact Nat.le_trans (groups_le ar i _ sA l h1.2) (hR.asy h1.1 l)
    · rw [isWait6_eq h1]; exact wait_le ar 6 sA l

def jumpOK (a : Nat) (i : Instr) : Bool :=
  match i.core with
  | bra t =>
    (match findLabel merged t with
     | some a' => (findLabel Ring.packed t == some (f a')) && compat a a' &&
        (!asyncRange a' || asyncRange a)
     | none => true)
  | _ => true

theorem jumpOK_use {a a' : Nat} {i : Instr} {t : Label} (h : jumpOK a i = true)
    (hc : i.core = bra t) (hf : findLabel merged t = some a') :
    findLabel Ring.packed t = some (f a') ∧ compat a a' = true ∧
      (asyncRange a' = true → asyncRange a = true) := by
  unfold jumpOK at h
  rw [hc] at h
  simp only [hf, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1.1, h.1.2, fun h' => ?_⟩
  rcases h.2 with h2 | h2
  · rw [h2] at h'; cases h'
  · exact h2

end OPT

namespace OPT

/-! ## steps of A that are not in B, and steps that are different in B -/

theorem onActive_true {α : Type} (a b : Fin 32 → α) : onActive (fun _ => true) a b = b := by
  funext l; simp [onActive]

theorem imp_of_or {x y : Bool} (h : (!x || y) = true) : x = true → y = true := by
  cases x <;> simp_all

theorem pack_unpack (v : BitVec 32) : v.extractLsb' 16 16 ++ v.extractLsb' 0 16 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 16
  · simp [h]
  · have e : 16 + (i - 16) = i := by omega
    simp [h, e]; omega

theorem d32_p {c : Chan} (hm : c ∈ chans) : d32 ⟨c.p⟩ = true := by
  simp only [d32, List.any_eq_true]
  exact ⟨c, hm, by simp⟩

def isUnpack (i : Instr) (lo hi x : Nat) : Bool :=
  match i with
  | mov_b32_unpack dst (Src.reg r) =>
      dst[0] == (⟨lo⟩ : Reg16) && dst[1] == (⟨hi⟩ : Reg16) && r == (⟨x⟩ : Reg32)
  | _ => false

theorem isUnpack_eff (ar : Arith) {i : Instr} {lo hi x : Nat} (h : isUnpack i lo hi x = true)
    (s : State) : i.plain = true ∧ i.noCommit = true ∧
    step ar i s = { s with warp := fun l =>
      (LaneState.set16 (LaneState.set16 (s.warp l) ⟨lo⟩ (((s.warp l).r32 ⟨x⟩).extractLsb' 0 16))
        ⟨hi⟩ (((s.warp l).r32 ⟨x⟩).extractLsb' 16 16)) } := by
  unfold isUnpack at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    refine ⟨rfl, rfl, ?_⟩
    simp only [step, stepActive, Src.read, h0, h1, h2, onActive_true]
  · cases h

def isPack (i : Instr) (p lo hi : Nat) : Bool :=
  match i with
  | mov_b32_pack dst src =>
      dst == (⟨p⟩ : Reg32) && src[0] == (⟨lo⟩ : Reg16) && src[1] == (⟨hi⟩ : Reg16)
  | _ => false

theorem isPack_eff (ar : Arith) {i : Instr} {p lo hi : Nat} (h : isPack i p lo hi = true)
    (s : State) : i.plain = true ∧ i.noCommit = true ∧
    step ar i s = { s with warp := fun l =>
      (LaneState.set32 (s.warp l) ⟨p⟩ ((s.warp l).r16 ⟨hi⟩ ++ (s.warp l).r16 ⟨lo⟩)) } := by
  unfold isPack at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    refine ⟨rfl, rfl, ?_⟩
    simp only [step, stepActive, h0, h1, h2, onActive_true]
  · cases h

def ldmParts : Instr → Option (Bool × Vector Reg32 4 × Addr 32)
  | ldmatrix_sync_aligned_m8n8_x4_shared_b16 dst addr => some (false, dst, addr)
  | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 dst addr => some (true, dst, addr)
  | _ => none

theorem ldm_eff (ar : Arith) {i : Instr} {tr : Bool} {dst : Vector Reg32 4} {addr : Addr 32}
    (h : ldmParts i = some (tr, dst, addr)) (s : State) : i.plain = true ∧ i.noCommit = true ∧
    step ar i s = { s with warp := stepLdmatrix tr dst (matrixBytes addr s) s.warp } := by
  unfold ldmParts at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    subst h0; subst h1; subst h2
    exact ⟨rfl, rfl, by simp only [step, stepActive, onActive_true]; rfl⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    subst h0; subst h1; subst h2
    exact ⟨rfl, rfl, by simp only [step, stepActive, onActive_true]; rfl⟩
  · cases h

theorem rep_ldm {a : Nat} {i : Instr} {dB : Vector Reg32 4} {tr : Bool} {dA : Vector Reg32 4}
    {addr : Addr 32} (hk : kind a = Kind.ldm dB) (h : ldmParts i = some (tr, dA, addr)) :
    ldmParts (rep a i) = some (tr, dB, addr) := by
  unfold rep
  rw [hk]
  unfold ldmParts at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    subst h0; subst h2
    rfl
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    subst h0; subst h2
    rfl
  · cases h

def distinct4 (d : Vector Reg32 4) : Bool :=
  d[0] != d[1] && d[0] != d[2] && d[0] != d[3] && d[1] != d[2] && d[1] != d[3] && d[2] != d[3]

theorem ldm_val (tr : Bool) (dst : Vector Reg32 4) (loaded : Fin 32 → List (BitVec 8))
    (w : WarpState) (l : Fin 32) (hd : distinct4 dst = true) :
    ((stepLdmatrix tr dst loaded w) l).r32 dst[0] = ldmatrixValue tr (loaded l) l 0 ∧
    ((stepLdmatrix tr dst loaded w) l).r32 dst[1] = ldmatrixValue tr (loaded l) l 1 ∧
    ((stepLdmatrix tr dst loaded w) l).r32 dst[2] = ldmatrixValue tr (loaded l) l 2 ∧
    ((stepLdmatrix tr dst loaded w) l).r32 dst[3] = ldmatrixValue tr (loaded l) l 3 := by
  simp only [distinct4, Bool.and_eq_true, bne_iff_ne, ne_eq] at hd
  obtain ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩ := hd
  simp only [stepLdmatrix, set32_r32]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h01, h02, h03, h12, h13, h23]

/-- A splits a register into two 16 bit registers: B does no step -/
theorem unpack_step (ar : Arith) {a : Nat} {i : Instr} {c : Chan} {st0 : CS} {sA sB : State}
    (hR : Rs a sA sB) (hi : isUnpack i c.lo c.hi (c.xof st0) = true) (hm : c ∈ chans)
    (hst : c.st a = st0) (hst0 : st0 = CS.f0 ∨ st0 = CS.f1) (hst' : c.st (a + 1) = CS.halves)
    (hne : c.lo ≠ c.hi) (hdlo : d16 ⟨c.lo⟩ = true) (hdhi : d16 ⟨c.hi⟩ = true)
    (hoth : (chans.all fun c' => c' == c || (keepOK a (a + 1) c' && fAok c' i)) = true)
    (hasy : asyncRange (a + 1) = true → asyncRange a = true) : Rs (a + 1) (step ar i sA) sB := by
  obtain ⟨_, hnc, heff⟩ := isUnpack_eff ar hi sA
  refine ⟨?_, ?_, ?_⟩
  · rw [heff]
    exact ⟨fun l => LaneEq.set16_left (LaneEq.set16_left (hR.eq.lane l) _ hdlo) _ hdhi,
      hR.eq.shared, hR.eq.global, hR.eq.async, hR.eq.params⟩
  · intro c' hm'
    have ho := List.all_eq_true.1 hoth c' hm'
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ho
    rcases ho with rfl | ⟨hk, hf⟩
    · rw [hst']
      have hl := hR.links c' hm
      rw [hst] at hl
      have hx : ∀ l, (sA.warp l).r32 ⟨c'.xof st0⟩ = (sB.warp l).r32 ⟨c'.p⟩ := by
        rcases hst0 with rfl | rfl <;> exact hl
      simp only [link]
      intro l
      rw [heff]
      simp only [set16_r16, Reg.mk.injEq, hne, ite_true, ite_false, pack_unpack]
      exact hx l
    · exact keep_link hk (link_stepA ar c' _ i (hR.links c' hm') hf)
  · intro h' l
    exact Nat.le_trans (groups_le ar i _ sA l hnc) (hR.asy (hasy h') l)

theorem pack_step (ar : Arith) {a : Nat} {i : Instr} {c : Chan} {sA sB : State}
    (hR : Rs a sA sB) (hi : isPack i c.p c.lo c.hi = true) (hm : c ∈ chans)
    (hst : c.st a = CS.halves) (hst' : c.st (a + 1) = CS.agree)
    (hoth : (chans.all fun c' => c' == c || (keepOK a (a + 1) c' && fAok c' i)) = true)
    (hasy : asyncRange (a + 1) = true → asyncRange a = true) : Rs (a + 1) (step ar i sA) sB := by
  obtain ⟨_, hnc, heff⟩ := isPack_eff ar hi sA
  refine ⟨?_, ?_, ?_⟩
  · rw [heff]
    exact ⟨fun l => LaneEq.set32_left (hR.eq.lane l) _ (d32_p hm),
      hR.eq.shared, hR.eq.global, hR.eq.async, hR.eq.params⟩
  · intro c' hm'
    have ho := List.all_eq_true.1 hoth c' hm'
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ho
    rcases ho with rfl | ⟨hk, hf⟩
    · rw [hst']
      have hl := hR.links c' hm
      rw [hst] at hl
      simp only [link] at hl ⊢
      intro l
      rw [heff]
      simp only [set32_r32, ite_true]
      exact hl l
    · exact keep_link hk (link_stepA ar c' _ i (hR.links c' hm') hf)
  · intro h' l
    exact Nat.le_trans (groups_le ar i _ sA l hnc) (hR.asy (hasy h') l)

def inG (a : Nat) (dA dB : Vector Reg32 4) (c : Chan) : Bool :=
  (c.st (a + 1) == CS.f0 || c.st (a + 1) == CS.f1) &&
  ((dA[0] == (⟨c.xof (c.st (a + 1))⟩ : Reg32) && dB[0] == (⟨c.p⟩ : Reg32)) ||
   (dA[1] == (⟨c.xof (c.st (a + 1))⟩ : Reg32) && dB[1] == (⟨c.p⟩ : Reg32)) ||
   (dA[2] == (⟨c.xof (c.st (a + 1))⟩ : Reg32) && dB[2] == (⟨c.p⟩ : Reg32)) ||
   (dA[3] == (⟨c.xof (c.st (a + 1))⟩ : Reg32) && dB[3] == (⟨c.p⟩ : Reg32)))

theorem ldm_step (ar : Arith) {a : Nat} {iA iB : Instr} {tr : Bool} {dA dB : Vector Reg32 4}
    {addr : Addr 32} {sA sB : State} (hR : Rs a sA sB)
    (hA : ldmParts iA = some (tr, dA, addr)) (hB : ldmParts iB = some (tr, dB, addr))
    (hbase : dyn a addr.base = false) (hdA : distinct4 dA = true) (hdB : distinct4 dB = true)
    (hD : (d32 dA[0] && d32 dA[1] && d32 dA[2] && d32 dA[3] &&
      d32 dB[0] && d32 dB[1] && d32 dB[2] && d32 dB[3]) = true)
    (hch : (chans.all fun c => inG a dA dB c ||
      (keepOK a (a + 1) c && fAok c iA && !iB.wr32 ⟨c.p⟩)) = true)
    (hasy : asyncRange (a + 1) = true → asyncRange a = true) :
    Rs (a + 1) (step ar iA sA) (step ar iB sB) := by
  obtain ⟨_, hncA, heA⟩ := ldm_eff ar hA sA
  obtain ⟨_, _, heB⟩ := ldm_eff ar hB sB
  have hdyn := dyn_of hR.eq hR.links
  have hval : ∀ (l : Fin 32) (k : Nat), ldmatrixValue tr (matrixBytes addr sA l) l k =
      ldmatrixValue tr (matrixBytes addr sB l) l k := by
    intro l k
    rw [matrixBytes_eq hdyn addr hbase]
  simp only [Bool.and_eq_true] at hD
  obtain ⟨⟨⟨⟨⟨⟨⟨hA0, hA1⟩, hA2⟩, hA3⟩, hB0⟩, hB1⟩, hB2⟩, hB3⟩ := hD
  refine ⟨?_, ?_, ?_⟩
  · rw [heA, heB]
    refine ⟨fun l => ?_, hR.eq.shared, hR.eq.global, hR.eq.async, hR.eq.params⟩
    simp only [stepLdmatrix]
    exact LaneEq.set32_right (LaneEq.set32_right (LaneEq.set32_right (LaneEq.set32_right
      (LaneEq.set32_left (LaneEq.set32_left (LaneEq.set32_left (LaneEq.set32_left
        (hR.eq.lane l) _ hA0) _ hA1) _ hA2) _ hA3) _ hB0) _ hB1) _ hB2) _ hB3
  · intro c hm
    have ho := List.all_eq_true.1 hch c hm
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at ho
    rcases ho with hin | ⟨⟨hk, hf⟩, hfB⟩
    · simp only [inG, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hin
      obtain ⟨hst, hj⟩ := hin
      have key : ∀ l, ((step ar iA sA).warp l).r32 ⟨c.xof (c.st (a + 1))⟩ =
          ((step ar iB sB).warp l).r32 ⟨c.p⟩ := by
        intro l
        have vA := ldm_val tr dA (matrixBytes addr sA) sA.warp l hdA
        have vB := ldm_val tr dB (matrixBytes addr sB) sB.warp l hdB
        rw [heA, heB]
        rcases hj with ((⟨e1, e2⟩ | ⟨e1, e2⟩) | ⟨e1, e2⟩) | ⟨e1, e2⟩
        · rw [← e1, ← e2]; dsimp only; rw [vA.1, vB.1, hval]
        · rw [← e1, ← e2]; dsimp only; rw [vA.2.1, vB.2.1, hval]
        · rw [← e1, ← e2]; dsimp only; rw [vA.2.2.1, vB.2.2.1, hval]
        · rw [← e1, ← e2]; dsimp only; rw [vA.2.2.2, vB.2.2.2, hval]
      rcases hst with e | e
      · rw [e] at key ⊢; exact key
      · rw [e] at key ⊢; exact key
    · exact keep_link hk (link_stepB ar c _ iB (link_stepA ar c _ iA (hR.links c hm) hf) hfB)
  · intro h' l
    exact Nat.le_trans (groups_le ar iA _ sA l hncA) (hR.asy (hasy h') l)

/-! ## the check of all instructions of kernel A -/

def chk (a : Nat) (i : Instr) : Bool :=
  match kind a with
  | Kind.gen =>
      i.safe d16 (dyn a) && frameOK i && compat a (a + 1) && asyncOK a (a + 1) i && jumpOK a i
  | Kind.wait =>
      isWait6 i && asyncRange a && compat a (a + 1) && (!asyncRange (a + 1) || asyncRange a)
  | Kind.unpack c st0 =>
      isUnpack i c.lo c.hi (c.xof st0) && chans.contains c && c.st a == st0 &&
      (st0 == CS.f0 || st0 == CS.f1) && c.st (a + 1) == CS.halves && c.lo != c.hi &&
      d16 ⟨c.lo⟩ && d16 ⟨c.hi⟩ &&
      (chans.all fun c' => c' == c || (keepOK a (a + 1) c' && fAok c' i)) &&
      (!asyncRange (a + 1) || asyncRange a)
  | Kind.pack c =>
      isPack i c.p c.lo c.hi && chans.contains c && c.st a == CS.halves &&
      c.st (a + 1) == CS.agree &&
      (chans.all fun c' => c' == c || (keepOK a (a + 1) c' && fAok c' i)) &&
      (!asyncRange (a + 1) || asyncRange a)
  | Kind.ldm dB =>
      match ldmParts i with
      | some (_, dA, addr) =>
          !dyn a addr.base && distinct4 dA && distinct4 dB &&
          (d32 dA[0] && d32 dA[1] && d32 dA[2] && d32 dA[3] &&
            d32 dB[0] && d32 dB[1] && d32 dB[2] && d32 dB[3]) &&
          (chans.all fun c => inG a dA dB c ||
            (keepOK a (a + 1) c && fAok c i && !(rep a i).wr32 ⟨c.p⟩)) &&
          (!asyncRange (a + 1) || asyncRange a)
      | none => false

theorem chk_all : allIdx chk 0 merged = true := by decide +kernel

theorem noShfl_all : allIdx (fun _ i => i.noShfl) 0 merged = true := by decide +kernel

theorem noShfl_get {a : Nat} {i : Instr} (h : merged[a]? = some i) : i.noShfl = true := by
  have := allIdx_get merged 0 noShfl_all a i h
  simpa using this

theorem chk_get {a : Nat} {i : Instr} (h : merged[a]? = some i) : chk a i = true := by
  have := allIdx_get merged 0 chk_all a i h
  simpa using this

end OPT

namespace OPT

/-! ## the simulation of kernel A by kernel B -/

theorem f_keep {a : Nat} (h : rem a = false) : f (a + 1) = f a + 1 := by
  rw [f_succ, h]; rfl

theorem f_drop {a : Nat} (h : rem a = true) : f (a + 1) = f a := by
  rw [f_succ, h]; rfl

theorem wait6_not_bar {i : Instr} (h : isWait6 i = true) : i.isBar = false := by
  rw [isWait6_eq h]; rfl

theorem init_none : (chans.all fun c => c.st 0 == CS.none) = true := by decide

theorem Rs.init (s : State) : Rs 0 s s := by
  refine ⟨⟨fun l => ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro c hm
    have := List.all_eq_true.1 init_none c hm
    simp only [beq_iff_eq] at this
    rw [this]; trivial
  · intro h; cases h

theorem Rs.stable {a : Nat} {sA sB : State} (sh : SharedMem) (gl : GlobalMem) (h : Rs a sA sB) :
    Rs a { sA with shared := sh, global := gl } { sB with shared := sh, global := gl } := by
  refine ⟨⟨h.eq.lane, rfl, rfl, h.eq.async, h.eq.params⟩, fun c hm => ?_, h.asy⟩
  have := h.links c hm
  cases hs : c.st a <;> rw [hs] at this <;> exact this

/-- one step of a warp of A: B does the same step or no step -/
theorem sim_step (ar : Arith) (a : Nat) (sA sB : State) (pA : Pos) (sA' : State)
    (hR : Rs a sA sB) (hw : warpStep ar merged a sA = some (pA, sA')) :
    (pA = ⟨a + 1, Status.running⟩ ∧ f (a + 1) = f a ∧ Rs (a + 1) sA' sB) ∨
    (∃ sB', warpStep ar Ring.packed (f a) sB = some (⟨f pA.pc, pA.status⟩, sB') ∧
       sA'.shared = sB'.shared ∧ sA'.global = sB'.global ∧
       match pA.status with
       | Status.running => Rs pA.pc sA' sB'
       | Status.waiting => f (a + 1) = f a + 1 ∧ Rs (a + 1) sA' sB'
       | Status.done => True) := by
  obtain ⟨i, hk, hcase⟩ := warpStep_cases hw
  have hc := chk_get hk
  have hpred : ∀ l, (sA.warp l).pred = (sB.warp l).pred := fun l => (hR.eq.lane l).pred
  have hctl : i.control sA.warp = i.control sB.warp := control_congr i _ _ hpred (noShfl_get hk)
  unfold chk at hc
  cases hkind : kind a with
  | gen =>
    rw [hkind] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨hsafe, hfr⟩, hcompat⟩, hasy⟩, hjump⟩ := hc
    have hrem : rem a = false := by simp only [rem, hkind]
    have hrep : rep a i = i := by simp only [rep, hkind]
    have hB := B_get hk hrem
    rw [hrep] at hB
    right
    rcases hcase with ⟨hctlA, rfl, rfl⟩ | ⟨hctlA, rfl, rfl⟩ | ⟨t, a', hctlA, hf, rfl, rfl⟩ |
      ⟨hctlA, rfl, rfl⟩
    · exact ⟨sB, warpStep_stop hB (hctl ▸ hctlA), hR.eq.shared, hR.eq.global, trivial⟩
    · refine ⟨sB, warpStep_sync hB (hctl ▸ hctlA), hR.eq.shared, hR.eq.global, f_keep hrem, ?_⟩
      refine hR.weaken hcompat fun h' => ?_
      have hbar := control_sync_isBar i _ hctlA
      simp only [asyncOK, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hasy
      rcases hasy with (h1 | h1) | h1
      · rw [h1] at h'; cases h'
      · exact h1.1
      · rw [wait6_not_bar h1] at hbar; cases hbar
    · obtain ⟨hfB, hcp, hasy'⟩ := jumpOK_use hjump
        ((control_jump_core i _ t hctlA).resolve_right (safe_core_ne_bra_uni _ _ i t hsafe)) hf
      exact ⟨sB, warpStep_jump hB (hctl ▸ hctlA) hfB, hR.eq.shared, hR.eq.global,
        hR.weaken hcp hasy'⟩
    · have hR' := gen_step ar hR hsafe hfr hcompat hasy
      refine ⟨step ar i sB, ?_, hR'.eq.shared, hR'.eq.global, hR'⟩
      rw [warpStep_next hB (hctl ▸ hctlA)]
      simp only [f_keep hrem]
  | wait =>
    rw [hkind] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hw6, har⟩, hcompat⟩, hasy⟩ := hc
    have hrem : rem a = true := by simp only [rem, hkind]
    have hi := isWait6_eq hw6
    subst hi
    have hpl : (cp_async_wait_group 6).control sA.warp = some Control.next :=
      control_plain _ _ rfl
    left
    rcases hcase with ⟨hctlA, _⟩ | ⟨hctlA, _⟩ | ⟨t, a', hctlA, _⟩ | ⟨_, rfl, rfl⟩
    · rw [hpl] at hctlA; cases hctlA
    · rw [hpl] at hctlA; cases hctlA
    · rw [hpl] at hctlA; cases hctlA
    · refine ⟨rfl, f_drop hrem, ?_⟩
      rw [wait_noop ar 6 sA (hR.asy har)]
      exact hR.weaken hcompat (imp_of_or hasy)
  | unpack c st0 =>
    rw [hkind] at hc
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.contains_iff_mem,
      Bool.or_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hiu, hm⟩, hst⟩, hst0⟩, hst'⟩, hne⟩, hdlo⟩, hdhi⟩, hoth⟩, hasy⟩ := hc
    have hrem : rem a = true := by simp only [rem, hkind]
    have hpl : i.control sA.warp = some Control.next :=
      control_plain _ _ (isUnpack_eff ar hiu sA).1
    left
    rcases hcase with ⟨hctlA, _⟩ | ⟨hctlA, _⟩ | ⟨t, a', hctlA, _⟩ | ⟨_, rfl, rfl⟩
    · rw [hpl] at hctlA; cases hctlA
    · rw [hpl] at hctlA; cases hctlA
    · rw [hpl] at hctlA; cases hctlA
    · exact ⟨rfl, f_drop hrem, unpack_step ar hR hiu hm hst hst0 hst' hne hdlo hdhi hoth
        (imp_of_or (by simpa using hasy))⟩
  | pack c =>
    rw [hkind] at hc
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
    obtain ⟨⟨⟨⟨⟨hip, hm⟩, hst⟩, hst'⟩, hoth⟩, hasy⟩ := hc
    have hrem : rem a = true := by simp only [rem, hkind]
    have hpl : i.control sA.warp = some Control.next :=
      control_plain _ _ (isPack_eff ar hip sA).1
    left
    rcases hcase with ⟨hctlA, _⟩ | ⟨hctlA, _⟩ | ⟨t, a', hctlA, _⟩ | ⟨_, rfl, rfl⟩
    · rw [hpl] at hctlA; cases hctlA
    · rw [hpl] at hctlA; cases hctlA
    · rw [hpl] at hctlA; cases hctlA
    · exact ⟨rfl, f_drop hrem, pack_step ar hR hip hm hst hst' hoth (imp_of_or hasy)⟩
  | ldm dB =>
    rw [hkind] at hc
    have hrem : rem a = false := by simp only [rem, hkind]
    have hB := B_get hk hrem
    cases hparts : ldmParts i with
    | none => rw [hparts] at hc; cases hc
    | some q =>
      obtain ⟨tr, dA, addr⟩ := q
      rw [hparts] at hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨⟨⟨⟨⟨hbase, hdA⟩, hdB⟩, hD⟩, hch⟩, hasy⟩ := hc
      have hpB := rep_ldm hkind hparts
      have hplA : i.control sA.warp = some Control.next :=
        control_plain _ _ (ldm_eff ar hparts sA).1
      have hplB : (rep a i).control sB.warp = some Control.next :=
        control_plain _ _ (ldm_eff ar hpB sB).1
      right
      rcases hcase with ⟨hctlA, _⟩ | ⟨hctlA, _⟩ | ⟨t, a', hctlA, _⟩ | ⟨_, rfl, rfl⟩
      · rw [hplA] at hctlA; cases hctlA
      · rw [hplA] at hctlA; cases hctlA
      · rw [hplA] at hctlA; cases hctlA
      · have hR' := ldm_step ar hR hparts hpB hbase hdA hdB
          (by simpa only [Bool.and_eq_true] using hD) hch (imp_of_or (by simpa using hasy))
        refine ⟨step ar (rep a i) sB, ?_, hR'.eq.shared, hR'.eq.global, hR'⟩
        rw [warpStep_next hB hplB]
        simp only [f_keep hrem]

/-- kernel B simulates kernel A -/
def simB (ar : Arith) : FSim ar merged Ring.packed where
  f := f
  R := Rs
  f_mono := f_mono
  f_zero := rfl
  R_mem := fun _ _ _ h => ⟨h.eq.shared, h.eq.global⟩
  R_stable := fun _ _ _ sh gl h => h.stable sh gl
  init := Rs.init
  step := sim_step ar

end OPT

--- AGENT
