import Agent.FlashAttention.Helper.Termination

--- AGENT
set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Instr

/-! # Part 4: two states that agree on all registers but some ignored ones -/

def liveP (p : PredReg) := p.id != 8 && p.id != 9

structure LaneEq (e16 : Reg16 → Bool) (e32 : Reg32 → Bool) (a b : LaneState) : Prop where
  r16 : ∀ r, e16 r = false → a.r16 r = b.r16 r
  r32 : ∀ r, e32 r = false → a.r32 r = b.r32 r
  r64 : a.r64 = b.r64
  special : a.special = b.special
  pred : ∀ p, liveP p = true → a.pred p = b.pred p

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
  intro r hr; simp only [setPred_pred, h.pred _ hr]

theorem atomFold_congr (ar : Arith) (act : Fin 32 → Bool) (dst : Reg32) (addr : Addr 64) (src : Src32)
    (b1 b2 : WarpState) (ha : ∀ l, addr.read (b1 l).r64 = addr.read (b2 l).r64)
    (hsrc : ∀ l, src.read (b1 l).r32 = src.read (b2 l).r32) :
    ∀ (L : List (Fin 32)) (acc1 acc2 : WarpState × GlobalMem), acc1.2 = acc2.2 →
      (∀ l, LaneEq e16 e32 (acc1.1 l) (acc2.1 l)) →
      (L.foldl (atomF ar act dst addr src b1) acc1).2 = (L.foldl (atomF ar act dst addr src b2) acc2).2 ∧
      ∀ l, LaneEq e16 e32 ((L.foldl (atomF ar act dst addr src b1) acc1).1 l)
        ((L.foldl (atomF ar act dst addr src b2) acc2).1 l) := by
  intro L
  induction L with
  | nil => intro acc1 acc2 h1 h2; exact ⟨h1, h2⟩
  | cons x xs ih =>
    intro acc1 acc2 h1 h2
    simp only [List.foldl_cons]
    apply ih
    · unfold atomF; split
      · simp only [ha, hsrc, h1]
      · exact h1
    · intro l; unfold atomF; split
      · simp only; split
        · rw [ha, h1]; exact LaneEq.set32 (h2 l) rfl
        · exact h2 l
      · exact h2 l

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

theorem stores_congr (ar : Arith) (act : Fin 32 → Bool) (i : Instr) {s t : State} (h : StEq e16 e32 s t)
    (he : ∀ l, i.accesses ar s l = i.accesses ar t l) :
    StEq e16 e32 (stepStores ar act i s) (stepStores ar act i t) := by
  have hm := Model.applyStores_mem ar act i s h.shared h.global
  have he' := Model.applyStores_congr (L := act) (fun l _ => he l)
  have hstep : stepStores ar act i t = Model.applyStores ar act i s t := congrFun he'.symm t
  have rs := Model.stepStores_rest ar act i s
  have rt := Model.stepStores_rest ar act i t
  exact ⟨by rw [rs.1, rt.1]; exact h.lane, by rw [hstep]; exact hm.1, by rw [hstep]; exact hm.2,
    by rw [rs.2.1, rt.2.1, h.async], by rw [rs.2.2, rt.2.2, h.params]⟩

theorem flat_regs (s t : State) (h : StEq e16 e32 s t) (v : Vector Reg32 4)
    (hv : vok e32 v = true) (l : Fin 32) :
    (v.toList.flatMap fun r => bytes32 ((s.warp l).r32 r)) =
    (v.toList.flatMap fun r => bytes32 ((t.warp l).r32 r)) := by
  have hh := readRegs_congr v _ _ l (h.lane l).r32 hv
  have := congrArg (fun x => x.toList.flatMap bytes32) hh
  simpa [readRegs, Vector.toList, Vector.map, List.flatMap_map, Function.comp_def] using this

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
  | setp_lt_s32 _ a b | setp_gt_s32 _ a b | setp_ne_b32 _ a b | setp_eq_b32 _ a b
  | mul_hi_s32 _ a b | sub_f32 _ a b | mul_f32 _ a b | max_f32 _ a b | div_full_f32 _ a b
  | cvt_rn_f16x2_f32 _ a b => a.ok e32 && b.ok e32
  | mad_wide_u32 _ a b _ | mad_wide_s32 _ a b _ => a.ok e32 && b.ok e32
  | mad_lo_s32 _ a b c | bfe_u32 _ a b c | bfe_s32 _ a b c | fma_rn_f32 _ a b c =>
      a.ok e32 && b.ok e32 && c.ok e32
  | cvt_s64_s32 _ a | cvt_rn_f16_f32 _ a | cvt_u64_u32 _ a | ex2_approx_ftz_f32 _ a => a.ok e32
  | cvt_f32_f16 _ a => a.ok e16
  | shl_b64 _ _ b => b.ok e32
  | selp_b32 _ a b p => a.ok e32 && b.ok e32 && liveP p
  | and_pred _ a b => liveP a && liveP b
  | mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops =>
      vok e32 ops.a && vok e32 ops.b && vok e32 ops.c
  | ld_shared_v4_b32 _ addr | ldmatrix_sync_aligned_m8n8_x4_shared_b16 _ addr
  | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 _ addr | ld_shared_v2_b32 _ addr =>
      !e32 addr.base
  | st_shared_v4_b32 addr src => !e32 addr.base && vok e32 src
  | st_shared_b32 addr src => !e32 addr.base && src.ok e32
  | st_global_v4_b32 _ src => vok e32 src
  | cp_async_cg_shared_global dst _ sz => !e32 dst.base && sz.ok e32
  | atom_global_gpu_acq_rel_add_noftz_f16x2 _ _ src => src.ok e32
  | shfl_sync_bfly_b32 _ a b c m => a.ok e32 && b.ok e32 && c.ok e32 && m.ok e32
  | st_shared_v2_b32 _ _ | st_shared_v4_b16 _ _ => false
  | guard p i | guard_not p i => liveP p && i.safe e16 e32
  | _ => true

local macro "pl_tac" h:ident hs:ident : tactic => `(tactic| (
  try simp only [Instr.safe, Bool.and_eq_true] at $hs:ident
  simp only [stepActive]
  refine StEq.onAct $h (fun l => ?_)
  have hl := ($h).lane l
  first
    | exact LaneEq.set32 hl (by simp [Src.rc32 hl, Src.rc16 hl, MovSrc32.rc hl, hl.r64, Instr.loaded, Instr.accesses, State.load, State.read, hl.special, hl.pred, ($h).params, ($h).global, ($h).shared, *])
    | exact LaneEq.set64 hl (by simp [Src.rc32 hl, Src.rc16 hl, MovSrc32.rc hl, hl.r64, Instr.loaded, Instr.accesses, State.load, State.read, hl.special, hl.pred, ($h).params, ($h).global, ($h).shared, *])
    | exact LaneEq.set16 hl (by simp [Src.rc32 hl, Src.rc16 hl, MovSrc32.rc hl, hl.r64, Instr.loaded, Instr.accesses, State.load, State.read, hl.special, hl.pred, ($h).params, ($h).global, ($h).shared, *])
    | exact LaneEq.setPred hl (by simp [Src.rc32 hl, Src.rc16 hl, MovSrc32.rc hl, hl.r64, Instr.loaded, Instr.accesses, State.load, State.read, hl.special, hl.pred, ($h).params, ($h).global, ($h).shared, *])))

theorem stepActive_congr (ar : Arith) (i : Instr) : ∀ (act : Fin 32 → Bool) (s t : State),
    i.safe e16 e32 = true → StEq e16 e32 s t →
    StEq e16 e32 (stepActive ar act i s) (stepActive ar act i t) := by
  induction i with
  | guard p i ih =>
    intro act s t hs h
    simp only [Instr.safe,Bool.and_eq_true] at hs
    have e : (fun lane => act lane && (s.warp lane).pred p) =
        (fun lane => act lane && (t.warp lane).pred p) := funext fun l => by rw [(h.lane l).pred p hs.1]
    simp only [stepActive, e]
    exact ih _ _ _ hs.2 h
  | guard_not p i ih =>
    intro act s t hs h
    simp only [Instr.safe,Bool.and_eq_true] at hs
    have e : (fun lane => act lane && !(s.warp lane).pred p) =
        (fun lane => act lane && !(t.warp lane).pred p) := funext fun l => by rw [(h.lane l).pred p hs.1]
    simp only [stepActive, e]
    exact ih _ _ _ hs.2 h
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
    apply stores_congr _ _ _ h
    intro l
    simp only [Instr.accesses, Addr.read, (h.lane l).r32 _ hs.1, flat_regs _ _ h src hs.2]
  | st_global_v4_b32 addr src =>
    intro act s t hs h
    simp only [Instr.safe] at hs
    simp only [stepActive]
    apply stores_congr _ _ _ h
    intro l
    simp only [Instr.accesses, Addr.read, (h.lane l).r64, flat_regs _ _ h src hs]
  | ldmatrix_sync_aligned_m8n8_x4_shared_b16 dst addr =>
    intro act s t hs h
    simp only [Instr.safe, Bool.not_eq_true'] at hs
    simp only [stepActive]
    refine StEq.onAct h (fun l => ?_)
    have he : ∀ l, (s.warp l).r32 addr.base = (t.warp l).r32 addr.base :=
      fun l => (h.lane l).r32 _ hs
    simp only [stepLdmatrix, Instr.loaded, Instr.accesses, ldmatrixAccesses, State.load,
      State.read, ldmatrixRowAddr, Addr.read, he, h.shared]
    exact LaneEq.set32 (LaneEq.set32 (LaneEq.set32 (LaneEq.set32 (h.lane l) rfl) rfl) rfl) rfl
  | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 dst addr =>
    intro act s t hs h
    simp only [Instr.safe, Bool.not_eq_true'] at hs
    simp only [stepActive]
    refine StEq.onAct h (fun l => ?_)
    have he : ∀ l, (s.warp l).r32 addr.base = (t.warp l).r32 addr.base :=
      fun l => (h.lane l).r32 _ hs
    simp only [stepLdmatrix, Instr.loaded, Instr.accesses, ldmatrixAccesses, State.load,
      State.read, ldmatrixRowAddr, Addr.read, he, h.shared]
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
    have hh := stores_congr ar act (cp_async_wait_group n) h (fun l => by simp [Instr.accesses, h.async])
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
  | atom_global_gpu_acq_rel_add_noftz_f16x2 dst addr src =>
    intro act s t hs h
    simp only [Instr.safe] at hs
    simp only [stepActive, atomAddWarp_eq]
    obtain ⟨hg, hl⟩ := atomFold_congr ar act dst addr src s.warp t.warp
      (fun l => by simp only [Addr.read, (h.lane l).r64])
      (fun l => Src.rc32 (h.lane l) src hs)
      (List.finRange 32) (s.warp, s.global) (t.warp, t.global) h.global h.lane
    exact ⟨hl, h.shared, hg, h.async, h.params⟩
  | ld_shared_v2_b32 dst addr =>
    intro act s t hs h
    simp only [Instr.safe, Bool.not_eq_true'] at hs
    simp only [stepActive]
    refine StEq.onAct h (fun l => ?_)
    have hl := h.lane l
    have ea : addr.read (s.warp l).r32 = addr.read (t.warp l).r32 := by
      simp only [Addr.read, hl.r32 _ hs]
    simp only [Instr.loaded, Instr.accesses, State.load, State.read, ea, h.shared]
    exact LaneEq.set32 (LaneEq.set32 hl rfl) rfl
  | ld_global_v4_b32 dst addr =>
    intro act s t _ h
    simp only [stepActive]
    refine StEq.onAct h (fun l => ?_)
    have hl := h.lane l
    have ea : addr.read (s.warp l).r64 = addr.read (t.warp l).r64 := by
      simp only [Addr.read, hl.r64]
    simp only [Instr.loaded, Instr.accesses, State.load, State.read, ea, h.global]
    exact LaneEq.set32 (LaneEq.set32 (LaneEq.set32 (LaneEq.set32 hl rfl) rfl) rfl) rfl
  | st_shared_b32 addr src =>
    intro act s t hs h
    simp only [Instr.safe, Bool.and_eq_true, Bool.not_eq_true'] at hs
    simp only [stepActive]
    apply stores_congr _ _ _ h
    intro l
    simp only [Instr.accesses, Addr.read, (h.lane l).r32 _ hs.1, Src.rc32 (h.lane l) src hs.2]
  | shfl_sync_bfly_b32 dst a b c m =>
    intro act s t hs h
    simp only [Instr.safe, Bool.and_eq_true] at hs
    simp only [stepActive]
    refine StEq.onAct h (fun l => ?_)
    have hl := h.lane l
    simp only [stepShflBfly]
    rw [Src.rc32 hl b hs.1.1.2, Src.rc32 hl c hs.1.2]
    exact LaneEq.set32 hl (Src.rc32 (h.lane _) a hs.1.1.1)
  | bra_uni _ => intro act s t _ h; exact h
  | st_shared_v2_b32 _ _ | st_shared_v4_b16 _ _ =>
    intro act s t hs h; simp [Instr.safe] at hs
  | _ => intro act s t hs h; pl_tac h hs

/-- a load of 4 registers from global memory makes these 4 registers equal -/
theorem ldg_congr (ar : Arith) (dst : Vector Reg32 4) (addr : Addr 64) {s t : State}
    (h : StEq e16 e32 s t) :
    StEq e16 (fun r => e32 r && !(r == dst[0] || r == dst[1] || r == dst[2] || r == dst[3]))
      (step ar (ld_global_v4_b32 dst addr) s) (step ar (ld_global_v4_b32 dst addr) t) := by
  simp only [step, stepActive]
  refine ⟨fun l => ?_, h.shared, h.global, h.async, h.params⟩
  have hl := h.lane l
  have ea : addr.read (s.warp l).r64 = addr.read (t.warp l).r64 := by
    simp only [Addr.read, hl.r64]
  simp only [onActive, ite_true]
  refine ⟨hl.r16, fun r hr => ?_, hl.r64, hl.special, hl.pred⟩
  simp only [set32_r32, Instr.loaded, Instr.accesses, State.load, State.read, ea, h.global]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  apply hl.r32
  simp_all

end Congr

theorem StEq.mono {e16 : Reg16 → Bool} {e32 e32' : Reg32 → Bool} {s t : State}
    (hm : ∀ r, e32 r = false → e32' r = false) (h : StEq e16 e32' s t) : StEq e16 e32 s t :=
  ⟨fun l => ⟨(h.lane l).r16, fun r hr => (h.lane l).r32 r (hm r hr), (h.lane l).r64,
    (h.lane l).special, (h.lane l).pred⟩, h.shared, h.global, h.async, h.params⟩

section Congr2
variable {e16 : Reg16 → Bool} {e32 : Reg32 → Bool}

theorem finIdxOf_some (d : Vector Reg32 4) (r : Reg32)
    (h : (r == d[0] || r == d[1] || r == d[2] || r == d[3]) = true) : d.finIdxOf? r ≠ none := by
  intro hn
  unfold Vector.finIdxOf? at hn
  have hn' : d.toArray.finIdxOf? r = none := by
    cases hx : d.toArray.finIdxOf? r with
    | none => rfl
    | some v => rw [hx] at hn; cases hn
  rw [Array.finIdxOf?_eq_none_iff] at hn'
  apply hn'
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  have e : ∀ (k : Nat) (hk : k < 4), d[k] ∈ d.toArray := fun k hk =>
    Array.getElem_mem (xs := d.toArray) (i := k) (by simpa using hk)
  rcases h with ((h | h) | h) | h <;> rw [h] <;> exact e _ _

/-- `mma` with other `c` registers that hold the same values -/
theorem mma_congr (ar : Arith) (ops : MmaOperands) (c' : Vector Reg32 4) {e' : Reg32 → Bool}
    {s t : State} (h : StEq e16 e32 s t)
    (ha : vok e32 ops.a = true) (hb : vok e32 ops.b = true)
    (hc : ∀ (l : Fin 32) (i : Nat) (hi : i < 4), (s.warp l).r32 ops.c[i] = (t.warp l).r32 c'[i])
    (he : ∀ r, e' r = false → e32 r = false ∨
      (r == ops.d[0] || r == ops.d[1] || r == ops.d[2] || r == ops.d[3]) = true) :
    StEq e16 e' (step ar (mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops) s)
      (step ar (mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 { ops with c := c' }) t) := by
  have hin : ops.readInputs s.warp = ({ ops with c := c' } : MmaOperands).readInputs t.warp := by
    funext l'
    simp only [MmaOperands.readInputs]
    rw [readRegs_congr ops.a _ _ l' (h.lane l').r32 ha, readRegs_congr ops.b _ _ l' (h.lane l').r32 hb]
    have : readRegs s.warp l' ops.c = readRegs t.warp l' c' := by
      unfold readRegs
      apply Vector.ext
      intro i hi
      simp only [Vector.getElem_map]
      exact hc l' i hi
    rw [this]
  simp only [step, stepActive]
  refine ⟨fun l => ?_, h.shared, h.global, h.async, h.params⟩
  simp only [onActive, ite_true, stepMma, hin]
  refine ⟨(h.lane l).r16, fun r hr => ?_, (h.lane l).r64, (h.lane l).special, (h.lane l).pred⟩
  simp only
  split
  · rfl
  · next hnone =>
    rcases he r hr with h1 | h1
    · exact (h.lane l).r32 r h1
    · exact absurd hnone (finIdxOf_some ops.d r h1)

end Congr2
/-! # Part 5: kernel B is kernel A without some instructions -/

--- AGENT
