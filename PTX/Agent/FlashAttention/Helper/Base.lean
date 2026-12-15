import Agent.Model.Helper.Common.Stores
import Agent.FlashAttention.Spec

--- AGENT
set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Instr

/-! # Part 2: facts about one instruction -/

@[simp] theorem set32_r32 (s : LaneState) (d : Reg32) (v : BitVec 32) (r : Reg32) :
    (s.set32 d v).r32 r = if r = d then v else s.r32 r := rfl
@[simp] theorem set32_r16 (s : LaneState) (d : Reg32) (v : BitVec 32) : (s.set32 d v).r16 = s.r16 := rfl
@[simp] theorem set32_r64 (s : LaneState) (d : Reg32) (v : BitVec 32) : (s.set32 d v).r64 = s.r64 := rfl
@[simp] theorem set32_special (s : LaneState) (d : Reg32) (v : BitVec 32) : (s.set32 d v).special = s.special := rfl
@[simp] theorem set32_pred (s : LaneState) (d : Reg32) (v : BitVec 32) : (s.set32 d v).pred = s.pred := rfl
@[simp] theorem set16_r16 (s : LaneState) (d : Reg16) (v : BitVec 16) (r : Reg16) :
    (s.set16 d v).r16 r = if r = d then v else s.r16 r := rfl
@[simp] theorem set16_r32 (s : LaneState) (d : Reg16) (v : BitVec 16) : (s.set16 d v).r32 = s.r32 := rfl
@[simp] theorem set16_r64 (s : LaneState) (d : Reg16) (v : BitVec 16) : (s.set16 d v).r64 = s.r64 := rfl
@[simp] theorem set16_special (s : LaneState) (d : Reg16) (v : BitVec 16) : (s.set16 d v).special = s.special := rfl
@[simp] theorem set16_pred (s : LaneState) (d : Reg16) (v : BitVec 16) : (s.set16 d v).pred = s.pred := rfl
@[simp] theorem set64_r64 (s : LaneState) (d : Reg64) (v : BitVec 64) (r : Reg64) :
    (s.set64 d v).r64 r = if r = d then v else s.r64 r := rfl
@[simp] theorem set64_r32 (s : LaneState) (d : Reg64) (v : BitVec 64) : (s.set64 d v).r32 = s.r32 := rfl
@[simp] theorem set64_r16 (s : LaneState) (d : Reg64) (v : BitVec 64) : (s.set64 d v).r16 = s.r16 := rfl
@[simp] theorem set64_special (s : LaneState) (d : Reg64) (v : BitVec 64) : (s.set64 d v).special = s.special := rfl
@[simp] theorem set64_pred (s : LaneState) (d : Reg64) (v : BitVec 64) : (s.set64 d v).pred = s.pred := rfl
@[simp] theorem setPred_pred (s : LaneState) (d : PredReg) (v : Bool) (r : PredReg) :
    (s.setPred d v).pred r = if r = d then v else s.pred r := rfl
@[simp] theorem setPred_r32 (s : LaneState) (d : PredReg) (v : Bool) : (s.setPred d v).r32 = s.r32 := rfl
@[simp] theorem setPred_r16 (s : LaneState) (d : PredReg) (v : Bool) : (s.setPred d v).r16 = s.r16 := rfl
@[simp] theorem setPred_r64 (s : LaneState) (d : PredReg) (v : Bool) : (s.setPred d v).r64 = s.r64 := rfl
@[simp] theorem setPred_special (s : LaneState) (d : PredReg) (v : Bool) : (s.setPred d v).special = s.special := rfl

@[simp] theorem stores_warp (ar : Arith) (act : Fin 32 → Bool) (i : Instr) (s : State) :
    (stepStores ar act i s).warp = s.warp := (Model.stepStores_rest ar act i s).1

theorem stepActive_params (ar : Arith) (i : Instr) : ∀ (act : Fin 32 → Bool) (s : State),
    (stepActive ar act i s).params = s.params := by
  induction i with
  | guard p i ih => intro act s; simp only [stepActive]; exact ih _ _
  | guard_not p i ih => intro act s; simp only [stepActive]; exact ih _ _
  | _ => intro act s; first | rfl | exact (Model.stepStores_rest ar _ _ s).2.2

/-- registers that an instruction can write -/
def Instr.wr32 (r : Reg32) : Instr → Bool
  | mov_b32 d _ | mov_u32 d _ | mov_b32_pack d _ | mov_b32_global_smem d
  | add_s32 d _ _ | sub_s32 d _ _ | mul_lo_s32 d _ _ | mad_lo_s32 d _ _ _
  | div_s32 d _ _ | rem_s32 d _ _ | min_s32 d _ _ | mul_hi_s32 d _ _
  | and_b32 d _ _ | or_b32 d _ _ | xor_b32 d _ _ | shl_b32 d _ _ | shr_s32 d _ _ | shr_u32 d _ _
  | bfe_u32 d _ _ _ | bfe_s32 d _ _ _ | add_f32 d _ _ | ld_param_b32 d _ | selp_b32 d _ _ _
  | sub_f32 d _ _ | mul_f32 d _ _ | max_f32 d _ _ | div_full_f32 d _ _ | fma_rn_f32 d _ _ _
  | ex2_approx_ftz_f32 d _ | cvt_f32_f16 d _ | cvt_rn_f16x2_f32 d _ _ | ld_global_b32 d _
  | shfl_sync_bfly_b32 d _ _ _ _
  | atom_global_gpu_acq_rel_add_noftz_f16x2 d _ _ => r == d
  | mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops =>
      r == ops.d[0] || r == ops.d[1] || r == ops.d[2] || r == ops.d[3]
  | ld_shared_v4_b32 dst _ | ldmatrix_sync_aligned_m8n8_x4_shared_b16 dst _
  | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 dst _ | ld_global_v4_b32 dst _ =>
      r == dst[0] || r == dst[1] || r == dst[2] || r == dst[3]
  | ld_shared_v2_b32 dst _ => r == dst[0] || r == dst[1]
  | guard _ i | guard_not _ i => i.wr32 r
  | _ => false

def Instr.wr16 (r : Reg16) : Instr → Bool
  | mov_u16 d _ | mov_b16 d _ | cvt_rn_f16_f32 d _ | ld_global_b16 d _ => r == d
  | mov_b32_unpack dst _ => r == dst[0] || r == dst[1]
  | guard _ i | guard_not _ i => i.wr16 r
  | _ => false

def Instr.wrP (p : PredReg) : Instr → Bool
  | setp_lt_s32 d _ _ | setp_gt_s32 d _ _ | setp_ne_b32 d _ _ | setp_eq_b32 d _ _
  | and_pred d _ _ => p == d
  | guard _ i | guard_not _ i => i.wrP p
  | _ => false

/-! ## atomic add -/

/-- the function that `atomAddWarp` folds over the lanes -/
def atomF (ar : Arith) (act : Fin 32 → Bool) (dst : Reg32) (addr : Addr 64) (src : Src32)
    (before : WarpState) (acc : WarpState × GlobalMem) (lane : Fin 32) : WarpState × GlobalMem :=
  if act lane then
    (fun l => if l = lane then (acc.1 l).set32 dst (acc.2.read32 (addr.read (before lane).r64)) else acc.1 l,
      acc.2.writeBytes (addr.read (before lane).r64)
        (bytes32 (ar.addF16x2 (acc.2.read32 (addr.read (before lane).r64)) (src.read (before lane).r32))))
  else acc

theorem atomAddWarp_eq (ar : Arith) (act : Fin 32 → Bool) (dst : Reg32) (addr : Addr 64) (src : Src32)
    (before : WarpState) (mem : GlobalMem) :
    atomAddWarp ar act dst addr src before mem =
      (List.finRange 32).foldl (atomF ar act dst addr src before) (before, mem) := rfl

theorem atomFold_frame (ar : Arith) (act : Fin 32 → Bool) (dst : Reg32) (addr : Addr 64) (src : Src32)
    (before : WarpState) : ∀ (L : List (Fin 32)) (acc : WarpState × GlobalMem) (l : Fin 32),
    (∀ r, (r == dst) = false →
      (((L.foldl (atomF ar act dst addr src before) acc).1 l).r32 r = (acc.1 l).r32 r)) ∧
    ((L.foldl (atomF ar act dst addr src before) acc).1 l).r16 = (acc.1 l).r16 ∧
    ((L.foldl (atomF ar act dst addr src before) acc).1 l).pred = (acc.1 l).pred ∧
    ((L.foldl (atomF ar act dst addr src before) acc).1 l).special = (acc.1 l).special := by
  intro L
  induction L with
  | nil => intro acc l; exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
  | cons x xs ih =>
    intro acc l
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3, h4⟩ := ih (atomF ar act dst addr src before acc x) l
    have key : (∀ r, (r == dst) = false →
        ((atomF ar act dst addr src before acc x).1 l).r32 r = (acc.1 l).r32 r) ∧
        ((atomF ar act dst addr src before acc x).1 l).r16 = (acc.1 l).r16 ∧
        ((atomF ar act dst addr src before acc x).1 l).pred = (acc.1 l).pred ∧
        ((atomF ar act dst addr src before acc x).1 l).special = (acc.1 l).special := by
      unfold atomF
      split
      · refine ⟨fun r hr => ?_, ?_, ?_, ?_⟩
        · simp only; split
          · simp only [set32_r32]; simp only [beq_eq_false_iff_ne, ne_eq] at hr; simp [hr]
          · rfl
        · simp only; split <;> rfl
        · simp only; split <;> rfl
        · simp only; split <;> rfl
      · exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
    exact ⟨fun r hr => (h1 r hr).trans (key.1 r hr), h2.trans key.2.1, h3.trans key.2.2.1,
      h4.trans key.2.2.2⟩

theorem finIdxOf_none (d : Vector Reg32 4) (r : Reg32)
    (h : (r == d[0] || r == d[1] || r == d[2] || r == d[3]) = false) : d.finIdxOf? r = none := by
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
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

theorem frame (ar : Arith) (i : Instr) : ∀ (act : Fin 32 → Bool) (s : State) (l : Fin 32),
    (∀ r, i.wr32 r = false → ((stepActive ar act i s).warp l).r32 r = (s.warp l).r32 r) ∧
    (∀ r, i.wr16 r = false → ((stepActive ar act i s).warp l).r16 r = (s.warp l).r16 r) ∧
    (∀ p, i.wrP p = false → ((stepActive ar act i s).warp l).pred p = (s.warp l).pred p) ∧
    ((stepActive ar act i s).warp l).special = (s.warp l).special := by
  induction i with
  | guard p i ih => intro act s l; simp only [stepActive, Instr.wr32, Instr.wr16, Instr.wrP]; exact ih _ _ _
  | guard_not p i ih => intro act s l; simp only [stepActive, Instr.wr32, Instr.wr16, Instr.wrP]; exact ih _ _ _
  | mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops =>
    intro act s l
    simp only [stepActive, onActive, stepMma, Instr.wr32, Instr.wr16, Instr.wrP]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr; split
      · simp only [finIdxOf_none ops.d r hr]
      · rfl
    · intro r _; split <;> rfl
    · intro r _; split <;> rfl
    · split <;> rfl
  | atom_global_gpu_acq_rel_add_noftz_f16x2 dst addr src =>
    intro act s l
    simp only [stepActive, Instr.wr32, Instr.wr16, Instr.wrP, atomAddWarp_eq]
    obtain ⟨h1, h2, h3, h4⟩ := atomFold_frame ar act dst addr src s.warp (List.finRange 32) (s.warp, s.global) l
    exact ⟨h1, fun r _ => by rw [h2], fun p _ => by rw [h3], h4⟩
  | _ =>
    intro act s l
    simp only [stepActive, onActive, stores_warp, stepLdmatrix, stepShflBfly, Instr.wr32, Instr.wr16, Instr.wrP]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr; (try split) <;> simp_all [Bool.or_eq_false_iff]
    · intro r hr; (try split) <;> simp_all [Bool.or_eq_false_iff]
    · intro r hr; (try split) <;> simp_all
    · (try split) <;> first | rfl | trivial

/-! ## control -/

def Instr.unguarded (i : Instr) : Bool :=
  match i with
  | guard _ _ | guard_not _ _ => false
  | _ => true

theorem lanes_unguarded (i : Instr) (w : WarpState) (act : Fin 32 → Bool)
    (h : i.unguarded = true) : i.lanes w act = act := by
  cases i <;> first | rfl | simp [Instr.unguarded] at h

/-- shuffle with no guard and with the constant mask -1 -/
def Instr.shflOK : Instr → Bool
  | shfl_sync_bfly_b32 _ _ _ _ (Src.imm m) => m == BitVec.allOnes 32
  | _ => false

def Instr.plain (i : Instr) : Bool :=
  match i.core with
  | bra _ | bra_uni _ | ret | bar_sync _ => false
  | shfl_sync_bfly_b32 _ _ _ _ _ => i.shflOK
  | mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 _
  | ldmatrix_sync_aligned_m8n8_x4_shared_b16 _ _
  | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 _ _ => i.unguarded
  | _ => true

def Instr.isBar (i : Instr) : Bool :=
  match i.core with
  | bar_sync _ => true
  | _ => false

theorem agree_true : agree (fun _ => true) = some true := by decide
theorem agree_false : agree (fun _ => false) = some false := by decide

theorem control_shflOK (i : Instr) (w : WarpState) (h : i.shflOK = true) :
    i.control w = some Control.next := by
  cases i with
  | shfl_sync_bfly_b32 d a b c m =>
    cases m with
    | reg r => simp [Instr.shflOK] at h
    | imm v =>
      simp only [Instr.shflOK, beq_iff_eq] at h
      subst h
      simp only [Instr.control, Instr.core, Instr.lanes, agree_true, Src.read]
      simp
  | _ => simp [Instr.shflOK] at h

theorem control_plain (i : Instr) (w : WarpState) (h : i.plain = true) :
    i.control w = some Control.next := by
  by_cases hs : i.shflOK = true
  · exact control_shflOK i w hs
  have hag : agree (fun _ => true) = some true := by decide
  unfold Instr.plain at h
  unfold Instr.control
  split
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · next hc => rw [hc] at h; rw [lanes_unguarded i w _ h, hag]; rfl
  · next hc => rw [hc] at h; rw [lanes_unguarded i w _ h, hag]; rfl
  · next hc => rw [hc] at h; rw [lanes_unguarded i w _ h, hag]; rfl
  · simp_all
  · rfl

theorem control_sync_isBar (i : Instr) (w : WarpState) (h : i.control w = some Control.sync) :
    i.isBar = true := by
  unfold Instr.control at h
  unfold Instr.isBar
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
  · simp_all
  · cases hx : agree (i.lanes w fun _ => true) <;> simp [hx] at h
  · cases hx : agree (i.lanes w fun _ => true) <;> simp [hx] at h
  · cases hx : agree (i.lanes w fun _ => true) <;> simp [hx] at h
  · cases hx : agree (i.lanes w fun _ => true) with
    | none => simp [hx] at h
    | some b => cases b <;> simp [hx] at h <;> split at h <;> simp at h
  · simp at h

theorem control_jump_core (i : Instr) (w : WarpState) (t : Label)
    (h : i.control w = some (Control.jump t)) : i.core = bra t ∨ i.core = bra_uni t := by
  unfold Instr.control at h
  split at h
  · next t' ht =>
    cases hx : agree (i.lanes w fun _ => true) with
    | none => simp [hx] at h
    | some b => cases b <;> simp [hx] at h; left; rw [ht, h]
  · next t' ht =>
    cases hx : agree (i.lanes w fun _ => true) with
    | none => simp [hx] at h
    | some b => cases b <;> simp [hx] at h; right; rw [ht, h]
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
    | some b => cases b <;> simp [hx] at h <;> split at h <;> simp at h
  · simp at h

theorem lanes_congr (i : Instr) : ∀ (w1 w2 : WarpState) (act : Fin 32 → Bool),
    (∀ l, (w1 l).pred = (w2 l).pred) → i.lanes w1 act = i.lanes w2 act := by
  induction i with
  | guard p i ih => intro w1 w2 act h; simp only [Instr.lanes, h]; exact ih _ _ _ h
  | guard_not p i ih => intro w1 w2 act h; simp only [Instr.lanes, h]; exact ih _ _ _ h
  | _ => intro w1 w2 act _; rfl

def Instr.noShfl (i : Instr) : Bool :=
  match i.core with
  | shfl_sync_bfly_b32 _ _ _ _ _ => false
  | _ => true

theorem control_congr (i : Instr) (w1 w2 : WarpState) (h : ∀ l, (w1 l).pred = (w2 l).pred)
    (hn : i.noShfl = true) : i.control w1 = i.control w2 := by
  unfold Instr.control
  rw [lanes_congr i w1 w2 _ h]
  unfold Instr.noShfl at hn
  split <;> first | rfl | simp_all

/-- the control of an instruction is the same for two warps with the same predicates -/
theorem control_congr' (i : Instr) (w1 w2 : WarpState) (h : ∀ l, (w1 l).pred = (w2 l).pred)
    (hn : (i.plain || i.noShfl) = true) : i.control w1 = i.control w2 := by
  rcases Bool.or_eq_true_iff.1 hn with hp | hp
  · rw [control_plain i w1 hp, control_plain i w2 hp]
  · exact control_congr i w1 w2 h hp

theorem control_guard_bra (p : PredReg) (t : Label) (w : WarpState) (b : Bool)
    (h : ∀ l, (w l).pred p = b) :
    (guard p (bra t)).control w = some (if b then Control.jump t else Control.next) := by
  simp only [Instr.control, Instr.core, Instr.lanes, h, Bool.true_and]
  cases b
  · rw [agree_false]; rfl
  · rw [agree_true]; rfl

theorem control_guard_not_bra (p : PredReg) (t : Label) (w : WarpState) (b : Bool)
    (h : ∀ l, (w l).pred p = b) :
    (guard_not p (bra t)).control w = some (if b then Control.next else Control.jump t) := by
  simp only [Instr.control, Instr.core, Instr.lanes, h, Bool.true_and]
  cases b
  · simp only [Bool.not_false]; rw [agree_true]; rfl
  · simp only [Bool.not_true]; rw [agree_false]; rfl

theorem control_bra_uni (t : Label) (w : WarpState) :
    (bra_uni t).control w = some (Control.jump t) := by
  simp only [Instr.control, Instr.core, Instr.lanes]; rw [agree_true]; rfl

theorem control_ret (w : WarpState) : Instr.ret.control w = some Control.stop := by
  simp only [Instr.control, Instr.core, Instr.lanes]; rw [agree_true]; rfl

theorem control_bar (k : Nat) (w : WarpState) : (bar_sync k).control w = some Control.sync := by
  simp only [Instr.control, Instr.core, Instr.lanes]; rw [agree_true]; rfl

/-! ## one warp step -/

theorem warpStep_cases {ar : Arith} {K : List Instr} {a : Nat} {s : State} {p : Pos} {s' : State}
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

theorem warpStep_params {ar : Arith} {K : List Instr} {a : Nat} {s : State} {p : Pos} {s' : State}
    (h : warpStep ar K a s = some (p, s')) : s'.params = s.params := by
  obtain ⟨i, _, h | h | ⟨_, _, h⟩ | h⟩ := warpStep_cases h
  · rw [h.2.2]
  · rw [h.2.2]
  · rw [h.2.2.2]
  · rw [h.2.2]; exact stepActive_params _ _ _ _

theorem warpStep_next {ar : Arith} {K : List Instr} {a : Nat} {s : State} {i : Instr}
    (hk : K[a]? = some i) (hc : i.control s.warp = some Control.next) :
    warpStep ar K a s = some (⟨a + 1, Status.running⟩, step ar i s) := by
  simp [warpStep, hk, hc]

theorem warpStep_stop {ar : Arith} {K : List Instr} {a : Nat} {s : State} {i : Instr}
    (hk : K[a]? = some i) (hc : i.control s.warp = some Control.stop) :
    warpStep ar K a s = some (⟨a, Status.done⟩, s) := by
  simp [warpStep, hk, hc]

theorem warpStep_sync {ar : Arith} {K : List Instr} {a : Nat} {s : State} {i : Instr}
    (hk : K[a]? = some i) (hc : i.control s.warp = some Control.sync) :
    warpStep ar K a s = some (⟨a, Status.waiting⟩, s) := by
  simp [warpStep, hk, hc]

theorem warpStep_jump {ar : Arith} {K : List Instr} {a a' : Nat} {s : State} {i : Instr} {t : Label}
    (hk : K[a]? = some i) (hc : i.control s.warp = some (Control.jump t))
    (hf : findLabel K t = some a') :
    warpStep ar K a s = some (⟨a', Status.running⟩, s) := by
  simp [warpStep, hk, hc, hf]

theorem warpStep_special {ar : Arith} {K : List Instr} {a : Nat} {s : State} {p : Pos} {s' : State}
    (h : warpStep ar K a s = some (p, s')) (l : Fin 32) :
    (s'.warp l).special = (s.warp l).special := by
  obtain ⟨i, _, h | h | ⟨_, _, h⟩ | h⟩ := warpStep_cases h
  · rw [h.2.2]
  · rw [h.2.2]
  · rw [h.2.2.2]
  · rw [h.2.2]; exact (frame ar i _ s l).2.2.2

/-- the value of %ctaid.z in lane 0 -/
def zOf (s : State) : BitVec 32 := (s.warp 0).special SpecialReg.ctaidZ

theorem warpStep_zOf {ar : Arith} {K : List Instr} {a : Nat} {s : State} {p : Pos} {s' : State}
    (h : warpStep ar K a s = some (p, s')) : zOf s' = zOf s := by
  unfold zOf; rw [warpStep_special h 0]

/-! # Part 1: schedules, barriers, termination certificate -/

section Sched
variable {n : Nat} {ar : Arith} {K : List Instr}

theorem runSched_append (ar : Arith) (K : List Instr) (s1 s2 : List (Fin n)) (c : Config n) :
    runSched ar K (s1 ++ s2) c = (runSched ar K s1 c).bind (runSched ar K s2) := by
  induction s1 generalizing c with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.cons_append, runSched]
    cases stepWarp ar K w c with
    | none => rfl
    | some c' => simp only [Option.bind_some]; exact ih _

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

theorem pos_setWarp_self (c : Config n) (w : Fin n) (p : Pos) (s : State) :
    (c.setWarp w p s).pos w = p := by simp [Config.setWarp]

theorem pos_setWarp_ne (c : Config n) (w v : Fin n) (p : Pos) (s : State) (h : v ≠ w) :
    (c.setWarp w p s).pos v = c.pos v := by simp [Config.setWarp, h]

theorem view_setWarp_self (c : Config n) (w : Fin n) (p : Pos) (s : State)
    (h : s.params = c.block.params) : (c.setWarp w p s).block.view w = s := by
  cases s with
  | mk warp shared global async params =>
    simp only at h
    simp [Config.setWarp, Block.update, Block.view, h]

theorem view_setWarp_ne (c : Config n) (w v : Fin n) (p : Pos) (s : State) (h : v ≠ w) :
    (c.setWarp w p s).block.view v =
      { c.block.view v with shared := s.shared, global := s.global } := by
  simp [Config.setWarp, Block.update, Block.view, h]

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

def atSync (K : List Instr) (a : Nat) (w : WarpState) : Prop :=
  ∃ i, K[a]? = some i ∧ i.control w = some Control.sync

theorem warpStep_waiting {a : Nat} {s : State} {p : Pos} {s' : State}
    (h : warpStep ar K a s = some (p, s')) (hp : p.status = Status.waiting) :
    p.pc = a ∧ s' = s ∧ atSync K a s.warp := by
  obtain ⟨i, hk, h | h | ⟨_, _, h⟩ | h⟩ := warpStep_cases h
  · rw [h.2.1] at hp; cases hp
  · exact ⟨by rw [h.2.1], h.2.2, i, hk, h.1⟩
  · rw [h.2.2.1] at hp; cases hp
  · rw [h.2.1] at hp; cases hp

theorem warpStep_done {a : Nat} {s : State} {p : Pos} {s' : State}
    (h : warpStep ar K a s = some (p, s')) (hp : p.status = Status.done) :
    p.pc = a ∧ s' = s := by
  obtain ⟨i, hk, h | h | ⟨_, _, h⟩ | h⟩ := warpStep_cases h
  · exact ⟨by rw [h.2.1], h.2.2⟩
  · rw [h.2.1] at hp; cases hp
  · rw [h.2.2.1] at hp; cases hp
  · rw [h.2.1] at hp; cases hp

theorem sum_map_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem sum_map_lt {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x)
    (x0 : α) (hx : x0 ∈ l) (hlt : f x0 < g x0) : (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := sum_map_le l f g (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases List.mem_cons.1 hx with rfl | hx'
    · omega
    · have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) hx'
      omega

/-- certificate that a kernel terminates (used for each block of the grid);
the start must have the same %ctaid.z in all lanes -/
structure TCert (ar : Arith) (K : List Instr) where
  inv : Nat → State → Prop
  epoch : Nat → State → Nat
  mu : Nat → State → Nat
  inv_stable : ∀ a s sh gl, inv a s → inv a { s with shared := sh, global := gl }
  epoch_stable : ∀ a s sh gl, epoch a { s with shared := sh, global := gl } = epoch a s
  mu_stable : ∀ a s sh gl, mu a { s with shared := sh, global := gl } = mu a s
  init : ∀ s, (∀ l, (s.warp l).special SpecialReg.ctaidZ = zOf s) → inv 0 s
  epoch_init : ∀ s, epoch 0 s = 0
  step : ∀ a s, inv a s → ∃ p s', warpStep ar K a s = some (p, s') ∧
      match p.status with
      | Status.running => inv p.pc s' ∧ epoch p.pc s' = epoch a s ∧ mu p.pc s' < mu a s
      | Status.waiting => inv (a + 1) s ∧ epoch (a + 1) s = epoch a s + 1 ∧ mu (a + 1) s < mu a s
      | Status.done => 0 < mu a s
  align : ∀ a s a' s', inv a s → inv a' s' → s.params = s'.params → zOf s = zOf s' →
      atSync K a s.warp → atSync K a' s'.warp → epoch a s = epoch a' s' → a = a'

namespace TCert
variable (T : TCert ar K)

def WJ (E : Nat) (Z : BitVec 32) (p : Pos) (s : State) : Prop :=
  match p.status with
  | Status.running => T.inv p.pc s ∧ T.epoch p.pc s = E ∧ zOf s = Z
  | Status.waiting => T.inv p.pc s ∧ T.epoch p.pc s = E ∧ atSync K p.pc s.warp ∧ zOf s = Z
  | Status.done => True

def wm (p : Pos) (s : State) : Nat :=
  match p.status with
  | Status.running => T.mu p.pc s
  | Status.waiting => T.mu (p.pc + 1) s
  | Status.done => 0

def M (c : Config n) : Nat :=
  ((List.finRange n).map fun w => T.wm (c.pos w) (c.block.view w)).sum

def J (c : Config n) : Prop :=
  (∃ E Z, ∀ w, T.WJ E Z (c.pos w) (c.block.view w)) ∧
  ((∃ w, (c.pos w).status = Status.running) ∨ ∀ w, (c.pos w).status = Status.done)

theorem WJ_stable (E : Nat) (Z : BitVec 32) (p : Pos) (s : State) (sh : SharedMem) (gl : GlobalMem)
    (h : T.WJ E Z p s) : T.WJ E Z p { s with shared := sh, global := gl } := by
  unfold WJ at *
  cases hst : p.status with
  | running =>
    simp only [hst] at h ⊢
    exact ⟨T.inv_stable _ _ _ _ h.1, by rw [T.epoch_stable]; exact h.2.1, h.2.2⟩
  | waiting =>
    simp only [hst] at h ⊢
    exact ⟨T.inv_stable _ _ _ _ h.1, by rw [T.epoch_stable]; exact h.2.1, h.2.2.1, h.2.2.2⟩
  | done => trivial

theorem wm_stable (p : Pos) (s : State) (sh : SharedMem) (gl : GlobalMem) :
    T.wm p { s with shared := sh, global := gl } = T.wm p s := by
  unfold wm
  cases p.status <;> simp only [T.mu_stable]

theorem release_J (c : Config n) (h : ∃ E Z, ∀ w, T.WJ E Z (c.pos w) (c.block.view w)) :
    T.J c.release ∧ T.M c.release = T.M c := by
  obtain ⟨E, Z, hE⟩ := h
  by_cases hb : c.atBarrier = true
  · obtain ⟨⟨w0, hw0⟩, hnr, _⟩ := (atBarrier_iff c).1 hb
    have hpos := release_pos_of c hb
    have hblk := release_block c
    have key : ∀ w, T.WJ (E + 1) Z (c.release.pos w) (c.block.view w) ∧
        T.wm (c.release.pos w) (c.block.view w) = T.wm (c.pos w) (c.block.view w) := by
      intro w
      rw [hpos w]
      cases hst : (c.pos w).status with
      | running => exact absurd hst (hnr w)
      | waiting =>
        have h := hE w
        simp only [WJ, hst] at h
        obtain ⟨hinv, hep, ⟨i, hk, hc⟩, hz⟩ := h
        obtain ⟨p, s', hstep, hm⟩ := T.step _ _ hinv
        rw [warpStep_sync hk hc] at hstep
        injection hstep with hstep
        injection hstep with hp hs
        subst hp
        simp only at hm
        refine ⟨?_, ?_⟩
        · simp only [WJ, ite_true]
          exact ⟨hm.1, by rw [hm.2.1, hep], hz⟩
        · simp only [wm, ite_true, hst]
      | done => simp [WJ, wm, hst]
    refine ⟨⟨⟨E + 1, Z, fun w => by rw [hblk]; exact (key w).1⟩,
      Or.inl ⟨w0, by rw [hpos w0]; simp [hw0]⟩⟩, ?_⟩
    unfold M; rw [hblk]; congr 1
    apply List.map_congr_left; intro w _; exact (key w).2
  · have hb' : c.atBarrier = false := by simpa using hb
    rw [release_of_not c hb']
    refine ⟨⟨⟨E, Z, hE⟩, ?_⟩, rfl⟩
    by_cases hr : ∃ w, (c.pos w).status = Status.running
    · exact Or.inl hr
    · by_cases hw : ∃ w, (c.pos w).status = Status.waiting
      · exfalso
        have hbt : c.atBarrier = true := by
          refine (atBarrier_iff c).2 ⟨hw, fun w h => hr ⟨w, h⟩, ?_⟩
          intro v w hv hw'
          have h1 := hE v; have h2 := hE w
          simp only [WJ, hv] at h1; simp only [WJ, hw'] at h2
          exact T.align _ _ _ _ h1.1 h2.1 rfl (h1.2.2.2.trans h2.2.2.2.symm) h1.2.2.1 h2.2.2.1
            (h1.2.1.trans h2.2.1.symm)
        rw [hbt] at hb'; cases hb'
      · right; intro w
        cases hst : (c.pos w).status with
        | running => exact absurd ⟨w, hst⟩ hr
        | waiting => exact absurd ⟨w, hst⟩ hw
        | done => rfl

theorem step_J (c : Config n) (hJ : T.J c) (w : Fin n) :
    ∃ c', stepWarp ar K w c = some c' ∧ T.J c'.release ∧ T.M c'.release ≤ T.M c ∧
      ((c.pos w).status = Status.running → T.M c'.release < T.M c) := by
  obtain ⟨⟨E, Z, hE⟩, _⟩ := hJ
  by_cases hr : (c.pos w).status = Status.running
  · have hw := hE w
    simp only [WJ, hr] at hw
    obtain ⟨p, s', hstep, hm⟩ := T.step _ _ hw.1
    have hpar : s'.params = c.block.params := warpStep_params hstep
    have hz' : zOf s' = Z := (warpStep_zOf hstep).trans hw.2.2
    refine ⟨c.setWarp w p s', by rw [stepWarp_running c w hr, hstep]; rfl, ?_⟩
    have hself : T.WJ E Z p s' ∧ T.wm p s' < T.wm (c.pos w) (c.block.view w) := by
      have e0 : T.wm (c.pos w) (c.block.view w) = T.mu (c.pos w).pc (c.block.view w) := by
        simp only [wm, hr]
      rw [e0]
      cases hst : p.status with
      | running =>
        simp only [hst] at hm
        simp only [WJ, wm, hst]
        exact ⟨⟨hm.1, hm.2.1.trans hw.2.1, hz'⟩, hm.2.2⟩
      | waiting =>
        simp only [hst] at hm
        obtain ⟨hpc, hs, hsy⟩ := warpStep_waiting hstep hst
        subst hs
        simp only [WJ, wm, hst, hpc]
        exact ⟨⟨hw.1, hw.2.1, hsy, hw.2.2⟩, hm.2.2⟩
      | done =>
        simp only [hst] at hm
        simp only [WJ, wm, hst]
        exact ⟨trivial, hm⟩
    have hall : ∀ v, T.WJ E Z ((c.setWarp w p s').pos v) ((c.setWarp w p s').block.view v) ∧
        T.wm ((c.setWarp w p s').pos v) ((c.setWarp w p s').block.view v) ≤
          T.wm (c.pos v) (c.block.view v) := by
      intro v
      by_cases hv : v = w
      · subst hv
        rw [pos_setWarp_self, view_setWarp_self c v p s' hpar]
        exact ⟨hself.1, Nat.le_of_lt hself.2⟩
      · rw [pos_setWarp_ne c w v p s' hv, view_setWarp_ne c w v p s' hv]
        exact ⟨T.WJ_stable _ _ _ _ _ _ (hE v), Nat.le_of_eq (T.wm_stable _ _ _ _)⟩
    obtain ⟨hJ', hM⟩ := T.release_J (c.setWarp w p s') ⟨E, Z, fun v => (hall v).1⟩
    have hlt : T.M (c.setWarp w p s') < T.M c := by
      unfold M
      apply sum_map_lt _ _ _ (fun v _ => (hall v).2) w (List.mem_finRange w)
      rw [pos_setWarp_self, view_setWarp_self c w p s' hpar]
      exact hself.2
    exact ⟨hJ', by rw [hM]; exact Nat.le_of_lt hlt, fun _ => by rw [hM]; exact hlt⟩
  · obtain ⟨hJ', hM⟩ := T.release_J c ⟨E, Z, hE⟩
    exact ⟨c, stepWarp_not_running c w hr, hJ', Nat.le_of_eq hM, fun h => absurd h hr⟩

theorem run_J (sched : List (Fin n)) : ∀ (c : Config n), T.J c →
    ∃ c', runSched ar K sched c = some c' ∧ T.J c' := by
  induction sched with
  | nil => intro c h; exact ⟨c, rfl, h⟩
  | cons w rest ih =>
    intro c h
    obtain ⟨c1, h1, hJ1, _⟩ := T.step_J c h w
    obtain ⟨c2, h2, hJ2⟩ := ih _ hJ1
    exact ⟨c2, by simp only [runSched, h1, Option.bind_some]; exact h2, hJ2⟩

theorem start_J (b : Block n) (Z : BitVec 32)
    (hz : ∀ w l, (b.warp w l).special SpecialReg.ctaidZ = Z) : T.J (Config.start b) := by
  refine ⟨⟨0, Z, fun w => ?_⟩, ?_⟩
  · simp only [WJ, Config.start]
    have hz0 : zOf (b.view w) = Z := hz w 0
    exact ⟨T.init _ (fun l => (hz w l).trans hz0.symm), T.epoch_init _, hz0⟩
  · by_cases h : ∃ w : Fin n, ((Config.start b).pos w).status = Status.running
    · exact Or.inl h
    · right; intro w; exact absurd ⟨w, rfl⟩ h

end TCert

end Sched

/-! # Part 1b: forward simulation with stutter, for one block -/

section Sim
variable {n : Nat} {ar : Arith} {KA KB : List Instr}

/-- per-warp forward simulation from kernel A to kernel B (B may stand still on a step of A) -/
structure FSim (ar : Arith) (KA KB : List Instr) where
  f : Nat → Nat
  R : Nat → State → State → Prop
  f_mono : ∀ a b, a ≤ b → f a ≤ f b
  f_zero : f 0 = 0
  R_mem : ∀ a sA sB, R a sA sB → sA.shared = sB.shared ∧ sA.global = sB.global
  R_stable : ∀ a sA sB sh gl, R a sA sB →
    R a { sA with shared := sh, global := gl } { sB with shared := sh, global := gl }
  init : ∀ s, R 0 s s
  step : ∀ a sA sB pA sA', R a sA sB → warpStep ar KA a sA = some (pA, sA') →
    (pA = ⟨a + 1, Status.running⟩ ∧ f (a + 1) = f a ∧ R (a + 1) sA' sB) ∨
    (∃ sB', warpStep ar KB (f a) sB = some (⟨f pA.pc, pA.status⟩, sB') ∧
       sA'.shared = sB'.shared ∧ sA'.global = sB'.global ∧
       match pA.status with
       | Status.running => R pA.pc sA' sB'
       | Status.waiting => f (a + 1) = f a + 1 ∧ R (a + 1) sA' sB'
       | Status.done => True)
  prog : ∀ a sA sB, R a sA sB → warpStep ar KB (f a) sB ≠ none → warpStep ar KA a sA ≠ none

namespace FSim
variable (S : FSim ar KA KB)

def PosRel (pA pB : Pos) (sA sB : State) : Prop :=
  pB.status = pA.status ∧ pB.pc = S.f pA.pc ∧
  match pA.status with
  | Status.running => S.R pA.pc sA sB
  | Status.waiting => S.f (pA.pc + 1) = S.f pA.pc + 1 ∧ S.R (pA.pc + 1) sA sB
  | Status.done => True

def Rel (cA cB : Config n) : Prop :=
  cA.block.shared = cB.block.shared ∧ cA.block.global = cB.block.global ∧
  ∀ w, S.PosRel (cA.pos w) (cB.pos w) (cA.block.view w) (cB.block.view w)

theorem PosRel_stable (pA pB : Pos) (sA sB : State) (sh : SharedMem) (gl : GlobalMem)
    (h : S.PosRel pA pB sA sB) :
    S.PosRel pA pB { sA with shared := sh, global := gl } { sB with shared := sh, global := gl } := by
  unfold PosRel at *
  refine ⟨h.1, h.2.1, ?_⟩
  have h3 := h.2.2
  cases hst : pA.status with
  | running => simp only [hst] at h3 ⊢; exact S.R_stable _ _ _ _ _ h3
  | waiting => simp only [hst] at h3 ⊢; exact ⟨h3.1, S.R_stable _ _ _ _ _ h3.2⟩
  | done => trivial

theorem Rel_release {cA cB : Config n} (h : S.Rel cA cB) : S.Rel cA.release cB.release := by
  obtain ⟨hs, hg, hw⟩ := h
  have hst : ∀ w, (cB.pos w).status = (cA.pos w).status := fun w => (hw w).1
  have hpc : ∀ w, (cB.pos w).pc = S.f (cA.pos w).pc := fun w => (hw w).2.1
  have hbar : cA.atBarrier = true ↔ cB.atBarrier = true := by
    rw [atBarrier_iff, atBarrier_iff]
    simp only [hst]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun v w hv hw' => ?_⟩
      rw [hpc v, hpc w, h3 v w hv hw']
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun v w hv hw' => ?_⟩
      have e := h3 v w hv hw'
      rw [hpc v, hpc w] at e
      have fv := (hw v).2.2
      have fw := (hw w).2.2
      simp only [hv] at fv
      simp only [hw'] at fw
      by_cases hlt : (cA.pos v).pc < (cA.pos w).pc
      · have m := S.f_mono ((cA.pos v).pc + 1) (cA.pos w).pc (by omega)
        have f1 := fv.1
        omega
      · by_cases hgt : (cA.pos w).pc < (cA.pos v).pc
        · have m := S.f_mono ((cA.pos w).pc + 1) (cA.pos v).pc (by omega)
          have f1 := fw.1
          omega
        · omega
  by_cases hb : cA.atBarrier = true
  · have hb2 : cB.atBarrier = true := hbar.1 hb
    refine ⟨by rw [release_block, release_block]; exact hs,
      by rw [release_block, release_block]; exact hg, fun w => ?_⟩
    rw [release_block, release_block, release_pos_of cA hb, release_pos_of cB hb2, hst w]
    have h3 := hw w
    cases hc : (cA.pos w).status with
    | waiting =>
      simp only [PosRel, hc] at h3
      simp only [PosRel, ite_true]
      exact ⟨trivial, by rw [h3.2.1]; exact h3.2.2.1.symm, h3.2.2.2⟩
    | running => simpa [hc] using h3
    | done => simpa [hc] using h3
  · have hb1 : cA.atBarrier = false := by simpa using hb
    have hb2 : cB.atBarrier = false := by
      cases hx : cB.atBarrier with
      | false => rfl
      | true => exact absurd (hbar.2 hx) hb
    rw [release_of_not cA hb1, release_of_not cB hb2]
    exact ⟨hs, hg, hw⟩

theorem step_running {cA cB : Config n} (h : S.Rel cA cB) (w : Fin n)
    (hr : (cA.pos w).status = Status.running) {pA : Pos} {sA' : State}
    (hstep : warpStep ar KA (cA.pos w).pc (cA.block.view w) = some (pA, sA')) :
    (pA = ⟨(cA.pos w).pc + 1, Status.running⟩ ∧ S.Rel (cA.setWarp w pA sA') cB) ∨
    (∃ cB1, stepWarp ar KB w cB = some cB1 ∧ S.Rel (cA.setWarp w pA sA') cB1) := by
  obtain ⟨hs, hg, hw⟩ := h
  have hRw := hw w
  simp only [PosRel, hr] at hRw
  obtain ⟨hstB, hpcB, hR⟩ := hRw
  have hparA : sA'.params = cA.block.params := warpStep_params hstep
  rcases S.step _ _ _ _ _ hR hstep with ⟨hp, hf, hR'⟩ | ⟨sB', hB, hsh, hgl, hm⟩
  · left
    refine ⟨hp, ?_⟩
    have hmem := S.R_mem _ _ _ hR'
    have hsh : sA'.shared = cB.block.shared := hmem.1
    have hgl : sA'.global = cB.block.global := hmem.2
    refine ⟨hsh, hgl, fun v => ?_⟩
    by_cases hv : v = w
    · subst hv
      rw [pos_setWarp_self, view_setWarp_self cA v pA sA' hparA, hp]
      simp only [PosRel]
      exact ⟨hstB, by rw [hpcB, hf], hR'⟩
    · rw [pos_setWarp_ne cA w v pA sA' hv, view_setWarp_ne cA w v pA sA' hv]
      have e : cB.block.view v =
          { cB.block.view v with shared := sA'.shared, global := sA'.global } := by
        rw [hsh, hgl]; rfl
      rw [e]
      exact S.PosRel_stable _ _ _ _ _ _ (hw v)
  · right
    have hparB : sB'.params = cB.block.params := warpStep_params hB
    refine ⟨cB.setWarp w ⟨S.f pA.pc, pA.status⟩ sB', ?_, ?_⟩
    · rw [stepWarp_running cB w hstB, hpcB, hB]; rfl
    · refine ⟨hsh, hgl, fun v => ?_⟩
      by_cases hv : v = w
      · subst hv
        rw [pos_setWarp_self, pos_setWarp_self, view_setWarp_self cA v pA sA' hparA,
          view_setWarp_self cB v _ sB' hparB]
        refine ⟨rfl, rfl, ?_⟩
        cases hst : pA.status with
        | running => simp only [hst] at hm ⊢; exact hm
        | waiting =>
          simp only [hst] at hm ⊢
          rw [(warpStep_waiting hstep hst).1]; exact hm
        | done => trivial
      · rw [pos_setWarp_ne cA w v pA sA' hv, view_setWarp_ne cA w v pA sA' hv,
          pos_setWarp_ne cB w v _ sB' hv, view_setWarp_ne cB w v _ sB' hv, ← hsh, ← hgl]
        exact S.PosRel_stable _ _ _ _ _ _ (hw v)

theorem not_atBarrier_of_running (c : Config n) (w : Fin n)
    (h : (c.pos w).status = Status.running) : c.atBarrier = false := by
  cases hb : c.atBarrier with
  | false => rfl
  | true => exact absurd h (((atBarrier_iff c).1 hb).2.1 w)

/-- one step of A is matched by zero or one step of B -/
theorem fwd_step' {cA cB cA' : Config n} (h : S.Rel cA cB) (w : Fin n)
    (hstep : stepWarp ar KA w cA = some cA') :
    S.Rel cA'.release cB ∨ ∃ cB1, stepWarp ar KB w cB = some cB1 ∧ S.Rel cA'.release cB1.release := by
  by_cases hr : (cA.pos w).status = Status.running
  · rw [stepWarp_running cA w hr] at hstep
    cases hws : warpStep ar KA (cA.pos w).pc (cA.block.view w) with
    | none => rw [hws] at hstep; cases hstep
    | some r =>
      obtain ⟨pA, sA'⟩ := r
      rw [hws] at hstep
      simp only [Option.map_some, Option.some.injEq] at hstep
      subst hstep
      rcases S.step_running h w hr hws with ⟨hp, hR⟩ | ⟨cB1, hB, hR⟩
      · left
        rw [release_of_not _ (not_atBarrier_of_running _ w (by rw [pos_setWarp_self, hp]))]
        exact hR
      · exact Or.inr ⟨cB1, hB, S.Rel_release hR⟩
  · rw [stepWarp_not_running cA w hr] at hstep
    injection hstep with hstep
    subst hstep
    have hrB : (cB.pos w).status ≠ Status.running := by rw [(h.2.2 w).1]; exact hr
    exact Or.inr ⟨cB, stepWarp_not_running cB w hrB, S.Rel_release h⟩

def NonStuck (ar : Arith) (K : List Instr) (c : Config n) : Prop :=
  ∀ sch, runSched ar K sch c ≠ none

theorem NonStuck.run {K : List Instr} {c c' : Config n} (h : NonStuck ar K c) (sch : List (Fin n))
    (hr : runSched ar K sch c = some c') : NonStuck ar K c' := by
  intro sch' hn
  apply h (sch ++ sch')
  rw [runSched_append, hr]; exact hn

/-- one step of B is matched by one or more steps of A (A never gets stuck) -/
theorem bwd_step_aux (w : Fin n) : ∀ (k : Nat) (cA cB : Config n),
    KA.length - (cA.pos w).pc ≤ k → S.Rel cA cB → NonStuck ar KA cA →
    (cA.pos w).status = Status.running →
    ∃ schA cA' cB', runSched ar KA schA cA = some cA' ∧ stepWarp ar KB w cB = some cB' ∧
      S.Rel cA' cB'.release := by
  intro k
  induction k with
  | zero =>
    intro cA cB hk h hns hr
    cases hs : stepWarp ar KA w cA with
    | none => exact absurd (by simp [runSched, hs]) (hns [w])
    | some c1 =>
      rw [stepWarp_running cA w hr] at hs
      cases hws : warpStep ar KA (cA.pos w).pc (cA.block.view w) with
      | none => rw [hws] at hs; cases hs
      | some r =>
        obtain ⟨i, hi, _⟩ := warpStep_cases (p := r.1) (s' := r.2) hws
        have := (List.getElem?_eq_some_iff.1 hi).1
        omega
  | succ k ih =>
    intro cA cB hk h hns hr
    cases hs : stepWarp ar KA w cA with
    | none => exact absurd (by simp [runSched, hs]) (hns [w])
    | some c1 =>
      have hs0 := hs
      rw [stepWarp_running cA w hr] at hs
      cases hws : warpStep ar KA (cA.pos w).pc (cA.block.view w) with
      | none => rw [hws] at hs; cases hs
      | some r =>
        obtain ⟨pA, sA'⟩ := r
        rw [hws] at hs
        simp only [Option.map_some, Option.some.injEq] at hs
        subst hs
        obtain ⟨i, hi, _⟩ := warpStep_cases hws
        have hlen := (List.getElem?_eq_some_iff.1 hi).1
        rcases S.step_running h w hr hws with ⟨hp, hR⟩ | ⟨cB1, hB, hR⟩
        · have hrel : (cA.setWarp w pA sA').release = cA.setWarp w pA sA' :=
            release_of_not _ (not_atBarrier_of_running _ w (by rw [pos_setWarp_self, hp]))
          have hrun1 : runSched ar KA [w] cA = some (cA.setWarp w pA sA') := by
            simp [runSched, hs0, hrel]
          obtain ⟨schA, cA', cB', hA, hB, hR'⟩ := ih (cA.setWarp w pA sA') cB
            (by rw [pos_setWarp_self, hp]; simp only; omega) hR (hns.run [w] hrun1)
            (by rw [pos_setWarp_self, hp])
          exact ⟨[w] ++ schA, cA', cB', by rw [runSched_append, hrun1]; exact hA, hB, hR'⟩
        · exact ⟨[w], (cA.setWarp w pA sA').release, cB1, by simp [runSched, hs0], hB,
            S.Rel_release hR⟩

theorem bwd_step {cA cB : Config n} (h : S.Rel cA cB) (hns : NonStuck ar KA cA) (w : Fin n) :
    ∃ schA cA' cB', runSched ar KA schA cA = some cA' ∧ stepWarp ar KB w cB = some cB' ∧
      S.Rel cA' cB'.release := by
  by_cases hr : (cA.pos w).status = Status.running
  · exact S.bwd_step_aux w _ cA cB (Nat.le_refl _) h hns hr
  · have hrB : (cB.pos w).status ≠ Status.running := by rw [(h.2.2 w).1]; exact hr
    exact ⟨[w], cA.release, cB, by simp [runSched, stepWarp_not_running cA w hr],
      stepWarp_not_running cB w hrB, S.Rel_release h⟩

/-- one step of B is matched by one or more steps of A (no hypothesis on A: `prog`) -/
theorem bwd2_step_aux (w : Fin n) : ∀ (k : Nat) (cA cB cB' : Config n),
    KA.length - (cA.pos w).pc ≤ k → S.Rel cA cB → (cA.pos w).status = Status.running →
    stepWarp ar KB w cB = some cB' →
    ∃ schA cA', runSched ar KA schA cA = some cA' ∧ S.Rel cA' cB'.release := by
  intro k
  induction k with
  | zero =>
    intro cA cB cB' hk h hr hB
    have hstB : (cB.pos w).status = Status.running := by rw [(h.2.2 w).1]; exact hr
    have hRw := h.2.2 w
    simp only [PosRel, hr] at hRw
    rw [stepWarp_running cB w hstB, hRw.2.1] at hB
    have hBne : warpStep ar KB (S.f (cA.pos w).pc) (cB.block.view w) ≠ none := by
      intro hn; rw [hn] at hB; cases hB
    cases hws : warpStep ar KA (cA.pos w).pc (cA.block.view w) with
    | none => exact absurd hws (S.prog _ _ _ hRw.2.2 hBne)
    | some r =>
      obtain ⟨i, hi, _⟩ := warpStep_cases (p := r.1) (s' := r.2) hws
      have := (List.getElem?_eq_some_iff.1 hi).1
      omega
  | succ k ih =>
    intro cA cB cB' hk h hr hB
    have hstB : (cB.pos w).status = Status.running := by rw [(h.2.2 w).1]; exact hr
    have hRw := h.2.2 w
    simp only [PosRel, hr] at hRw
    have hB0 := hB
    rw [stepWarp_running cB w hstB, hRw.2.1] at hB
    have hBne : warpStep ar KB (S.f (cA.pos w).pc) (cB.block.view w) ≠ none := by
      intro hn; rw [hn] at hB; cases hB
    cases hws : warpStep ar KA (cA.pos w).pc (cA.block.view w) with
    | none => exact absurd hws (S.prog _ _ _ hRw.2.2 hBne)
    | some r =>
      obtain ⟨pA, sA'⟩ := r
      have hs0 : stepWarp ar KA w cA = some (cA.setWarp w pA sA') := by
        rw [stepWarp_running cA w hr, hws]; rfl
      obtain ⟨i, hi, _⟩ := warpStep_cases hws
      have hlen := (List.getElem?_eq_some_iff.1 hi).1
      rcases S.step_running h w hr hws with ⟨hp, hR⟩ | ⟨cB1, hB1, hR⟩
      · have hrel : (cA.setWarp w pA sA').release = cA.setWarp w pA sA' :=
          release_of_not _ (not_atBarrier_of_running _ w (by rw [pos_setWarp_self, hp]))
        have hrun1 : runSched ar KA [w] cA = some (cA.setWarp w pA sA') := by
          simp [runSched, hs0, hrel]
        obtain ⟨schA, cA', hA, hR'⟩ := ih (cA.setWarp w pA sA') cB cB'
          (by rw [pos_setWarp_self, hp]; simp only; omega) hR
          (by rw [pos_setWarp_self, hp]) hB0
        exact ⟨[w] ++ schA, cA', by rw [runSched_append, hrun1]; exact hA, hR'⟩
      · rw [hB0] at hB1
        injection hB1 with hB1
        subst hB1
        exact ⟨[w], (cA.setWarp w pA sA').release, by simp [runSched, hs0], S.Rel_release hR⟩

theorem bwd2_step {cA cB cB' : Config n} (h : S.Rel cA cB) (w : Fin n)
    (hB : stepWarp ar KB w cB = some cB') :
    ∃ schA cA', runSched ar KA schA cA = some cA' ∧ S.Rel cA' cB'.release := by
  by_cases hr : (cA.pos w).status = Status.running
  · exact S.bwd2_step_aux w _ cA cB cB' (Nat.le_refl _) h hr hB
  · have hrB : (cB.pos w).status ≠ Status.running := by rw [(h.2.2 w).1]; exact hr
    rw [stepWarp_not_running cB w hrB] at hB
    injection hB with hB
    subst hB
    exact ⟨[w], cA.release, by simp [runSched, stepWarp_not_running cA w hr], S.Rel_release h⟩

/-- if the step of B is possible, then the step of A is possible -/
theorem fwd_prog {cA cB : Config n} (h : S.Rel cA cB) (w : Fin n)
    (hB : stepWarp ar KB w cB ≠ none) : stepWarp ar KA w cA ≠ none := by
  by_cases hr : (cA.pos w).status = Status.running
  · have hstB : (cB.pos w).status = Status.running := by rw [(h.2.2 w).1]; exact hr
    have hRw := h.2.2 w
    simp only [PosRel, hr] at hRw
    rw [stepWarp_running cB w hstB, hRw.2.1] at hB
    have hBne : warpStep ar KB (S.f (cA.pos w).pc) (cB.block.view w) ≠ none := by
      intro hn; rw [hn] at hB; exact hB rfl
    have hA := S.prog _ _ _ hRw.2.2 hBne
    rw [stepWarp_running cA w hr]
    cases hws : warpStep ar KA (cA.pos w).pc (cA.block.view w) with
    | none => exact absurd hws hA
    | some r => simp
  · rw [stepWarp_not_running cA w hr]; simp


theorem Rel_start (b : Block n) : S.Rel (Config.start b) (Config.start b) := by
  refine ⟨rfl, rfl, fun w => ?_⟩
  simp only [PosRel, Config.start]
  exact ⟨trivial, S.f_zero.symm, S.init _⟩

end FSim

end Sim

/-! # Part 1c: from one block to the grid -/

section GridLift
variable {gx gy gz n : Nat} {ar : Arith}

theorem runGrid_append (ar : Arith) (K : List Instr) (s1 s2 : List (BlockId gx gy gz × Fin n))
    (c : GridConfig gx gy gz n) :
    runGrid ar K (s1 ++ s2) c = (runGrid ar K s1 c).bind (runGrid ar K s2) := by
  induction s1 generalizing c with
  | nil => rfl
  | cons kw rest ih =>
    obtain ⟨k, w⟩ := kw
    simp only [List.cons_append, runGrid]
    cases stepWarp ar K w (c.view k) with
    | none => rfl
    | some b => simp only [Option.bind_some]; exact ih _

/-- the configuration of a block with another global memory -/
def cfgGlobal (c : Config n) (gl : GlobalMem) : Config n :=
  { block := { c.block with global := gl }, pos := c.pos }

theorem cfgGlobal_self (c : Config n) : cfgGlobal c c.block.global = c := rfl

theorem cfgGlobal_twice (c : Config n) (g1 g2 : GlobalMem) :
    cfgGlobal (cfgGlobal c g1) g2 = cfgGlobal c g2 := rfl

theorem view_setBlock_self (c : GridConfig gx gy gz n) (k : BlockId gx gy gz) (b : Config n)
    (h : b.block.params = c.grid.params) : (c.setBlock k b).view k = b := by
  cases b with
  | mk blk pos =>
    cases blk with
    | mk warp async shared global params =>
      simp only at h
      simp [GridConfig.setBlock, GridConfig.view, Grid.update, Grid.view, h]

theorem view_setBlock_ne (c : GridConfig gx gy gz n) (k j : BlockId gx gy gz) (b : Config n)
    (h : j ≠ k) : (c.setBlock k b).view j = cfgGlobal (c.view j) b.block.global := by
  simp [GridConfig.setBlock, GridConfig.view, Grid.update, Grid.view, cfgGlobal, h]

theorem stepWarp_params {K : List Instr} {c c' : Config n} {w : Fin n}
    (h : stepWarp ar K w c = some c') : c'.block.params = c.block.params := by
  by_cases hr : (c.pos w).status = Status.running
  · rw [stepWarp_running c w hr] at h
    cases hws : warpStep ar K (c.pos w).pc (c.block.view w) with
    | none => rw [hws] at h; cases h
    | some r =>
      rw [hws] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h; rfl
  · rw [stepWarp_not_running c w hr] at h
    injection h with h; subst h; rfl

theorem setBlock_step_self {K : List Instr} (c : GridConfig gx gy gz n) (k : BlockId gx gy gz)
    {w : Fin n} {b : Config n} (h : stepWarp ar K w (c.view k) = some b) :
    (c.setBlock k b.release).view k = b.release :=
  view_setBlock_self c k b.release (by rw [release_block]; exact stepWarp_params h)

def allBlocks (gx gy gz : Nat) : List (BlockId gx gy gz) :=
  (List.finRange gx).flatMap fun x => (List.finRange gy).flatMap fun y =>
    (List.finRange gz).map fun z => (x, y, z)

theorem mem_allBlocks (k : BlockId gx gy gz) : k ∈ allBlocks gx gy gz := by
  obtain ⟨x, y, z⟩ := k
  simp [allBlocks, List.mem_flatMap, List.mem_map, List.mem_finRange]

/-- a run of one block is a run of the grid -/
theorem lift_run (K : List Instr) (k : BlockId gx gy gz) : ∀ (sch : List (Fin n))
    (c : GridConfig gx gy gz n) (b : Config n), runSched ar K sch (c.view k) = some b →
    ∃ c', runGrid ar K (sch.map fun w => (k, w)) c = some c' ∧ c'.view k = b ∧
      (∀ j, j ≠ k → c'.view j = cfgGlobal (c.view j) b.block.global) ∧
      c'.grid.global = b.block.global := by
  intro sch
  induction sch with
  | nil =>
    intro c b h
    injection h with h; subst h
    exact ⟨c, rfl, rfl, fun _ _ => rfl, rfl⟩
  | cons w rest ih =>
    intro c b h
    simp only [runSched] at h
    cases hs : stepWarp ar K w (c.view k) with
    | none => rw [hs] at h; cases h
    | some b1 =>
      rw [hs] at h
      simp only [Option.bind_some] at h
      have hv := setBlock_step_self c k hs
      obtain ⟨c', hrun, hvk, hvj, hgl⟩ := ih (c.setBlock k b1.release) b (by rw [hv]; exact h)
      refine ⟨c', ?_, hvk, fun j hj => ?_, hgl⟩
      · simp only [List.map_cons, runGrid, hs, Option.bind_some]; exact hrun
      · rw [hvj j hj, view_setBlock_ne _ _ _ _ hj]; rfl

/-- no schedule of the grid gives `none` -/
def GNonStuck (ar : Arith) (K : List Instr) (c : GridConfig gx gy gz n) : Prop :=
  ∀ sch, runGrid ar K sch c ≠ none

theorem GNonStuck.run {K : List Instr} {c c' : GridConfig gx gy gz n} (h : GNonStuck ar K c)
    (sch : List (BlockId gx gy gz × Fin n)) (hr : runGrid ar K sch c = some c') :
    GNonStuck ar K c' := by
  intro sch' hn
  apply h (sch ++ sch')
  rw [runGrid_append, hr]; exact hn

theorem lift_none (K : List Instr) (k : BlockId gx gy gz) : ∀ (sch : List (Fin n))
    (c : GridConfig gx gy gz n), runSched ar K sch (c.view k) = none →
    runGrid ar K (sch.map fun w => (k, w)) c = none := by
  intro sch
  induction sch with
  | nil => intro c h; cases h
  | cons w rest ih =>
    intro c h
    simp only [runSched] at h
    cases hs : stepWarp ar K w (c.view k) with
    | none => simp only [List.map_cons, runGrid, hs, Option.bind_none]
    | some b1 =>
      rw [hs] at h
      simp only [Option.bind_some] at h
      have hv := setBlock_step_self c k hs
      have := ih (c.setBlock k b1.release) (by rw [hv]; exact h)
      simp only [List.map_cons, runGrid, hs, Option.bind_some]; exact this

theorem GNonStuck.block {K : List Instr} {c : GridConfig gx gy gz n} (h : GNonStuck ar K c)
    (k : BlockId gx gy gz) : FSim.NonStuck ar K (c.view k) := by
  intro sch hn
  exact h _ (lift_none K k sch c hn)

theorem GNonStuck.of_terminates {K : List Instr} {g : Grid gx gy gz n}
    (h : gridTerminates ar K g) : GNonStuck ar K (GridConfig.start g) := by
  intro sch hn
  obtain ⟨more, c, hc, _⟩ := h sch
  rw [runGrid_append, hn] at hc
  cases hc

namespace TCert
variable {K : List Instr} (T : TCert ar K)

theorem J_global (c : Config n) (gl : GlobalMem) (h : T.J c) : T.J (cfgGlobal c gl) := by
  obtain ⟨⟨E, Z, hE⟩, h2⟩ := h
  exact ⟨⟨E, Z, fun w => T.WJ_stable E Z (c.pos w) (c.block.view w) c.block.shared gl (hE w)⟩, h2⟩

def GJ (c : GridConfig gx gy gz n) : Prop := ∀ k, T.J (c.view k)

theorem grid_step_J (c : GridConfig gx gy gz n) (h : T.GJ c) (k : BlockId gx gy gz) (w : Fin n) :
    ∃ b, stepWarp ar K w (c.view k) = some b ∧ T.GJ (c.setBlock k b.release) ∧
      (((c.view k).pos w).status = Status.running → T.M b.release < T.M (c.view k)) := by
  obtain ⟨b, hb, hJ, _, hlt⟩ := T.step_J (c.view k) (h k) w
  refine ⟨b, hb, fun j => ?_, hlt⟩
  by_cases hj : j = k
  · subst hj; rw [setBlock_step_self c j hb]; exact hJ
  · rw [view_setBlock_ne _ _ _ _ hj]; exact T.J_global _ _ (h j)

theorem grid_run_J (sched : List (BlockId gx gy gz × Fin n)) : ∀ (c : GridConfig gx gy gz n),
    T.GJ c → ∃ c', runGrid ar K sched c = some c' ∧ T.GJ c' := by
  induction sched with
  | nil => intro c h; exact ⟨c, rfl, h⟩
  | cons kw rest ih =>
    intro c h
    obtain ⟨k, w⟩ := kw
    obtain ⟨b, hb, hJ, _⟩ := T.grid_step_J c h k w
    obtain ⟨c2, h2, hJ2⟩ := ih _ hJ
    exact ⟨c2, by simp only [runGrid, hb, Option.bind_some]; exact h2, hJ2⟩

theorem grid_finish_block (k : BlockId gx gy gz) : ∀ (m : Nat) (c : GridConfig gx gy gz n),
    T.M (c.view k) ≤ m → T.GJ c →
    ∃ sched c', runGrid ar K sched c = some c' ∧ T.GJ c' ∧ (c'.view k).done ∧
      ∀ j, j ≠ k → c'.pos j = c.pos j := by
  intro m
  induction m with
  | zero =>
    intro c hm hJ
    rcases (hJ k).2 with ⟨w, hw⟩ | hd
    · obtain ⟨b, _, _, hlt⟩ := T.grid_step_J c hJ k w
      have := hlt hw; omega
    · exact ⟨[], c, rfl, hJ, hd, fun _ _ => rfl⟩
  | succ m ih =>
    intro c hm hJ
    rcases (hJ k).2 with ⟨w, hw⟩ | hd
    · obtain ⟨b, hb, hJ1, hlt⟩ := T.grid_step_J c hJ k w
      have hlt' := hlt hw
      obtain ⟨sched, c2, h2, hJ2, hd2, hpos⟩ := ih (c.setBlock k b.release)
        (by rw [setBlock_step_self c k hb]; omega) hJ1
      refine ⟨(k, w) :: sched, c2, by simp only [runGrid, hb, Option.bind_some]; exact h2, hJ2, hd2,
        fun j hj => ?_⟩
      rw [hpos j hj]; simp [GridConfig.setBlock, hj]
    · exact ⟨[], c, rfl, hJ, hd, fun _ _ => rfl⟩

theorem grid_finish_list : ∀ (L : List (BlockId gx gy gz)) (c : GridConfig gx gy gz n), T.GJ c →
    ∃ sched c', runGrid ar K sched c = some c' ∧ T.GJ c' ∧ (∀ k, k ∈ L → (c'.view k).done) ∧
      ∀ j, (c.view j).done → (c'.view j).done := by
  intro L
  induction L with
  | nil => intro c h; exact ⟨[], c, rfl, h, fun _ hk => (by cases hk), fun _ h => h⟩
  | cons k L ih =>
    intro c h
    obtain ⟨s1, c1, hr1, hJ1, hd1, hk1⟩ := ih c h
    obtain ⟨s2, c2, hr2, hJ2, hd2, hpos⟩ := T.grid_finish_block k _ c1 (Nat.le_refl _) hJ1
    have keep : ∀ j, (c1.view j).done → (c2.view j).done := by
      intro j hj
      by_cases hjk : j = k
      · subst hjk; exact hd2
      · intro w
        have : (c2.view j).pos w = (c1.view j).pos w := by
          show c2.pos j w = c1.pos j w
          rw [hpos j hjk]
        rw [this]; exact hj w
    refine ⟨s1 ++ s2, c2, by rw [runGrid_append, hr1]; exact hr2, hJ2, fun j hj => ?_,
      fun j hj => keep j (hk1 j hj)⟩
    rcases List.mem_cons.1 hj with rfl | hj'
    · exact hd2
    · exact keep j (hd1 j hj')

theorem start_GJ (g : Grid gx gy gz n) (hv : g.validStart) : T.GJ (GridConfig.start g) :=
  fun k => T.start_J (g.view k) (BitVec.ofNat 32 k.2.2.val) (fun w l => (hv k w l).2.2.2)

theorem grid_finish (c : GridConfig gx gy gz n) (h : T.GJ c) :
    ∃ sched c', runGrid ar K sched c = some c' ∧ T.GJ c' ∧ c'.done := by
  obtain ⟨s, c', hr, hJ, hd, _⟩ := T.grid_finish_list (allBlocks gx gy gz) c h
  exact ⟨s, c', hr, hJ, fun k w => hd k (mem_allBlocks k) w⟩

include T in
theorem grid_terminates (g : Grid gx gy gz n) (hv : g.validStart) : gridTerminates ar K g := by
  intro sched
  obtain ⟨c, hc, hJ⟩ := T.grid_run_J sched _ (T.start_GJ g hv)
  obtain ⟨more, c', hc', _, hd⟩ := T.grid_finish c hJ
  exact ⟨more, c', by rw [runGrid_append, hc]; exact hc', hd⟩

end TCert

namespace FSim
variable {KA KB : List Instr} (S : FSim ar KA KB)

theorem Rel_global {cA cB : Config n} (gl : GlobalMem) (h : S.Rel cA cB) :
    S.Rel (cfgGlobal cA gl) (cfgGlobal cB gl) := by
  obtain ⟨hs, _, hw⟩ := h
  refine ⟨hs, rfl, fun w => ?_⟩
  have key := S.PosRel_stable _ _ _ _ cA.block.shared gl (hw w)
  have e : (cfgGlobal cB gl).block.view w =
      { cB.block.view w with shared := cA.block.shared, global := gl } := by
    simp only [cfgGlobal, Block.view, hs]
  rw [e]; exact key

def GRel (cA cB : GridConfig gx gy gz n) : Prop :=
  cA.grid.global = cB.grid.global ∧ ∀ k, S.Rel (cA.view k) (cB.view k)

theorem grid_fwd_step {cA cB : GridConfig gx gy gz n} (h : S.GRel cA cB) (k : BlockId gx gy gz)
    (w : Fin n) {bA : Config n} (hstep : stepWarp ar KA w (cA.view k) = some bA) :
    S.GRel (cA.setBlock k bA.release) cB ∨
    ∃ bB, stepWarp ar KB w (cB.view k) = some bB ∧
      S.GRel (cA.setBlock k bA.release) (cB.setBlock k bB.release) := by
  have hvA := setBlock_step_self cA k hstep
  rcases S.fwd_step' (h.2 k) w hstep with hR | ⟨bB, hB, hR⟩
  · left
    have hg : bA.release.block.global = cB.grid.global := hR.2.1
    refine ⟨hg, fun j => ?_⟩
    by_cases hj : j = k
    · subst hj; rw [hvA]; exact hR
    · rw [view_setBlock_ne _ _ _ _ hj, hg]
      exact S.Rel_global cB.grid.global (h.2 j)
  · right
    have hvB := setBlock_step_self cB k hB
    have hg : bA.release.block.global = bB.release.block.global := hR.2.1
    refine ⟨bB, hB, hg, fun j => ?_⟩
    by_cases hj : j = k
    · subst hj; rw [hvA, hvB]; exact hR
    · rw [view_setBlock_ne _ _ _ _ hj, view_setBlock_ne _ _ _ _ hj, hg]
      exact S.Rel_global _ (h.2 j)

theorem grid_fwd_run (sched : List (BlockId gx gy gz × Fin n)) :
    ∀ (cA cB cA' : GridConfig gx gy gz n), S.GRel cA cB → runGrid ar KA sched cA = some cA' →
    ∃ schB cB', runGrid ar KB schB cB = some cB' ∧ S.GRel cA' cB' := by
  induction sched with
  | nil =>
    intro cA cB cA' h hrun
    injection hrun with hrun; subst hrun
    exact ⟨[], cB, rfl, h⟩
  | cons kw rest ih =>
    intro cA cB cA' h hrun
    obtain ⟨k, w⟩ := kw
    simp only [runGrid] at hrun
    cases hs : stepWarp ar KA w (cA.view k) with
    | none => rw [hs] at hrun; cases hrun
    | some bA =>
      rw [hs] at hrun
      simp only [Option.bind_some] at hrun
      rcases S.grid_fwd_step h k w hs with hR | ⟨bB, hB, hR⟩
      · exact ih _ _ _ hR hrun
      · obtain ⟨sch2, cB2, hB2, hR2⟩ := ih _ _ _ hR hrun
        exact ⟨(k, w) :: sch2, cB2, by simp only [runGrid, hB, Option.bind_some]; exact hB2, hR2⟩

theorem grid_bwd_step {cA cB : GridConfig gx gy gz n} (hns : GNonStuck ar KA cA)
    (h : S.GRel cA cB) (k : BlockId gx gy gz) (w : Fin n) :
    ∃ schA cA' bB, runGrid ar KA schA cA = some cA' ∧ stepWarp ar KB w (cB.view k) = some bB ∧
      S.GRel cA' (cB.setBlock k bB.release) := by
  obtain ⟨schA, bA, bB, hA, hB, hR⟩ := S.bwd_step (h.2 k) (hns.block k) w
  obtain ⟨cA', hrun, hvk, hvj, hgl⟩ := lift_run KA k schA cA bA hA
  have hvB := setBlock_step_self cB k hB
  have hg : bA.block.global = bB.release.block.global := hR.2.1
  refine ⟨_, cA', bB, hrun, hB, hgl.trans hg, fun j => ?_⟩
  by_cases hj : j = k
  · subst hj; rw [hvk, hvB]; exact hR
  · rw [hvj j hj, view_setBlock_ne _ _ _ _ hj, hg]
    exact S.Rel_global _ (h.2 j)

/-- if A cannot get stuck, then each schedule of B is matched by a schedule of A -/
theorem grid_bwd_run (sched : List (BlockId gx gy gz × Fin n)) :
    ∀ (cA cB : GridConfig gx gy gz n), GNonStuck ar KA cA → S.GRel cA cB →
    ∃ schA cA' cB', runGrid ar KA schA cA = some cA' ∧ runGrid ar KB sched cB = some cB' ∧
      S.GRel cA' cB' := by
  induction sched with
  | nil => intro cA cB _ h; exact ⟨[], cA, cB, rfl, rfl, h⟩
  | cons kw rest ih =>
    intro cA cB hns h
    obtain ⟨k, w⟩ := kw
    obtain ⟨sch1, cA1, bB, hA1, hB1, hR1⟩ := S.grid_bwd_step hns h k w
    obtain ⟨sch2, cA2, cB2, hA2, hB2, hR2⟩ := ih cA1 _ (hns.run sch1 hA1) hR1
    exact ⟨sch1 ++ sch2, cA2, cB2, by rw [runGrid_append, hA1]; exact hA2,
      by simp only [runGrid, hB1, Option.bind_some]; exact hB2, hR2⟩

theorem grid_bwd2_step {cA cB : GridConfig gx gy gz n} (h : S.GRel cA cB) (k : BlockId gx gy gz)
    (w : Fin n) {bB : Config n} (hB : stepWarp ar KB w (cB.view k) = some bB) :
    ∃ schA cA', runGrid ar KA schA cA = some cA' ∧ S.GRel cA' (cB.setBlock k bB.release) := by
  obtain ⟨schA, bA, hA, hR⟩ := S.bwd2_step (h.2 k) w hB
  obtain ⟨cA', hrun, hvk, hvj, hgl⟩ := lift_run KA k schA cA bA hA
  have hvB := setBlock_step_self cB k hB
  have hg : bA.block.global = bB.release.block.global := hR.2.1
  refine ⟨_, cA', hrun, hgl.trans hg, fun j => ?_⟩
  by_cases hj : j = k
  · subst hj; rw [hvk, hvB]; exact hR
  · rw [hvj j hj, view_setBlock_ne _ _ _ _ hj, hg]
    exact S.Rel_global _ (h.2 j)

/-- each run of B is matched by a run of A (no hypothesis on A) -/
theorem grid_bwd2_run (sched : List (BlockId gx gy gz × Fin n)) :
    ∀ (cA cB cB' : GridConfig gx gy gz n), S.GRel cA cB → runGrid ar KB sched cB = some cB' →
    ∃ schA cA', runGrid ar KA schA cA = some cA' ∧ S.GRel cA' cB' := by
  induction sched with
  | nil =>
    intro cA cB cB' h hrun
    injection hrun with hrun; subst hrun
    exact ⟨[], cA, rfl, h⟩
  | cons kw rest ih =>
    intro cA cB cB' h hrun
    obtain ⟨k, w⟩ := kw
    simp only [runGrid] at hrun
    cases hs : stepWarp ar KB w (cB.view k) with
    | none => rw [hs] at hrun; cases hrun
    | some bB =>
      rw [hs] at hrun
      simp only [Option.bind_some] at hrun
      obtain ⟨sch1, cA1, hA1, hR1⟩ := S.grid_bwd2_step h k w hs
      obtain ⟨sch2, cA2, hA2, hR2⟩ := ih cA1 _ _ hR1 hrun
      exact ⟨sch1 ++ sch2, cA2, by rw [runGrid_append, hA1]; exact hA2, hR2⟩

/-- if B cannot get stuck, then each schedule of A runs, and is matched by a schedule of B -/
theorem grid_fwd_safe (sched : List (BlockId gx gy gz × Fin n)) :
    ∀ (cA cB : GridConfig gx gy gz n), S.GRel cA cB → GNonStuck ar KB cB →
    ∃ cA' schB cB', runGrid ar KA sched cA = some cA' ∧ runGrid ar KB schB cB = some cB' ∧
      S.GRel cA' cB' := by
  induction sched with
  | nil => intro cA cB h _; exact ⟨cA, [], cB, rfl, rfl, h⟩
  | cons kw rest ih =>
    intro cA cB h hns
    obtain ⟨k, w⟩ := kw
    have hBne : stepWarp ar KB w (cB.view k) ≠ none := by
      intro hn
      exact hns [(k, w)] (by simp only [runGrid, hn, Option.bind_none])
    cases hs : stepWarp ar KA w (cA.view k) with
    | none => exact absurd hs (S.fwd_prog (h.2 k) w hBne)
    | some bA =>
      rcases S.grid_fwd_step h k w hs with hR | ⟨bB, hB, hR⟩
      · obtain ⟨cA2, sch2, cB2, hA2, hB2, hR2⟩ := ih _ _ hR hns
        exact ⟨cA2, sch2, cB2, by simp only [runGrid, hs, Option.bind_some]; exact hA2, hB2, hR2⟩
      · have hrunB : runGrid ar KB [(k, w)] cB = some (cB.setBlock k bB.release) := by
          simp only [runGrid, hB, Option.bind_some]
        obtain ⟨cA2, sch2, cB2, hA2, hB2, hR2⟩ := ih _ _ hR (hns.run _ hrunB)
        exact ⟨cA2, (k, w) :: sch2, cB2, by simp only [runGrid, hs, Option.bind_some]; exact hA2,
          by simp only [runGrid, hB, Option.bind_some]; exact hB2, hR2⟩

theorem GRel_start (g : Grid gx gy gz n) : S.GRel (GridConfig.start g) (GridConfig.start g) :=
  ⟨rfl, fun k => S.Rel_start (g.view k)⟩

theorem GRel_done {cA cB : GridConfig gx gy gz n} (h : S.GRel cA cB) : cA.done ↔ cB.done := by
  constructor
  · intro hd k w
    have := (h.2 k).2.2 w
    exact this.1.trans (hd k w)
  · intro hd k w
    have := (h.2 k).2.2 w
    exact this.1.symm.trans (hd k w)

include S in
theorem grid_terminates_iff (g : Grid gx gy gz n) :
    gridTerminates ar KA g ↔ gridTerminates ar KB g := by
  constructor
  · intro hA sched
    obtain ⟨schA, cA, cB, hrA, hrB, hR⟩ :=
      S.grid_bwd_run sched _ _ (GNonStuck.of_terminates hA) (S.GRel_start g)
    obtain ⟨more, cA', hc, hd⟩ := hA schA
    rw [runGrid_append, hrA] at hc
    obtain ⟨schB, cB', hrB', hR'⟩ := S.grid_fwd_run more _ _ _ hR hc
    exact ⟨schB, cB', by rw [runGrid_append, hrB]; exact hrB', (S.GRel_done hR').1 hd⟩
  · intro hB sched
    obtain ⟨cA, schB, cB, hrA, hrB, hR⟩ :=
      S.grid_fwd_safe sched _ _ (S.GRel_start g) (GNonStuck.of_terminates hB)
    obtain ⟨more, cB', hc, hd⟩ := hB schB
    rw [runGrid_append, hrB] at hc
    obtain ⟨schA, cA', hrA', hR'⟩ := S.grid_bwd2_run more _ _ _ hR hc
    exact ⟨schA, cA', by rw [runGrid_append, hrA]; exact hrA', (S.GRel_done hR').2 hd⟩

include S in
theorem grid_output_iff (g : Grid gx gy gz n) (out : GlobalMem) :
    gridOutput ar KA g out ↔ gridOutput ar KB g out := by
  constructor
  · rintro ⟨final, ⟨sched, c, hrun, hd, hc⟩, hout⟩
    obtain ⟨schB, cB, hrB, hR⟩ := S.grid_fwd_run sched _ _ _ (S.GRel_start g) hrun
    exact ⟨cB.grid, ⟨schB, cB, hrB, (S.GRel_done hR).1 hd, rfl⟩, by rw [← hR.1, hc]; exact hout⟩
  · rintro ⟨final, ⟨sched, c, hrun, hd, hc⟩, hout⟩
    obtain ⟨schA, cA, hrA, hR⟩ := S.grid_bwd2_run sched _ _ _ (S.GRel_start g) hrun
    exact ⟨cA.grid, ⟨schA, cA, hrA, (S.GRel_done hR).2 hd, rfl⟩, by rw [hR.1, hc]; exact hout⟩

include S in
theorem grid_equiv (g : Grid gx gy gz n) :
    (gridTerminates ar KA g ↔ gridTerminates ar KB g) ∧
    ∀ out, gridOutput ar KA g out ↔ gridOutput ar KB g out :=
  ⟨S.grid_terminates_iff g, S.grid_output_iff g⟩

end FSim

end GridLift

--- AGENT
