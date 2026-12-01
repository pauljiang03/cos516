import Agent.Moe2.Spec
import Agent.Moe2.KernelB

--- AGENT
set_option autoImplicit false
set_option maxRecDepth 100000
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

theorem stepActive_params (ar : Arith) (i : Instr) : ∀ (act : Fin 32 → Bool) (s : State),
    (stepActive ar act i s).params = s.params := by
  induction i with
  | guard p i ih => intro act s; simp only [stepActive]; exact ih _ _
  | guard_not p i ih => intro act s; simp only [stepActive]; exact ih _ _
  | _ => intro act s; rfl


/-- registers that an instruction can write -/
def Instr.wr32 (r : Reg32) : Instr → Bool
  | mov_b32 d _ | mov_u32 d _ | mov_b32_pack d _ | mov_b32_global_smem d
  | add_s32 d _ _ | sub_s32 d _ _ | mul_lo_s32 d _ _ | mad_lo_s32 d _ _ _
  | div_s32 d _ _ | rem_s32 d _ _ | min_s32 d _ _
  | and_b32 d _ _ | or_b32 d _ _ | xor_b32 d _ _ | shl_b32 d _ _ | shr_s32 d _ _ | shr_u32 d _ _
  | bfe_u32 d _ _ _ | bfe_s32 d _ _ _ | add_f32 d _ _ | ld_param_b32 d _ | selp_b32 d _ _ _
  | ld_global_b32 d _ | mul_f32 d _ _ | cvt_f32_f16 d _ | cvt_rn_f16x2_f32 d _ _ => r == d
  | mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops =>
      r == ops.d[0] || r == ops.d[1] || r == ops.d[2] || r == ops.d[3]
  | ld_shared_v4_b32 dst _ | ldmatrix_sync_aligned_m8n8_x4_shared_b16 dst _
  | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 dst _ =>
      r == dst[0] || r == dst[1] || r == dst[2] || r == dst[3]
  | ld_shared_v2_b32 dst _ => r == dst[0] || r == dst[1]
  | atom_global_gpu_acq_rel_add_noftz_f16x2 _ _ _ | mul_hi_s32 _ _ _
  | sub_f32 _ _ _ | max_f32 _ _ _ | div_full_f32 _ _ _ | fma_rn_f32 _ _ _ _
  | ex2_approx_ftz_f32 _ _
  | ld_global_v4_b32 _ _ | st_shared_b32 _ _
  | shfl_sync_bfly_b32 _ _ _ _ _
  | bra_uni _ => true
  | guard _ i | guard_not _ i => i.wr32 r
  | _ => false

def Instr.wr16 (r : Reg16) : Instr → Bool
  | mov_u16 d _ | mov_b16 d _ | cvt_rn_f16_f32 d _ | ld_global_b16 d _ => r == d
  | mov_b32_unpack dst _ => r == dst[0] || r == dst[1]
  | atom_global_gpu_acq_rel_add_noftz_f16x2 _ _ _ | mul_hi_s32 _ _ _
  | sub_f32 _ _ _ | max_f32 _ _ _ | div_full_f32 _ _ _ | fma_rn_f32 _ _ _ _
  | ex2_approx_ftz_f32 _ _
  | ld_global_v4_b32 _ _ | st_shared_b32 _ _
  | shfl_sync_bfly_b32 _ _ _ _ _
  | bra_uni _ => true
  | guard _ i | guard_not _ i => i.wr16 r
  | _ => false

def Instr.wrP (p : PredReg) : Instr → Bool
  | setp_lt_s32 d _ _ | setp_gt_s32 d _ _ | setp_ne_b32 d _ _ | and_pred d _ _
  | setp_eq_b32 d _ _ => p == d
  | atom_global_gpu_acq_rel_add_noftz_f16x2 _ _ _ | mul_hi_s32 _ _ _
  | sub_f32 _ _ _ | max_f32 _ _ _ | div_full_f32 _ _ _ | fma_rn_f32 _ _ _ _
  | ex2_approx_ftz_f32 _ _
  | ld_global_v4_b32 _ _ | st_shared_b32 _ _
  | shfl_sync_bfly_b32 _ _ _ _ _
  | bra_uni _ => true
  | guard _ i | guard_not _ i => i.wrP p
  | _ => false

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
    (∀ p, i.wrP p = false → ((stepActive ar act i s).warp l).pred p = (s.warp l).pred p) := by
  induction i with
  | guard p i ih => intro act s l; simp only [stepActive, Instr.wr32, Instr.wr16, Instr.wrP]; exact ih _ _ _
  | guard_not p i ih => intro act s l; simp only [stepActive, Instr.wr32, Instr.wr16, Instr.wrP]; exact ih _ _ _
  | mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops =>
    intro act s l
    simp only [stepActive, onActive, stepMma, Instr.wr32, Instr.wr16, Instr.wrP]
    refine ⟨?_, ?_, ?_⟩
    · intro r hr; split
      · simp only [finIdxOf_none ops.d r hr]
      · rfl
    · intro r _; split <;> rfl
    · intro r _; split <;> rfl
  | _ =>
    intro act s l
    simp only [stepActive, onActive, stepLdmatrix, Instr.wr32, Instr.wr16, Instr.wrP]
    refine ⟨?_, ?_, ?_⟩ <;> intro r hr <;> (try split) <;>
      simp_all [Bool.or_eq_false_iff]

/-! ## async groups -/

def Instr.noCommit : Instr → Bool
  | cp_async_commit_group => false
  | guard _ i | guard_not _ i => i.noCommit
  | _ => true

theorem groups_le (ar : Arith) (i : Instr) : ∀ (act : Fin 32 → Bool) (s : State) (l : Fin 32),
    i.noCommit = true →
    ((stepActive ar act i s).async l).groups.length ≤ (s.async l).groups.length := by
  induction i with
  | guard p i ih => intro act s l h; simp only [stepActive]; exact ih _ _ _ h
  | guard_not p i ih => intro act s l h; simp only [stepActive]; exact ih _ _ _ h
  | cp_async_commit_group => intro act s l h; simp [Instr.noCommit] at h
  | cp_async_cg_shared_global dst src sz =>
    intro act s l _; simp only [stepActive, onActive]; split
    · simp [AsyncState.add]
    · exact Nat.le_refl _
  | cp_async_wait_group n =>
    intro act s l _; simp only [stepActive, onActive]; split
    · simp only [AsyncState.wait, List.length_drop]; omega
    · exact Nat.le_refl _
  | _ => intro act s l _; exact Nat.le_refl _

theorem wait_le (ar : Arith) (n : Nat) (s : State) (l : Fin 32) :
    ((step ar (cp_async_wait_group n) s).async l).groups.length ≤ n := by
  simp only [step, stepActive, onActive, AsyncState.wait, List.length_drop, ite_true]; omega

theorem foldl_const {α β : Type} (l : List β) (x : α) : l.foldl (fun m _ => m) x = x := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simpa using ih

theorem wait_noop (ar : Arith) (n : Nat) (s : State)
    (h : ∀ l, (s.async l).groups.length ≤ n) : step ar (cp_async_wait_group n) s = s := by
  have hd : ∀ l, (s.async l).done n = [] := by
    intro l; simp [AsyncState.done, Nat.sub_eq_zero_of_le (h l)]
  have hw : ∀ l, (s.async l).wait n = s.async l := by
    intro l; simp [AsyncState.wait, Nat.sub_eq_zero_of_le (h l)]
  cases s with
  | mk warp shared global async params =>
    simp only [step, stepActive] at *
    have e1 : (onActive (fun _ => true) (fun _ => ([] : List AsyncCopy))
        fun lane => (async lane).done n) = fun _ => [] := by
      funext l; simp [onActive, hd]
    have e2 : (onActive (fun _ => true) async fun lane => (async lane).wait n) = async := by
      funext l; simp [onActive, hw]
    rw [e1, e2]; simp [writeCopies, foldl_const]

/-! ## control -/

def Instr.unguarded (i : Instr) : Bool :=
  match i with
  | guard _ _ | guard_not _ _ => false
  | _ => true

theorem lanes_unguarded (i : Instr) (w : WarpState) (act : Fin 32 → Bool)
    (h : i.unguarded = true) : i.lanes w act = act := by
  cases i <;> first | rfl | simp [Instr.unguarded] at h

def Instr.plain (i : Instr) : Bool :=
  match i.core with
  | bra _ | bra_uni _ | ret | bar_sync _ | shfl_sync_bfly_b32 _ _ _ _ _ => false
  | mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 _
  | ldmatrix_sync_aligned_m8n8_x4_shared_b16 _ _
  | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 _ _ => i.unguarded
  | _ => true

def Instr.isBar (i : Instr) : Bool :=
  match i.core with
  | bar_sync _ => true
  | _ => false

theorem control_plain (i : Instr) (w : WarpState) (h : i.plain = true) :
    i.control w = some Control.next := by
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

theorem agree_true : agree (fun _ => true) = some true := by decide
theorem agree_false : agree (fun _ => false) = some false := by decide

theorem control_guard_bra (p : PredReg) (t : Label) (w : WarpState) (b : Bool)
    (h : ∀ l, (w l).pred p = b) :
    (guard p (bra t)).control w = some (if b then Control.jump t else Control.next) := by
  simp only [Instr.control, Instr.core, Instr.lanes, h, Bool.true_and]
  cases b
  · rw [agree_false]; rfl
  · rw [agree_true]; rfl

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

/-- certificate that a kernel terminates on any block -/
structure TCert (ar : Arith) (K : List Instr) where
  inv : Nat → State → Prop
  epoch : Nat → State → Nat
  mu : Nat → State → Nat
  inv_stable : ∀ a s sh gl, inv a s → inv a { s with shared := sh, global := gl }
  epoch_stable : ∀ a s sh gl, epoch a { s with shared := sh, global := gl } = epoch a s
  mu_stable : ∀ a s sh gl, mu a { s with shared := sh, global := gl } = mu a s
  ok : State → Prop
  init : ∀ s, ok s → inv 0 s
  epoch_init : ∀ s, epoch 0 s = 0
  step : ∀ a s, inv a s → ∃ p s', warpStep ar K a s = some (p, s') ∧
      match p.status with
      | Status.running => inv p.pc s' ∧ epoch p.pc s' = epoch a s ∧ mu p.pc s' < mu a s
      | Status.waiting => inv (a + 1) s ∧ epoch (a + 1) s = epoch a s + 1 ∧ mu (a + 1) s < mu a s
      | Status.done => 0 < mu a s
  align : ∀ a s a' s', inv a s → inv a' s' → s.params = s'.params →
      atSync K a s.warp → atSync K a' s'.warp → epoch a s = epoch a' s' → a = a'

namespace TCert
variable (T : TCert ar K)

def WJ (E : Nat) (p : Pos) (s : State) : Prop :=
  match p.status with
  | Status.running => T.inv p.pc s ∧ T.epoch p.pc s = E
  | Status.waiting => T.inv p.pc s ∧ T.epoch p.pc s = E ∧ atSync K p.pc s.warp
  | Status.done => True

def wm (p : Pos) (s : State) : Nat :=
  match p.status with
  | Status.running => T.mu p.pc s
  | Status.waiting => T.mu (p.pc + 1) s
  | Status.done => 0

def M (c : Config n) : Nat :=
  ((List.finRange n).map fun w => T.wm (c.pos w) (c.block.view w)).sum

def J (c : Config n) : Prop :=
  (∃ E, ∀ w, T.WJ E (c.pos w) (c.block.view w)) ∧
  ((∃ w, (c.pos w).status = Status.running) ∨ ∀ w, (c.pos w).status = Status.done)

theorem WJ_stable (E : Nat) (p : Pos) (s : State) (sh : SharedMem) (gl : GlobalMem)
    (h : T.WJ E p s) : T.WJ E p { s with shared := sh, global := gl } := by
  unfold WJ at *
  cases hst : p.status with
  | running =>
    simp only [hst] at h ⊢
    exact ⟨T.inv_stable _ _ _ _ h.1, by rw [T.epoch_stable]; exact h.2⟩
  | waiting =>
    simp only [hst] at h ⊢
    exact ⟨T.inv_stable _ _ _ _ h.1, by rw [T.epoch_stable]; exact h.2.1, h.2.2⟩
  | done => trivial

theorem wm_stable (p : Pos) (s : State) (sh : SharedMem) (gl : GlobalMem) :
    T.wm p { s with shared := sh, global := gl } = T.wm p s := by
  unfold wm
  cases p.status <;> simp only [T.mu_stable]

theorem release_J (c : Config n) (h : ∃ E, ∀ w, T.WJ E (c.pos w) (c.block.view w)) :
    T.J c.release ∧ T.M c.release = T.M c := by
  obtain ⟨E, hE⟩ := h
  by_cases hb : c.atBarrier = true
  · obtain ⟨⟨w0, hw0⟩, hnr, _⟩ := (atBarrier_iff c).1 hb
    have hpos := release_pos_of c hb
    have hblk := release_block c
    have key : ∀ w, T.WJ (E + 1) (c.release.pos w) (c.block.view w) ∧
        T.wm (c.release.pos w) (c.block.view w) = T.wm (c.pos w) (c.block.view w) := by
      intro w
      rw [hpos w]
      cases hst : (c.pos w).status with
      | running => exact absurd hst (hnr w)
      | waiting =>
        have h := hE w
        simp only [WJ, hst] at h
        obtain ⟨hinv, hep, i, hk, hc⟩ := h
        obtain ⟨p, s', hstep, hm⟩ := T.step _ _ hinv
        rw [warpStep_sync hk hc] at hstep
        injection hstep with hstep
        injection hstep with hp hs
        subst hp
        simp only at hm
        refine ⟨?_, ?_⟩
        · simp only [WJ, ite_true]
          exact ⟨hm.1, by rw [hm.2.1, hep]⟩
        · simp only [wm, ite_true, hst]
      | done => simp [WJ, wm, hst]
    refine ⟨⟨⟨E + 1, fun w => by rw [hblk]; exact (key w).1⟩,
      Or.inl ⟨w0, by rw [hpos w0]; simp [hw0]⟩⟩, ?_⟩
    unfold M; rw [hblk]; congr 1
    apply List.map_congr_left; intro w _; exact (key w).2
  · have hb' : c.atBarrier = false := by simpa using hb
    rw [release_of_not c hb']
    refine ⟨⟨⟨E, hE⟩, ?_⟩, rfl⟩
    by_cases hr : ∃ w, (c.pos w).status = Status.running
    · exact Or.inl hr
    · by_cases hw : ∃ w, (c.pos w).status = Status.waiting
      · exfalso
        have hbt : c.atBarrier = true := by
          refine (atBarrier_iff c).2 ⟨hw, fun w h => hr ⟨w, h⟩, ?_⟩
          intro v w hv hw'
          have h1 := hE v; have h2 := hE w
          simp only [WJ, hv] at h1; simp only [WJ, hw'] at h2
          exact T.align _ _ _ _ h1.1 h2.1 rfl h1.2.2 h2.2.2 (h1.2.1.trans h2.2.1.symm)
        rw [hbt] at hb'; cases hb'
      · right; intro w
        cases hst : (c.pos w).status with
        | running => exact absurd ⟨w, hst⟩ hr
        | waiting => exact absurd ⟨w, hst⟩ hw
        | done => rfl

theorem step_J (c : Config n) (hJ : T.J c) (w : Fin n) :
    ∃ c', stepWarp ar K w c = some c' ∧ T.J c'.release ∧ T.M c'.release ≤ T.M c ∧
      ((c.pos w).status = Status.running → T.M c'.release < T.M c) := by
  obtain ⟨⟨E, hE⟩, _⟩ := hJ
  by_cases hr : (c.pos w).status = Status.running
  · have hw := hE w
    simp only [WJ, hr] at hw
    obtain ⟨p, s', hstep, hm⟩ := T.step _ _ hw.1
    have hpar : s'.params = c.block.params := warpStep_params hstep
    refine ⟨c.setWarp w p s', by rw [stepWarp_running c w hr, hstep]; rfl, ?_⟩
    have hself : T.WJ E p s' ∧ T.wm p s' < T.wm (c.pos w) (c.block.view w) := by
      have e0 : T.wm (c.pos w) (c.block.view w) = T.mu (c.pos w).pc (c.block.view w) := by
        simp only [wm, hr]
      rw [e0]
      cases hst : p.status with
      | running =>
        simp only [hst] at hm
        simp only [WJ, wm, hst]
        exact ⟨⟨hm.1, hm.2.1.trans hw.2⟩, hm.2.2⟩
      | waiting =>
        simp only [hst] at hm
        obtain ⟨hpc, hs, hsy⟩ := warpStep_waiting hstep hst
        subst hs
        simp only [WJ, wm, hst, hpc]
        exact ⟨⟨hw.1, hw.2, hsy⟩, hm.2.2⟩
      | done =>
        simp only [hst] at hm
        simp only [WJ, wm, hst]
        exact ⟨trivial, hm⟩
    have hall : ∀ v, T.WJ E ((c.setWarp w p s').pos v) ((c.setWarp w p s').block.view v) ∧
        T.wm ((c.setWarp w p s').pos v) ((c.setWarp w p s').block.view v) ≤
          T.wm (c.pos v) (c.block.view v) := by
      intro v
      by_cases hv : v = w
      · subst hv
        rw [pos_setWarp_self, view_setWarp_self c v p s' hpar]
        exact ⟨hself.1, Nat.le_of_lt hself.2⟩
      · rw [pos_setWarp_ne c w v p s' hv, view_setWarp_ne c w v p s' hv]
        exact ⟨T.WJ_stable _ _ _ _ _ (hE v), Nat.le_of_eq (T.wm_stable _ _ _ _)⟩
    obtain ⟨hJ', hM⟩ := T.release_J (c.setWarp w p s') ⟨E, fun v => (hall v).1⟩
    have hlt : T.M (c.setWarp w p s') < T.M c := by
      unfold M
      apply sum_map_lt _ _ _ (fun v _ => (hall v).2) w (List.mem_finRange w)
      rw [pos_setWarp_self, view_setWarp_self c w p s' hpar]
      exact hself.2
    exact ⟨hJ', by rw [hM]; exact Nat.le_of_lt hlt, fun _ => by rw [hM]; exact hlt⟩
  · obtain ⟨hJ', hM⟩ := T.release_J c ⟨E, hE⟩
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

theorem finish_J : ∀ (m : Nat) (c : Config n), T.M c ≤ m → T.J c →
    ∃ sched c', runSched ar K sched c = some c' ∧ c'.done := by
  intro m
  induction m with
  | zero =>
    intro c hm hJ
    rcases hJ.2 with ⟨w, hw⟩ | hd
    · obtain ⟨c1, _, _, _, hlt⟩ := T.step_J c hJ w
      have := hlt hw; omega
    · exact ⟨[], c, rfl, hd⟩
  | succ m ih =>
    intro c hm hJ
    rcases hJ.2 with ⟨w, hw⟩ | hd
    · obtain ⟨c1, h1, hJ1, _, hlt⟩ := T.step_J c hJ w
      have hlt' := hlt hw
      obtain ⟨sched, c2, h2, hd2⟩ := ih c1.release (by omega) hJ1
      exact ⟨w :: sched, c2, by simp only [runSched, h1, Option.bind_some]; exact h2, hd2⟩
    · exact ⟨[], c, rfl, hd⟩

theorem start_J (b : Block n) (hok : ∀ w, T.ok (b.view w)) : T.J (Config.start b) := by
  refine ⟨⟨0, fun w => ?_⟩, ?_⟩
  · simp only [WJ, Config.start]
    exact ⟨T.init _ (hok w), T.epoch_init _⟩
  · by_cases h : ∃ w : Fin n, ((Config.start b).pos w).status = Status.running
    · exact Or.inl h
    · right; intro w; exact absurd ⟨w, rfl⟩ h



end TCert

/-! ## the grid: many blocks, one global memory -/

def Config.withGlobal (c : Config n) (gl : GlobalMem) : Config n :=
  { c with block := { c.block with global := gl } }

variable {gx gy gz : Nat}

theorem runGrid_append (ar : Arith) (K : List Instr) (s1 s2 : List (BlockId gx gy gz × Fin n))
    (c : GridConfig gx gy gz n) :
    runGrid ar K (s1 ++ s2) c = (runGrid ar K s1 c).bind (runGrid ar K s2) := by
  induction s1 generalizing c with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨k, w⟩ := x
    simp only [List.cons_append, runGrid]
    cases stepWarp ar K w (c.view k) with
    | none => rfl
    | some c' => simp only [Option.bind_some]; exact ih _

theorem view_setBlock_self (c : GridConfig gx gy gz n) (k : BlockId gx gy gz) (b : Config n)
    (h : b.block.params = c.grid.params) : (c.setBlock k b).view k = b := by
  cases b with
  | mk blk pos =>
    cases blk with
    | mk warp async shared global params =>
      simp only at h
      simp [GridConfig.setBlock, GridConfig.view, Grid.update, Grid.view, h]

theorem view_setBlock_ne (c : GridConfig gx gy gz n) (k j : BlockId gx gy gz) (b : Config n)
    (h : j ≠ k) : (c.setBlock k b).view j = (c.view j).withGlobal b.block.global := by
  simp [GridConfig.setBlock, GridConfig.view, Grid.update, Grid.view, Config.withGlobal, h]

theorem pos_setBlock_ne (c : GridConfig gx gy gz n) (k j : BlockId gx gy gz) (b : Config n)
    (h : j ≠ k) : (c.setBlock k b).pos j = c.pos j := by
  simp [GridConfig.setBlock, h]

theorem setBlock_view (c : GridConfig gx gy gz n) (k : BlockId gx gy gz) :
    c.setBlock k (c.view k) = c := by
  cases c with
  | mk grid pos =>
    cases grid with
    | mk warp async shared global params =>
      simp only [GridConfig.setBlock, GridConfig.view, Grid.update, Grid.view]
      congr 1
      · congr 1
        · funext j; split
          · next e => rw [e]
          · rfl
        · funext j; split
          · next e => rw [e]
          · rfl
        · funext j; split
          · next e => rw [e]
          · rfl
      · funext j; split
        · next e => rw [e]
        · rfl

theorem stepWarp_params {c c' : Config n} {w : Fin n} (h : stepWarp ar K w c = some c') :
    c'.block.params = c.block.params := by
  by_cases hr : (c.pos w).status = Status.running
  · rw [stepWarp_running c w hr] at h
    cases hws : warpStep ar K (c.pos w).pc (c.block.view w) with
    | none => rw [hws] at h; cases h
    | some r =>
      rw [hws] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h; rfl
  · rw [stepWarp_not_running c w hr] at h
    injection h with h
    subst h; rfl

theorem step_release_params {c : GridConfig gx gy gz n} {k : BlockId gx gy gz} {w : Fin n}
    {b : Config n} (h : stepWarp ar K w (c.view k) = some b) :
    b.release.block.params = c.grid.params := by
  rw [release_block, stepWarp_params h]; rfl

def allBlocks (gx gy gz : Nat) : List (BlockId gx gy gz) :=
  (List.finRange gx).flatMap fun x => (List.finRange gy).flatMap fun y =>
    (List.finRange gz).map fun z => (x, y, z)

theorem mem_allBlocks (k : BlockId gx gy gz) : k ∈ allBlocks gx gy gz := by
  obtain ⟨x, y, z⟩ := k
  simp [allBlocks, List.mem_flatMap, List.mem_map, List.mem_finRange]

namespace TCert
variable (T : TCert ar K)

theorem J_global (c : Config n) (gl : GlobalMem) (h : T.J c) : T.J (c.withGlobal gl) := by
  obtain ⟨⟨E, hE⟩, h2⟩ := h
  exact ⟨⟨E, fun w => T.WJ_stable E (c.pos w) (c.block.view w) c.block.shared gl (hE w)⟩, h2⟩

theorem M_global (c : Config n) (gl : GlobalMem) : T.M (c.withGlobal gl) = T.M c := by
  unfold M
  congr 1
  apply List.map_congr_left
  intro w _
  exact T.wm_stable (c.pos w) (c.block.view w) c.block.shared gl

def GJ (c : GridConfig gx gy gz n) : Prop := ∀ k, T.J (c.view k)

theorem gstep (c : GridConfig gx gy gz n) (h : T.GJ c) (k : BlockId gx gy gz) (w : Fin n) :
    ∃ b, stepWarp ar K w (c.view k) = some b ∧ T.GJ (c.setBlock k b.release) ∧
      T.M ((c.setBlock k b.release).view k) ≤ T.M (c.view k) ∧
      ((c.pos k w).status = Status.running →
        T.M ((c.setBlock k b.release).view k) < T.M (c.view k)) := by
  obtain ⟨b, hb, hJ, hle, hlt⟩ := T.step_J (c.view k) (h k) w
  have hv := view_setBlock_self c k b.release (step_release_params hb)
  refine ⟨b, hb, fun j => ?_, by rw [hv]; exact hle, fun hr => by rw [hv]; exact hlt hr⟩
  by_cases hj : j = k
  · subst hj; rw [hv]; exact hJ
  · rw [view_setBlock_ne c k j _ hj]; exact T.J_global _ _ (h j)

theorem run_GJ (sched : List (BlockId gx gy gz × Fin n)) : ∀ c : GridConfig gx gy gz n, T.GJ c →
    ∃ c', runGrid ar K sched c = some c' ∧ T.GJ c' := by
  induction sched with
  | nil => intro c h; exact ⟨c, rfl, h⟩
  | cons x rest ih =>
    intro c h
    obtain ⟨k, w⟩ := x
    obtain ⟨b, hb, hJ, _⟩ := T.gstep c h k w
    obtain ⟨c2, h2, hJ2⟩ := ih _ hJ
    exact ⟨c2, by simp only [runGrid, hb, Option.bind_some]; exact h2, hJ2⟩

theorem finish_block (k : BlockId gx gy gz) : ∀ (m : Nat) (c : GridConfig gx gy gz n),
    T.M (c.view k) ≤ m → T.GJ c →
    ∃ sched c', runGrid ar K sched c = some c' ∧ T.GJ c' ∧
      (∀ w, (c'.pos k w).status = Status.done) ∧ ∀ j, j ≠ k → c'.pos j = c.pos j := by
  intro m
  induction m with
  | zero =>
    intro c hm hJ
    rcases (hJ k).2 with ⟨w, hw⟩ | hd
    · obtain ⟨b, _, _, _, hlt⟩ := T.gstep c hJ k w
      have := hlt hw; omega
    · exact ⟨[], c, rfl, hJ, hd, fun _ _ => rfl⟩
  | succ m ih =>
    intro c hm hJ
    rcases (hJ k).2 with ⟨w, hw⟩ | hd
    · obtain ⟨b, hb, hJ1, _, hlt⟩ := T.gstep c hJ k w
      have hlt' := hlt hw
      obtain ⟨sched, c2, h2, hJ2, hd2, hpos⟩ := ih (c.setBlock k b.release) (by omega) hJ1
      exact ⟨(k, w) :: sched, c2, by simp only [runGrid, hb, Option.bind_some]; exact h2, hJ2, hd2,
        fun j hj => by rw [hpos j hj, pos_setBlock_ne c k j _ hj]⟩
    · exact ⟨[], c, rfl, hJ, hd, fun _ _ => rfl⟩

theorem finish_list : ∀ (L : List (BlockId gx gy gz)) (c : GridConfig gx gy gz n), T.GJ c →
    ∃ sched c', runGrid ar K sched c = some c' ∧ T.GJ c' ∧
      ∀ k ∈ L, ∀ w, (c'.pos k w).status = Status.done := by
  intro L
  induction L with
  | nil => intro c h; exact ⟨[], c, rfl, h, fun _ hk => by cases hk⟩
  | cons k L ih =>
    intro c h
    obtain ⟨s1, c1, h1, hJ1, hd1⟩ := ih c h
    obtain ⟨s2, c2, h2, hJ2, hd2, hpos⟩ := T.finish_block k _ c1 (Nat.le_refl _) hJ1
    refine ⟨s1 ++ s2, c2, by rw [runGrid_append, h1]; exact h2, hJ2, fun j hj w => ?_⟩
    by_cases hjk : j = k
    · subst hjk; exact hd2 w
    · rw [hpos j hjk]; exact hd1 j ((List.mem_cons.1 hj).resolve_left hjk) w

end TCert

theorem TCert.gterminates (T : TCert ar K) (g : Grid gx gy gz n)
    (hok : ∀ k w, T.ok ((g.view k).view w)) : gridTerminates ar K g := by
  intro sched
  have h0 : T.GJ (GridConfig.start g) := fun k => T.start_J (g.view k) (hok k)
  obtain ⟨c, hc, hJ⟩ := T.run_GJ sched _ h0
  obtain ⟨more, c', hc', _, hd⟩ := T.finish_list (allBlocks gx gy gz) c hJ
  exact ⟨more, c', by rw [runGrid_append, hc]; exact hc', fun k w => hd k (mem_allBlocks k) w⟩

end Sched

/-! # Part 1b: simulation with stutter (both directions), lifted to blocks and to the grid -/

section Sim
variable {n : Nat} {ar : Arith} {KA KB : List Instr}

/-- per-warp simulation between kernel A and kernel B: a step of A is not in B (B stands still),
or the two kernels have no step, or they do the same step -/
structure FSim (ar : Arith) (KA KB : List Instr) where
  f : Nat → Nat
  R : Nat → State → State → Prop
  f_mono : ∀ a b, a ≤ b → f a ≤ f b
  f_zero : f 0 = 0
  R_mem : ∀ a sA sB, R a sA sB → sA.shared = sB.shared ∧ sA.global = sB.global
  R_stable : ∀ a sA sB sh gl, R a sA sB →
    R a { sA with shared := sh, global := gl } { sB with shared := sh, global := gl }
  init : ∀ s, R 0 s s
  step : ∀ a sA sB, R a sA sB →
    (∃ sA', warpStep ar KA a sA = some (⟨a + 1, Status.running⟩, sA') ∧ f (a + 1) = f a ∧
       R (a + 1) sA' sB) ∨
    (warpStep ar KA a sA = none ∧ warpStep ar KB (f a) sB = none) ∨
    (∃ pA sA' sB', warpStep ar KA a sA = some (pA, sA') ∧
       warpStep ar KB (f a) sB = some (⟨f pA.pc, pA.status⟩, sB') ∧
       sA'.shared = sB'.shared ∧ sA'.global = sB'.global ∧
       match pA.status with
       | Status.running => R pA.pc sA' sB'
       | Status.waiting => f (a + 1) = f a + 1 ∧ R (a + 1) sA' sB'
       | Status.done => True)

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

theorem not_atBarrier_of_running (c : Config n) (w : Fin n)
    (h : (c.pos w).status = Status.running) : c.atBarrier = false := by
  cases hb : c.atBarrier with
  | false => rfl
  | true => exact absurd h (((atBarrier_iff c).1 hb).2.1 w)

/-- the three cases of one step of a running warp of A -/
theorem step_running {cA cB : Config n} (h : S.Rel cA cB) (w : Fin n)
    (hr : (cA.pos w).status = Status.running) :
    (∃ cA1, stepWarp ar KA w cA = some cA1 ∧ (cA.pos w).pc < KA.length ∧
       cA1.pos w = ⟨(cA.pos w).pc + 1, Status.running⟩ ∧ S.Rel cA1 cB) ∨
    (stepWarp ar KA w cA = none ∧ stepWarp ar KB w cB = none) ∨
    (∃ cA1 cB1, stepWarp ar KA w cA = some cA1 ∧ stepWarp ar KB w cB = some cB1 ∧
       S.Rel cA1 cB1) := by
  obtain ⟨hs, hg, hw⟩ := h
  have hRw := hw w
  simp only [PosRel, hr] at hRw
  obtain ⟨hstB, hpcB, hR⟩ := hRw
  rcases S.step _ _ _ hR with ⟨sA', hstep, hf, hR'⟩ | ⟨hA, hB⟩ |
    ⟨pA, sA', sB', hstep, hB, hsh, hgl, hm⟩
  · left
    have hparA : sA'.params = cA.block.params := warpStep_params hstep
    obtain ⟨i, hi, _⟩ := warpStep_cases hstep
    have hlen := (List.getElem?_eq_some_iff.1 hi).1
    refine ⟨cA.setWarp w ⟨(cA.pos w).pc + 1, Status.running⟩ sA',
      by rw [stepWarp_running cA w hr, hstep]; rfl, hlen, pos_setWarp_self _ _ _ _, ?_⟩
    have hmem := S.R_mem _ _ _ hR'
    have hsh : sA'.shared = cB.block.shared := hmem.1
    have hgl : sA'.global = cB.block.global := hmem.2
    refine ⟨hsh, hgl, fun v => ?_⟩
    by_cases hv : v = w
    · subst hv
      rw [pos_setWarp_self, view_setWarp_self cA v _ sA' hparA]
      simp only [PosRel]
      exact ⟨hstB, by rw [hpcB, hf], hR'⟩
    · rw [pos_setWarp_ne cA w v _ sA' hv, view_setWarp_ne cA w v _ sA' hv]
      have e : cB.block.view v =
          { cB.block.view v with shared := sA'.shared, global := sA'.global } := by
        rw [hsh, hgl]; rfl
      rw [e]
      exact S.PosRel_stable _ _ _ _ _ _ (hw v)
  · right; left
    exact ⟨by rw [stepWarp_running cA w hr, hA]; rfl,
      by rw [stepWarp_running cB w hstB, hpcB, hB]; rfl⟩
  · right; right
    have hparA : sA'.params = cA.block.params := warpStep_params hstep
    have hparB : sB'.params = cB.block.params := warpStep_params hB
    refine ⟨cA.setWarp w pA sA', cB.setWarp w ⟨S.f pA.pc, pA.status⟩ sB',
      by rw [stepWarp_running cA w hr, hstep]; rfl,
      by rw [stepWarp_running cB w hstB, hpcB, hB]; rfl, ?_⟩
    refine ⟨hsh, hgl, fun v => ?_⟩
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

/-- one step of A is matched by zero or one step of B -/
theorem fwd_step {cA cB cA' : Config n} (h : S.Rel cA cB) (w : Fin n)
    (hstep : stepWarp ar KA w cA = some cA') :
    S.Rel cA'.release cB ∨
    ∃ cB1, stepWarp ar KB w cB = some cB1 ∧ S.Rel cA'.release cB1.release := by
  by_cases hr : (cA.pos w).status = Status.running
  · rcases S.step_running h w hr with ⟨cA1, hA, _, hpos, hR⟩ | ⟨hA, _⟩ | ⟨cA1, cB1, hA, hB, hR⟩
    · rw [hstep] at hA; injection hA with hA; subst hA
      left
      rw [release_of_not _ (not_atBarrier_of_running _ w (by rw [hpos]))]
      exact hR
    · rw [hstep] at hA; cases hA
    · rw [hstep] at hA; injection hA with hA; subst hA
      exact Or.inr ⟨cB1, hB, S.Rel_release hR⟩
  · rw [stepWarp_not_running cA w hr] at hstep
    injection hstep with hstep
    subst hstep
    have hrB : (cB.pos w).status ≠ Status.running := by rw [(h.2.2 w).1]; exact hr
    exact Or.inr ⟨cB, stepWarp_not_running cB w hrB, S.Rel_release h⟩

/-- if A has no step then B has no step -/
theorem stuck_fwd {cA cB : Config n} (h : S.Rel cA cB) (w : Fin n)
    (hstep : stepWarp ar KA w cA = none) : stepWarp ar KB w cB = none := by
  by_cases hr : (cA.pos w).status = Status.running
  · rcases S.step_running h w hr with ⟨cA1, hA, _⟩ | ⟨_, hB⟩ | ⟨cA1, cB1, hA, _⟩
    · rw [hstep] at hA; cases hA
    · exact hB
    · rw [hstep] at hA; cases hA
  · rw [stepWarp_not_running cA w hr] at hstep; cases hstep

theorem Rel_start (b : Block n) : S.Rel (Config.start b) (Config.start b) := by
  refine ⟨rfl, rfl, fun w => ?_⟩
  simp only [PosRel, Config.start]
  exact ⟨trivial, S.f_zero.symm, S.init _⟩

theorem Rel_done {cA cB : Config n} (h : S.Rel cA cB) : cA.done ↔ cB.done := by
  constructor
  · intro hd w; rw [(h.2.2 w).1]; exact hd w
  · intro hd w; rw [← (h.2.2 w).1]; exact hd w


theorem Rel_global {cA cB : Config n} (gl : GlobalMem) (h : S.Rel cA cB) :
    S.Rel (cA.withGlobal gl) (cB.withGlobal gl) := by
  refine ⟨h.1, rfl, fun w => ?_⟩
  show S.PosRel (cA.pos w) (cB.pos w)
    { cA.block.view w with shared := cA.block.shared, global := gl }
    { cB.block.view w with shared := cB.block.shared, global := gl }
  rw [← h.1]
  exact S.PosRel_stable _ _ _ _ _ _ (h.2.2 w)

/-! ## the grid -/

variable {gx gy gz : Nat}

def GRel (cA cB : GridConfig gx gy gz n) : Prop :=
  cA.grid.global = cB.grid.global ∧ ∀ k, S.Rel (cA.view k) (cB.view k)

theorem GRel_set {cA cB : GridConfig gx gy gz n} (h : S.GRel cA cB) (k : BlockId gx gy gz)
    {bA bB : Config n} (hR : S.Rel bA bB) (hpA : bA.block.params = cA.grid.params)
    (hpB : bB.block.params = cB.grid.params) :
    S.GRel (cA.setBlock k bA) (cB.setBlock k bB) := by
  refine ⟨hR.2.1, fun j => ?_⟩
  by_cases hj : j = k
  · subst hj
    rw [view_setBlock_self _ _ _ hpA, view_setBlock_self _ _ _ hpB]; exact hR
  · rw [view_setBlock_ne _ _ _ _ hj, view_setBlock_ne _ _ _ _ hj, ← hR.2.1]
    exact S.Rel_global _ (h.2 j)

theorem GRel_setA {cA cB : GridConfig gx gy gz n} (h : S.GRel cA cB) (k : BlockId gx gy gz)
    {bA : Config n} (hR : S.Rel bA (cB.view k)) (hpA : bA.block.params = cA.grid.params) :
    S.GRel (cA.setBlock k bA) cB := by
  have := S.GRel_set h k hR hpA rfl
  rw [setBlock_view] at this
  exact this

theorem gfwd_step {cA cB : GridConfig gx gy gz n} (h : S.GRel cA cB) (k : BlockId gx gy gz)
    (w : Fin n) {bA : Config n} (hstep : stepWarp ar KA w (cA.view k) = some bA) :
    ∃ sch cB', runGrid ar KB sch cB = some cB' ∧ S.GRel (cA.setBlock k bA.release) cB' := by
  have hpA := step_release_params hstep
  rcases S.fwd_step (h.2 k) w hstep with hR | ⟨bB, hB, hR⟩
  · exact ⟨[], cB, rfl, S.GRel_setA h k hR hpA⟩
  · exact ⟨[(k, w)], cB.setBlock k bB.release, by simp [runGrid, hB],
      S.GRel_set h k hR hpA (step_release_params hB)⟩

theorem gfwd_run (sched : List (BlockId gx gy gz × Fin n)) :
    ∀ (cA cB cA' : GridConfig gx gy gz n), S.GRel cA cB →
    runGrid ar KA sched cA = some cA' →
    ∃ sch cB', runGrid ar KB sch cB = some cB' ∧ S.GRel cA' cB' := by
  induction sched with
  | nil =>
    intro cA cB cA' h hrun
    injection hrun with hrun; subst hrun
    exact ⟨[], cB, rfl, h⟩
  | cons x rest ih =>
    intro cA cB cA' h hrun
    obtain ⟨k, w⟩ := x
    simp only [runGrid] at hrun
    cases hs : stepWarp ar KA w (cA.view k) with
    | none => rw [hs] at hrun; cases hrun
    | some bA =>
      rw [hs] at hrun
      simp only [Option.bind_some] at hrun
      obtain ⟨sch1, cB1, hB1, hR1⟩ := S.gfwd_step h k w hs
      obtain ⟨sch2, cB2, hB2, hR2⟩ := ih _ _ _ hR1 hrun
      exact ⟨sch1 ++ sch2, cB2, by rw [runGrid_append, hB1]; exact hB2, hR2⟩

theorem gfwd_stuck (sched : List (BlockId gx gy gz × Fin n)) :
    ∀ (cA cB : GridConfig gx gy gz n), S.GRel cA cB → runGrid ar KA sched cA = none →
    ∃ sch, runGrid ar KB sch cB = none := by
  induction sched with
  | nil => intro cA cB h hrun; cases hrun
  | cons x rest ih =>
    intro cA cB h hrun
    obtain ⟨k, w⟩ := x
    simp only [runGrid] at hrun
    cases hs : stepWarp ar KA w (cA.view k) with
    | none => exact ⟨[(k, w)], by simp [runGrid, S.stuck_fwd (h.2 k) w hs]⟩
    | some bA =>
      rw [hs] at hrun
      simp only [Option.bind_some] at hrun
      obtain ⟨sch1, cB1, hB1, hR1⟩ := S.gfwd_step h k w hs
      obtain ⟨sch2, hB2⟩ := ih _ _ hR1 hrun
      exact ⟨sch1 ++ sch2, by rw [runGrid_append, hB1]; exact hB2⟩

theorem pos_setBlock_self (c : GridConfig gx gy gz n) (k : BlockId gx gy gz) (b : Config n) :
    (c.setBlock k b).pos k = b.pos := by
  simp [GridConfig.setBlock]

/-- A does the steps that are not in B, until the next step of the warp is in the two kernels -/
theorem gcatch (k : BlockId gx gy gz) (w : Fin n) : ∀ (m : Nat) (cA cB : GridConfig gx gy gz n),
    KA.length - (cA.pos k w).pc ≤ m → S.GRel cA cB →
    ∃ schA cA1, runGrid ar KA schA cA = some cA1 ∧ S.GRel cA1 cB ∧
      ((stepWarp ar KA w (cA1.view k) = none ∧ stepWarp ar KB w (cB.view k) = none) ∨
       (∃ bA bB, stepWarp ar KA w (cA1.view k) = some bA ∧
          stepWarp ar KB w (cB.view k) = some bB ∧ S.Rel bA.release bB.release)) := by
  intro m
  induction m with
  | zero =>
    intro cA cB hm h
    by_cases hr : ((cA.view k).pos w).status = Status.running
    · rcases S.step_running (h.2 k) w hr with ⟨bA1, hA, hlen, hpos, hR⟩ | hn | ⟨bA, bB, hA, hB, hR⟩
      · have : (cA.pos k w).pc < KA.length := hlen
        omega
      · exact ⟨[], cA, rfl, h, Or.inl hn⟩
      · exact ⟨[], cA, rfl, h, Or.inr ⟨bA, bB, hA, hB, S.Rel_release hR⟩⟩
    · have hrB : ((cB.view k).pos w).status ≠ Status.running := by
        rw [((h.2 k).2.2 w).1]; exact hr
      exact ⟨[], cA, rfl, h, Or.inr ⟨cA.view k, cB.view k, stepWarp_not_running _ w hr,
        stepWarp_not_running _ w hrB, S.Rel_release (h.2 k)⟩⟩
  | succ m ih =>
    intro cA cB hm h
    by_cases hr : ((cA.view k).pos w).status = Status.running
    · rcases S.step_running (h.2 k) w hr with ⟨bA1, hA, hlen, hpos, hR⟩ | hn | ⟨bA, bB, hA, hB, hR⟩
      · have hlen' : (cA.pos k w).pc < KA.length := hlen
        have hrel : bA1.release = bA1 :=
          release_of_not _ (not_atBarrier_of_running _ w (by rw [hpos]))
        have hG : S.GRel (cA.setBlock k bA1.release) cB := by
          rw [hrel]
          exact S.GRel_setA h k hR (by rw [← hrel]; exact step_release_params hA)
        have hpc : ((cA.setBlock k bA1.release).pos k w).pc = (cA.pos k w).pc + 1 := by
          rw [pos_setBlock_self, hrel, hpos]; rfl
        obtain ⟨schA, cA1, hrun, hG1, hres⟩ := ih (cA.setBlock k bA1.release) cB (by omega) hG
        exact ⟨(k, w) :: schA, cA1, by simp only [runGrid, hA, Option.bind_some]; exact hrun,
          hG1, hres⟩
      · exact ⟨[], cA, rfl, h, Or.inl hn⟩
      · exact ⟨[], cA, rfl, h, Or.inr ⟨bA, bB, hA, hB, S.Rel_release hR⟩⟩
    · have hrB : ((cB.view k).pos w).status ≠ Status.running := by
        rw [((h.2 k).2.2 w).1]; exact hr
      exact ⟨[], cA, rfl, h, Or.inr ⟨cA.view k, cB.view k, stepWarp_not_running _ w hr,
        stepWarp_not_running _ w hrB, S.Rel_release (h.2 k)⟩⟩

theorem gbwd_step {cA cB : GridConfig gx gy gz n} (h : S.GRel cA cB) (k : BlockId gx gy gz)
    (w : Fin n) {bB : Config n} (hstep : stepWarp ar KB w (cB.view k) = some bB) :
    ∃ schA cA', runGrid ar KA schA cA = some cA' ∧ S.GRel cA' (cB.setBlock k bB.release) := by
  obtain ⟨schA, cA1, hrun, hG, ⟨_, hn⟩ | ⟨bA, bB', hA, hB, hR⟩⟩ := S.gcatch k w _ cA cB (Nat.le_refl _) h
  · rw [hstep] at hn; cases hn
  · rw [hstep] at hB; injection hB with hB; subst hB
    refine ⟨schA ++ [(k, w)], cA1.setBlock k bA.release, ?_,
      S.GRel_set hG k hR (step_release_params hA) (step_release_params hstep)⟩
    rw [runGrid_append, hrun]
    simp [runGrid, hA]

theorem gbwd_run (sched : List (BlockId gx gy gz × Fin n)) :
    ∀ (cA cB cB' : GridConfig gx gy gz n), S.GRel cA cB →
    runGrid ar KB sched cB = some cB' →
    ∃ schA cA', runGrid ar KA schA cA = some cA' ∧ S.GRel cA' cB' := by
  induction sched with
  | nil =>
    intro cA cB cB' h hrun
    injection hrun with hrun; subst hrun
    exact ⟨[], cA, rfl, h⟩
  | cons x rest ih =>
    intro cA cB cB' h hrun
    obtain ⟨k, w⟩ := x
    simp only [runGrid] at hrun
    cases hs : stepWarp ar KB w (cB.view k) with
    | none => rw [hs] at hrun; cases hrun
    | some bB =>
      rw [hs] at hrun
      simp only [Option.bind_some] at hrun
      obtain ⟨sch1, cA1, hA1, hR1⟩ := S.gbwd_step h k w hs
      obtain ⟨sch2, cA2, hA2, hR2⟩ := ih _ _ _ hR1 hrun
      exact ⟨sch1 ++ sch2, cA2, by rw [runGrid_append, hA1]; exact hA2, hR2⟩

theorem gbwd_stuck (sched : List (BlockId gx gy gz × Fin n)) :
    ∀ (cA cB : GridConfig gx gy gz n), S.GRel cA cB → runGrid ar KB sched cB = none →
    ∃ sch, runGrid ar KA sch cA = none := by
  induction sched with
  | nil => intro cA cB h hrun; cases hrun
  | cons x rest ih =>
    intro cA cB h hrun
    obtain ⟨k, w⟩ := x
    simp only [runGrid] at hrun
    cases hs : stepWarp ar KB w (cB.view k) with
    | none =>
      obtain ⟨schA, cA1, hrunA, hG, ⟨hn, _⟩ | ⟨bA, bB', hA, hB, hR⟩⟩ :=
        S.gcatch k w _ cA cB (Nat.le_refl _) h
      · refine ⟨schA ++ [(k, w)], ?_⟩
        rw [runGrid_append, hrunA]
        simp [runGrid, hn]
      · rw [hs] at hB; cases hB
    | some bB =>
      rw [hs] at hrun
      simp only [Option.bind_some] at hrun
      obtain ⟨sch1, cA1, hA1, hR1⟩ := S.gbwd_step h k w hs
      obtain ⟨sch2, hA2⟩ := ih _ _ hR1 hrun
      exact ⟨sch1 ++ sch2, by rw [runGrid_append, hA1]; exact hA2⟩

theorem GRel_start (g : Grid gx gy gz n) : S.GRel (GridConfig.start g) (GridConfig.start g) :=
  ⟨rfl, fun k => S.Rel_start (g.view k)⟩

theorem GRel_done {cA cB : GridConfig gx gy gz n} (h : S.GRel cA cB) : cA.done ↔ cB.done := by
  constructor
  · intro hd k w; exact (S.Rel_done (h.2 k)).1 (hd k) w
  · intro hd k w; exact (S.Rel_done (h.2 k)).2 (hd k) w

end FSim

theorem FSim.gridEquiv (S : ∀ ar, FSim ar KA KB) (gx gy gz n : Nat) :
    gridEquiv gx gy gz n KA KB := by
  intro ar start
  have h0 := (S ar).GRel_start start
  refine ⟨⟨fun hA sched => ?_, fun hB sched => ?_⟩, fun out => ⟨?_, ?_⟩⟩
  · cases hr : runGrid ar KB sched (GridConfig.start start) with
    | none =>
      obtain ⟨schA, hn⟩ := (S ar).gbwd_stuck sched _ _ h0 hr
      obtain ⟨more, c, hc, _⟩ := hA schA
      rw [runGrid_append, hn] at hc; cases hc
    | some cB =>
      obtain ⟨schA, cA, hrA, hG⟩ := (S ar).gbwd_run sched _ _ _ h0 hr
      obtain ⟨more, cA', hc, hd⟩ := hA schA
      rw [runGrid_append, hrA] at hc
      obtain ⟨schB, cB', hrB', hG'⟩ := (S ar).gfwd_run more _ _ _ hG hc
      exact ⟨schB, cB', by rw [runGrid_append, hr]; exact hrB', ((S ar).GRel_done hG').1 hd⟩
  · cases hr : runGrid ar KA sched (GridConfig.start start) with
    | none =>
      obtain ⟨schB, hn⟩ := (S ar).gfwd_stuck sched _ _ h0 hr
      obtain ⟨more, c, hc, _⟩ := hB schB
      rw [runGrid_append, hn] at hc; cases hc
    | some cA =>
      obtain ⟨schB, cB, hrB, hG⟩ := (S ar).gfwd_run sched _ _ _ h0 hr
      obtain ⟨more, cB', hc, hd⟩ := hB schB
      rw [runGrid_append, hrB] at hc
      obtain ⟨schA, cA', hrA', hG'⟩ := (S ar).gbwd_run more _ _ _ hG hc
      exact ⟨schA, cA', by rw [runGrid_append, hr]; exact hrA', ((S ar).GRel_done hG').2 hd⟩
  · rintro ⟨final, ⟨sched, c, hrun, hd, hc⟩, hout⟩
    obtain ⟨schB, cB, hrB, hG⟩ := (S ar).gfwd_run sched _ _ _ h0 hrun
    exact ⟨cB.grid, ⟨schB, cB, hrB, ((S ar).GRel_done hG).1 hd, rfl⟩,
      by rw [← hG.1, hc]; exact hout⟩
  · rintro ⟨final, ⟨sched, c, hrun, hd, hc⟩, hout⟩
    obtain ⟨schA, cA, hrA, hG⟩ := (S ar).gbwd_run sched _ _ _ h0 hrun
    exact ⟨cA.grid, ⟨schA, cA, hrA, ((S ar).GRel_done hG).2 hd, rfl⟩,
      by rw [hG.1, hc]; exact hout⟩

end Sim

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
    ((step ar i s).warp l).pred p = (s.warp l).pred p := (frame ar i _ s l).2.2 p h

theorem step_params (ar : Arith) (i : Instr) (s : State) : (step ar i s).params = s.params :=
  stepActive_params ar i _ s


theorem moeGemm2_length : moeGemm2.length = 541 := by decide +kernel

theorem control_guard_not_bra (p : PredReg) (t : Label) (w : WarpState) (b : Bool)
    (h : ∀ l, (w l).pred p = b) :
    (guard_not p (bra t)).control w = some (if b then Control.next else Control.jump t) := by
  simp only [Instr.control, Instr.core, Instr.lanes, h, Bool.true_and]
  cases b
  · rw [show (fun (_ : Fin 32) => !false) = fun _ => true from rfl, agree_true]; rfl
  · rw [show (fun (_ : Fin 32) => !true) = fun _ => false from rfl, agree_false]; rfl

namespace TA

def X (P : Params) : BitVec 32 := P.b32 8 + 31
def Kv (P : Params) : BitVec 32 := (X P + ((X P).sshiftRight 31 >>> 27)).sshiftRight 5
def Nit (P : Params) : Nat := if (X P).slt 32 then 0 else (Kv P).toNat
def cnt (s : State) : BitVec 32 := (s.warp 0).r32 ⟨333⟩
def P1 (s : State) : Bool := (s.warp 0).pred ⟨1⟩
def zf (s : State) : Nat := if P1 s then 3 + 3 * Nit s.params else 0

theorem Kv_pos (x : BitVec 32) (h : x.slt 32 = false) :
    0 < ((x + (x.sshiftRight 31 >>> 27)).sshiftRight 5).toNat := by
  have hlt := x.isLt
  have h32 : (32 : BitVec 32).toInt = 32 := by decide
  rw [BitVec.slt_eq_decide, h32, BitVec.toInt_eq_toNat_cond] at h
  have hx : 2 * x.toNat < 2 ^ 32 ∧ 32 ≤ x.toNat := by
    split at h <;> simp at h <;> omega
  have hm : x.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.2 hx.1
  have e1 : x.sshiftRight 31 >>> 27 = 0#32 := by
    rw [BitVec.sshiftRight_eq_of_msb_false hm]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  rw [e1, BitVec.add_zero, BitVec.sshiftRight_eq_of_msb_false hm, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  omega

/-- facts about the registers that decide the loop and the barriers of kernel A -/
structure Inv (a : Nat) (s : State) : Prop where
  lt : a < 541
  f1 : 21 ≤ a → a ≤ 101 → ∀ l, (s.warp l).r32 ⟨36⟩ = s.params.b32 8
  f2 : 102 ≤ a → a ≤ 216 → ∀ l, (s.warp l).r32 ⟨98⟩ = X s.params
  f3 : 103 ≤ a → a ≤ 208 → ∀ l, (s.warp l).pred ⟨4⟩ = (X s.params).slt 32
  f4 : 209 ≤ a → a ≤ 397 → (X s.params).slt 32 = false
  f5 : a = 215 → ∀ l, (s.warp l).r32 ⟨99⟩ = (X s.params).sshiftRight 31
  f6 : a = 216 → ∀ l, (s.warp l).r32 ⟨100⟩ = (X s.params).sshiftRight 31 >>> 27
  f7 : a = 217 → ∀ l, (s.warp l).r32 ⟨101⟩ = X s.params + ((X s.params).sshiftRight 31 >>> 27)
  f8 : 218 ≤ a → a ≤ 397 → ∀ l, (s.warp l).r32 ⟨9⟩ = Kv s.params
  f9 : 255 ≤ a → a ≤ 289 → ∀ l, (s.warp l).r32 ⟨333⟩ = 0
  f10 : 290 ≤ a → a ≤ 397 → ∀ l, (s.warp l).r32 ⟨333⟩ = cnt s
  f11 : 290 ≤ a → a ≤ 390 → (cnt s).toNat < (Kv s.params).toNat
  f12 : 391 ≤ a → a ≤ 397 → (cnt s).toNat ≤ (Kv s.params).toNat
  f13 : a = 397 → ∀ l, (s.warp l).pred ⟨14⟩ = (Kv s.params != cnt s)
  g13 : 14 ≤ a → a ≤ 538 → P1 s = true

/-- the registers that decide the early exit have the same value in all lanes -/
structure U (a : Nat) (s : State) : Prop where
  u0 : a ≤ 1 → ∀ l, (s.warp l).special SpecialReg.ctaidX = (s.warp 0).special SpecialReg.ctaidX
  u1 : 1 ≤ a → a ≤ 2 → ∀ l, (s.warp l).r32 ⟨35⟩ = (s.warp 0).r32 ⟨35⟩
  u2 : 2 ≤ a → a ≤ 7 → ∀ l, (s.warp l).r32 ⟨1⟩ = (s.warp 0).r32 ⟨1⟩
  u3 : 3 ≤ a → a ≤ 5 → ∀ l, (s.warp l).r32 ⟨44⟩ = (s.warp 0).r32 ⟨44⟩
  u4 : a = 4 → ∀ l, (s.warp l).r32 ⟨45⟩ = (s.warp 0).r32 ⟨45⟩
  u5 : a = 5 → ∀ l, (s.warp l).r32 ⟨46⟩ = (s.warp 0).r32 ⟨46⟩
  u6 : a = 6 → ∀ l, (s.warp l).r32 ⟨47⟩ = (s.warp 0).r32 ⟨47⟩
  u7 : a = 7 → ∀ l, (s.warp l).r32 ⟨48⟩ = (s.warp 0).r32 ⟨48⟩
  u8 : 8 ≤ a → a ≤ 11 → ∀ l, (s.warp l).r32 ⟨2⟩ = (s.warp 0).r32 ⟨2⟩
  u9 : 9 ≤ a → a ≤ 10 → ∀ l, (s.warp l).r64 ⟨12⟩ = (s.warp 0).r64 ⟨12⟩
  u10 : 11 ≤ a → a ≤ 12 → ∀ l, (s.warp l).r32 ⟨43⟩ = (s.warp 0).r32 ⟨43⟩
  u11 : a = 12 → ∀ l, (s.warp l).r32 ⟨3⟩ = (s.warp 0).r32 ⟨3⟩
  u12 : a = 13 → ∀ l, (s.warp l).pred ⟨1⟩ = P1 s

theorem U.late {a : Nat} (s : State) (h : 14 ≤ a) : U a s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intros; omega)

theorem Inv.early {a : Nat} (s : State) (h : a ≤ 13) : Inv a s := by
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intros; omega)

/-- the two states agree on all registers that the invariant reads -/
structure FpEq (s s' : State) : Prop where
  par : s'.params = s.params
  r36 : ∀ l, (s'.warp l).r32 ⟨36⟩ = (s.warp l).r32 ⟨36⟩
  r98 : ∀ l, (s'.warp l).r32 ⟨98⟩ = (s.warp l).r32 ⟨98⟩
  r99 : ∀ l, (s'.warp l).r32 ⟨99⟩ = (s.warp l).r32 ⟨99⟩
  r100 : ∀ l, (s'.warp l).r32 ⟨100⟩ = (s.warp l).r32 ⟨100⟩
  r101 : ∀ l, (s'.warp l).r32 ⟨101⟩ = (s.warp l).r32 ⟨101⟩
  r9 : ∀ l, (s'.warp l).r32 ⟨9⟩ = (s.warp l).r32 ⟨9⟩
  r333 : ∀ l, (s'.warp l).r32 ⟨333⟩ = (s.warp l).r32 ⟨333⟩
  p4 : ∀ l, (s'.warp l).pred ⟨4⟩ = (s.warp l).pred ⟨4⟩
  p14 : ∀ l, (s'.warp l).pred ⟨14⟩ = (s.warp l).pred ⟨14⟩
  p1 : ∀ l, (s'.warp l).pred ⟨1⟩ = (s.warp l).pred ⟨1⟩

theorem FpEq.cnt {s s' : State} (e : FpEq s s') : cnt s' = cnt s := e.r333 0
theorem FpEq.P1 {s s' : State} (e : FpEq s s') : P1 s' = P1 s := e.p1 0
theorem FpEq.zf {s s' : State} (e : FpEq s s') : zf s' = zf s := by
  unfold TA.zf; rw [e.P1, e.par]

theorem Inv.frame {a : Nat} {s s' : State} (h : Inv a s) (e : FpEq s s') : Inv a s' := by
  have hc := e.cnt
  refine ⟨h.lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h1 h2 l; rw [e.r36, e.par]; exact h.f1 h1 h2 l
  · intro h1 h2 l; rw [e.r98, e.par]; exact h.f2 h1 h2 l
  · intro h1 h2 l; rw [e.p4, e.par]; exact h.f3 h1 h2 l
  · intro h1 h2; rw [e.par]; exact h.f4 h1 h2
  · intro h1 l; rw [e.r99, e.par]; exact h.f5 h1 l
  · intro h1 l; rw [e.r100, e.par]; exact h.f6 h1 l
  · intro h1 l; rw [e.r101, e.par]; exact h.f7 h1 l
  · intro h1 h2 l; rw [e.r9, e.par]; exact h.f8 h1 h2 l
  · intro h1 h2 l; rw [e.r333]; exact h.f9 h1 h2 l
  · intro h1 h2 l; rw [e.r333, hc]; exact h.f10 h1 h2 l
  · intro h1 h2; rw [hc, e.par]; exact h.f11 h1 h2
  · intro h1 h2; rw [hc, e.par]; exact h.f12 h1 h2
  · intro h1 l; rw [e.p14, hc, e.par]; exact h.f13 h1 l
  · intro h1 h2; rw [e.P1]; exact h.g13 h1 h2

def notLo (a : Nat) : Prop :=
  a ≠ 13 ∧ a ≠ 20 ∧ a ≠ 101 ∧ a ≠ 102 ∧ a ≠ 208 ∧ a ≠ 214 ∧ a ≠ 215 ∧ a ≠ 216 ∧ a ≠ 217 ∧ a ≠ 254 ∧
  a ≠ 289 ∧ a ≠ 390 ∧ a ≠ 396

theorem Inv.next {a : Nat} {s : State} (h : Inv a s) (hn : notLo a) (hl : a + 1 < 541) :
    Inv (a + 1) s := by
  unfold notLo at hn
  refine ⟨hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h1 h2; exact h.f1 (by omega) (by omega)
  · intro h1 h2; exact h.f2 (by omega) (by omega)
  · intro h1 h2; exact h.f3 (by omega) (by omega)
  · intro h1 h2; exact h.f4 (by omega) (by omega)
  · intro h1; exact h.f5 (by omega)
  · intro h1; exact h.f6 (by omega)
  · intro h1; exact h.f7 (by omega)
  · intro h1 h2; exact h.f8 (by omega) (by omega)
  · intro h1 h2; exact h.f9 (by omega) (by omega)
  · intro h1 h2; exact h.f10 (by omega) (by omega)
  · intro h1 h2; exact h.f11 (by omega) (by omega)
  · intro h1 h2; exact h.f12 (by omega) (by omega)
  · intro h1; exact h.f13 (by omega)
  · intro h1 h2; exact h.g13 (by omega) (by omega)

def Wf (a c k : Nat) : Nat :=
  if a ≤ 289 then 8589934592
  else if a ≤ 390 then 2 * (k - c)
  else if a ≤ 397 then 2 * (k - c) + 2
  else 0

def ep (a c m z : Nat) : Nat :=
  if a ≤ 153 then 0
  else if a ≤ 289 then 1
  else if a ≤ 296 then 1 + 3 * c
  else if a ≤ 333 then 2 + 3 * c
  else if a ≤ 359 then 3 + 3 * c
  else if a ≤ 390 then 4 + 3 * c
  else if a ≤ 397 then 1 + 3 * c
  else if a ≤ 408 then 1 + 3 * m
  else if a ≤ 515 then 2 + 3 * m
  else if a ≤ 538 then 3 + 3 * m
  else z

theorem Wf_cases (a c k : Nat) :
    (a ≤ 289 ∧ Wf a c k = 8589934592) ∨ (289 < a ∧ a ≤ 390 ∧ Wf a c k = 2 * (k - c)) ∨
    (390 < a ∧ a ≤ 397 ∧ Wf a c k = 2 * (k - c) + 2) ∨ (397 < a ∧ Wf a c k = 0) := by
  unfold Wf
  repeat' split
  all_goals omega

theorem ep_cases (a c m z : Nat) :
    (a ≤ 153 ∧ ep a c m z = 0) ∨ (153 < a ∧ a ≤ 289 ∧ ep a c m z = 1) ∨
    (289 < a ∧ a ≤ 296 ∧ ep a c m z = 1 + 3 * c) ∨ (296 < a ∧ a ≤ 333 ∧ ep a c m z = 2 + 3 * c) ∨
    (333 < a ∧ a ≤ 359 ∧ ep a c m z = 3 + 3 * c) ∨ (359 < a ∧ a ≤ 390 ∧ ep a c m z = 4 + 3 * c) ∨
    (390 < a ∧ a ≤ 397 ∧ ep a c m z = 1 + 3 * c) ∨ (397 < a ∧ a ≤ 408 ∧ ep a c m z = 1 + 3 * m) ∨
    (408 < a ∧ a ≤ 515 ∧ ep a c m z = 2 + 3 * m) ∨ (515 < a ∧ a ≤ 538 ∧ ep a c m z = 3 + 3 * m) ∨
    (538 < a ∧ ep a c m z = z) := by
  unfold ep
  repeat' split
  all_goals omega

def mu (a : Nat) (s : State) : Nat :=
  Wf a (cnt s).toNat (Kv s.params).toNat * 1000 + (541 - a) + 1

def epoch (a : Nat) (s : State) : Nat := ep a (cnt s).toNat (Nit s.params) (zf s)

theorem epoch_lo {a : Nat} (s : State) (h : a ≤ 153) : epoch a s = 0 := by
  have h1 := ep_cases a (cnt s).toNat (Nit s.params) (zf s)
  unfold epoch; omega

theorem mu_lo {a : Nat} (s : State) (h : a ≤ 289) : mu a s = 8589934592 * 1000 + (541 - a) + 1 := by
  have h1 := Wf_cases a (cnt s).toNat (Kv s.params).toNat
  unfold mu; omega

def notEdge (a : Nat) : Prop :=
  a ≠ 153 ∧ a ≠ 289 ∧ a ≠ 296 ∧ a ≠ 333 ∧ a ≠ 359 ∧ a ≠ 390 ∧ a ≠ 397 ∧ a ≠ 408 ∧ a ≠ 515 ∧ a ≠ 538

theorem epoch_next {a : Nat} {s s' : State} (e : FpEq s s') (hn : notEdge a) :
    epoch (a + 1) s' = epoch a s := by
  unfold notEdge at hn
  simp only [epoch, e.cnt, e.par, e.zf]
  have h1 := ep_cases a (cnt s).toNat (Nit s.params) (zf s)
  have h2 := ep_cases (a + 1) (cnt s).toNat (Nit s.params) (zf s)
  omega

theorem mu_next {a : Nat} {s s' : State} (e : FpEq s s') (hn : notEdge a) (hl : a < 541) :
    mu (a + 1) s' < mu a s := by
  unfold notEdge at hn
  simp only [mu, e.cnt, e.par]
  have h1 := Wf_cases a (cnt s).toNat (Kv s.params).toNat
  have h2 := Wf_cases (a + 1) (cnt s).toNat (Kv s.params).toNat
  omega

def fpOK (i : Instr) : Bool :=
  !i.wr32 ⟨36⟩ && !i.wr32 ⟨98⟩ && !i.wr32 ⟨99⟩ && !i.wr32 ⟨100⟩ && !i.wr32 ⟨101⟩ &&
  !i.wr32 ⟨9⟩ && !i.wr32 ⟨333⟩ && !i.wrP ⟨4⟩ && !i.wrP ⟨14⟩ && !i.wrP ⟨1⟩

theorem fpEq_of (ar : Arith) (i : Instr) (s : State) (h : fpOK i = true) : FpEq s (step ar i s) := by
  simp only [fpOK, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact ⟨step_params ar i s, fr32 ar i _ h1 s, fr32 ar i _ h2 s, fr32 ar i _ h3 s,
    fr32 ar i _ h4 s, fr32 ar i _ h5 s, fr32 ar i _ h6 s, fr32 ar i _ h7 s,
    frP ar i _ h8 s, frP ar i _ h9 s, frP ar i _ h10 s⟩

theorem P1_step (ar : Arith) (i : Instr) (s : State) (hw : i.wrP ⟨1⟩ = false) (h : P1 s = true) :
    P1 (step ar i s) = true := by
  unfold P1; rw [frP ar i _ hw]; exact h

def spList : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 101, 102, 153, 208, 214, 215, 216, 217, 254, 289,
   296, 333, 359, 390, 396, 397, 408, 515, 538, 540]

def barList : List Nat := [153, 296, 333, 359, 408, 515]

def chkA (a : Nat) (i : Instr) : Bool :=
  (spList.contains a || (i.plain && fpOK i)) && (!i.isBar || barList.contains a)

theorem chkA_all : allIdx chkA 0 moeGemm2 = true := by decide +kernel

theorem chkA_get {a : Nat} {i : Instr} (h : moeGemm2[a]? = some i) : chkA a i = true := by
  have := allIdx_get moeGemm2 0 chkA_all a i h
  simpa using this

end TA

namespace TA

/-- result of a step of the certificate -/
def Good (ar : Arith) (a : Nat) (s : State) : Prop :=
  ∃ p s', warpStep ar moeGemm2 a s = some (p, s') ∧
    match p.status with
    | Status.running => (Inv p.pc s' ∧ U p.pc s') ∧ epoch p.pc s' = epoch a s ∧ mu p.pc s' < mu a s
    | Status.waiting => (Inv (a + 1) s ∧ U (a + 1) s) ∧ epoch (a + 1) s = epoch a s + 1 ∧
        mu (a + 1) s < mu a s
    | Status.done => 0 < mu a s

theorem good_next (ar : Arith) {a : Nat} {s : State} {i : Instr} (hk : moeGemm2[a]? = some i)
    (hp : i.plain = true) (ha : 13 ≤ a)
    (h : Inv (a + 1) (step ar i s) ∧ epoch (a + 1) (step ar i s) = epoch a s ∧
      mu (a + 1) (step ar i s) < mu a s) : Good ar a s :=
  ⟨⟨a + 1, Status.running⟩, step ar i s, warpStep_next hk (control_plain i _ hp),
    ⟨h.1, U.late _ (by simp only; omega)⟩, h.2⟩

theorem good_next' (ar : Arith) {a : Nat} {s : State} {i : Instr} (hk : moeGemm2[a]? = some i)
    (hc : i.control s.warp = some Control.next) (ha : 13 ≤ a)
    (h : Inv (a + 1) (step ar i s) ∧ epoch (a + 1) (step ar i s) = epoch a s ∧
      mu (a + 1) (step ar i s) < mu a s) : Good ar a s :=
  ⟨⟨a + 1, Status.running⟩, step ar i s, warpStep_next hk hc,
    ⟨h.1, U.late _ (by simp only; omega)⟩, h.2⟩

theorem good_jump (ar : Arith) {a a' : Nat} {s : State} {i : Instr} {t : Label}
    (hk : moeGemm2[a]? = some i) (hc : i.control s.warp = some (Control.jump t))
    (hf : findLabel moeGemm2 t = some a') (ha : 14 ≤ a')
    (h : Inv a' s ∧ epoch a' s = epoch a s ∧ mu a' s < mu a s) : Good ar a s :=
  ⟨⟨a', Status.running⟩, s, warpStep_jump hk hc hf, ⟨h.1, U.late _ ha⟩, h.2⟩

theorem good_bar (ar : Arith) {a k : Nat} {s : State} (hk : moeGemm2[a]? = some (bar_sync k))
    (ha : 13 ≤ a)
    (h : Inv (a + 1) s ∧ epoch (a + 1) s = epoch a s + 1 ∧ mu (a + 1) s < mu a s) : Good ar a s :=
  ⟨⟨a, Status.waiting⟩, s, warpStep_sync hk (control_bar k _), ⟨h.1, U.late _ (by omega)⟩, h.2⟩

theorem good_early (ar : Arith) {a : Nat} {s : State} {i : Instr} (hk : moeGemm2[a]? = some i)
    (hp : i.plain = true) (ha : a ≤ 12) (hU : U (a + 1) (step ar i s)) : Good ar a s :=
  ⟨⟨a + 1, Status.running⟩, step ar i s, warpStep_next hk (control_plain i _ hp),
    ⟨Inv.early _ (by simp only; omega), hU⟩,
    by simp only; rw [epoch_lo _ (by omega), epoch_lo _ (by omega)],
    by simp only; rw [mu_lo _ (by omega), mu_lo _ (by omega)]; omega⟩

local macro "inv_split" h:ident : tactic =>
  `(tactic| (refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
        | (intros; omega)
        | (intro _ _; exact P1_step _ _ _ rfl (($h).g13 (by omega) (by omega)))
        | (intro _ _; exact ($h).g13 (by omega) (by omega))
        | skip))

local macro "u_split" : tactic =>
  `(tactic| (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (intros; omega)))

theorem k0 : moeGemm2[0]? = some (ld_param_b32 ⟨35⟩ 7) := rfl
theorem k1 : moeGemm2[1]? = some (mov_u32 ⟨1⟩ (.special .ctaidX)) := rfl
theorem k2 : moeGemm2[2]? = some (add_s32 ⟨44⟩ (.reg ⟨35⟩) (.imm 63)) := rfl
theorem k3 : moeGemm2[3]? = some (shr_s32 ⟨45⟩ (.reg ⟨44⟩) (.imm 31)) := rfl
theorem k4 : moeGemm2[4]? = some (shr_u32 ⟨46⟩ (.reg ⟨45⟩) (.imm 26)) := rfl
theorem k5 : moeGemm2[5]? = some (add_s32 ⟨47⟩ (.reg ⟨44⟩) (.reg ⟨46⟩)) := rfl
theorem k6 : moeGemm2[6]? = some (shr_s32 ⟨48⟩ (.reg ⟨47⟩) (.imm 6)) := rfl
theorem k7 : moeGemm2[7]? = some (rem_s32 ⟨2⟩ (.reg ⟨1⟩) (.reg ⟨48⟩)) := rfl
theorem k8 : moeGemm2[8]? = some (ld_param_b64 ⟨12⟩ 6) := rfl
theorem k9 : moeGemm2[9]? = some (mov_u32 ⟨43⟩ (.src (.imm 0))) := rfl
theorem k10 : moeGemm2[10]? = some (ld_global_b32 ⟨43⟩ ⟨⟨12⟩, 0⟩) := rfl
theorem k11 : moeGemm2[11]? = some (shl_b32 ⟨3⟩ (.reg ⟨2⟩) (.imm 6)) := rfl
theorem k12 : moeGemm2[12]? = some (setp_lt_s32 ⟨1⟩ (.reg ⟨3⟩) (.reg ⟨43⟩)) := rfl
theorem k13 : moeGemm2[13]? = some (guard_not ⟨1⟩ (bra ⟨5⟩)) := rfl
theorem k20 : moeGemm2[20]? = some (ld_param_b32 ⟨36⟩ 8) := rfl
theorem k101 : moeGemm2[101]? = some (add_s32 ⟨98⟩ (.reg ⟨36⟩) (.imm 31)) := rfl
theorem k102 : moeGemm2[102]? = some (setp_lt_s32 ⟨4⟩ (.reg ⟨98⟩) (.imm 32)) := rfl
theorem k153 : moeGemm2[153]? = some (bar_sync 0) := rfl
theorem k208 : moeGemm2[208]? = some (guard ⟨4⟩ (bra ⟨4⟩)) := rfl
theorem k214 : moeGemm2[214]? = some (shr_s32 ⟨99⟩ (.reg ⟨98⟩) (.imm 31)) := rfl
theorem k215 : moeGemm2[215]? = some (shr_u32 ⟨100⟩ (.reg ⟨99⟩) (.imm 27)) := rfl
theorem k216 : moeGemm2[216]? = some (add_s32 ⟨101⟩ (.reg ⟨98⟩) (.reg ⟨100⟩)) := rfl
theorem k217 : moeGemm2[217]? = some (shr_s32 ⟨9⟩ (.reg ⟨101⟩) (.imm 5)) := rfl
theorem k254 : moeGemm2[254]? = some (mov_b32 ⟨333⟩ (.imm 0)) := rfl
theorem k289 : moeGemm2[289]? = some (mov_b32 ⟨332⟩ (.reg ⟨301⟩)) := rfl
theorem k296 : moeGemm2[296]? = some (bar_sync 0) := rfl
theorem k333 : moeGemm2[333]? = some (bar_sync 0) := rfl
theorem k359 : moeGemm2[359]? = some (bar_sync 0) := rfl
theorem k390 : moeGemm2[390]? = some (add_s32 ⟨333⟩ (.reg ⟨333⟩) (.imm 1)) := rfl
theorem k396 : moeGemm2[396]? = some (setp_ne_b32 ⟨14⟩ (.reg ⟨9⟩) (.reg ⟨333⟩)) := rfl
theorem k397 : moeGemm2[397]? = some (guard ⟨14⟩ (bra ⟨3⟩)) := rfl
theorem k408 : moeGemm2[408]? = some (bar_sync 0) := rfl
theorem k515 : moeGemm2[515]? = some (bar_sync 0) := rfl
theorem k538 : moeGemm2[538]? = some (guard ⟨22⟩ (st_global_v4_b32 ⟨⟨56⟩, 0⟩ #v[⟨211⟩, ⟨212⟩, ⟨213⟩, ⟨214⟩])) := rfl
theorem k540 : moeGemm2[540]? = some ret := rfl
theorem lbl3 : findLabel moeGemm2 ⟨3⟩ = some 290 := by decide +kernel
theorem lbl4 : findLabel moeGemm2 ⟨4⟩ = some 398 := by decide +kernel
theorem lbl5 : findLabel moeGemm2 ⟨5⟩ = some 539 := by decide +kernel

theorem Nit_of_false {P : Params} (h : (X P).slt 32 = false) : Nit P = (Kv P).toNat := by
  unfold Nit; rw [h]; rfl

theorem Nit_of_true {P : Params} (h : (X P).slt 32 = true) : Nit P = 0 := by
  unfold Nit; rw [h]; rfl

/-! ## the first 14 instructions: the registers of the early exit are the same in all lanes -/

theorem e0 (ar : Arith) (s : State) (h : U 0 s) : Good ar 0 s := by
  refine good_early ar k0 rfl (by omega) ?_
  u_split
  · intro _ l; simpa [step, stepActive, onActive] using h.u0 (by omega) l
  · intro _ _ l; simp [step, stepActive, onActive]

theorem e1 (ar : Arith) (s : State) (h : U 1 s) : Good ar 1 s := by
  refine good_early ar k1 rfl (by omega) ?_
  u_split
  · intro _ _ l; rw [fr32 ar _ _ rfl, fr32 ar _ _ rfl]; exact h.u1 (by omega) (by omega) l
  · intro _ _ l; simp [step, stepActive, onActive, MovSrc32.read, h.u0 (by omega) l]

theorem e2 (ar : Arith) (s : State) (h : U 2 s) : Good ar 2 s := by
  refine good_early ar k2 rfl (by omega) ?_
  u_split
  · intro _ _ l; rw [fr32 ar _ _ rfl, fr32 ar _ _ rfl]; exact h.u2 (by omega) (by omega) l
  · intro _ _ l; simp [step, stepActive, onActive, Src.read, h.u1 (by omega) (by omega) l]

theorem e3 (ar : Arith) (s : State) (h : U 3 s) : Good ar 3 s := by
  refine good_early ar k3 rfl (by omega) ?_
  u_split
  · intro _ _ l; rw [fr32 ar _ _ rfl, fr32 ar _ _ rfl]; exact h.u2 (by omega) (by omega) l
  · intro _ _ l; rw [fr32 ar _ _ rfl, fr32 ar _ _ rfl]; exact h.u3 (by omega) (by omega) l
  · intro _ l; simp [step, stepActive, onActive, Src.read, h.u3 (by omega) (by omega) l]

theorem e4 (ar : Arith) (s : State) (h : U 4 s) : Good ar 4 s := by
  refine good_early ar k4 rfl (by omega) ?_
  u_split
  · intro _ _ l; rw [fr32 ar _ _ rfl, fr32 ar _ _ rfl]; exact h.u2 (by omega) (by omega) l
  · intro _ _ l; rw [fr32 ar _ _ rfl, fr32 ar _ _ rfl]; exact h.u3 (by omega) (by omega) l
  · intro _ l; simp [step, stepActive, onActive, Src.read, h.u4 rfl l]

theorem e5 (ar : Arith) (s : State) (h : U 5 s) : Good ar 5 s := by
  refine good_early ar k5 rfl (by omega) ?_
  u_split
  · intro _ _ l; rw [fr32 ar _ _ rfl, fr32 ar _ _ rfl]; exact h.u2 (by omega) (by omega) l
  · intro _ l
    simp [step, stepActive, onActive, Src.read, h.u3 (by omega) (by omega) l, h.u5 rfl l]

theorem e6 (ar : Arith) (s : State) (h : U 6 s) : Good ar 6 s := by
  refine good_early ar k6 rfl (by omega) ?_
  u_split
  · intro _ _ l; rw [fr32 ar _ _ rfl, fr32 ar _ _ rfl]; exact h.u2 (by omega) (by omega) l
  · intro _ l; simp [step, stepActive, onActive, Src.read, h.u6 rfl l]

theorem e7 (ar : Arith) (s : State) (h : U 7 s) : Good ar 7 s := by
  refine good_early ar k7 rfl (by omega) ?_
  u_split
  · intro _ _ l
    simp [step, stepActive, onActive, Src.read, h.u2 (by omega) (by omega) l, h.u7 rfl l]

theorem e8 (ar : Arith) (s : State) (h : U 8 s) : Good ar 8 s := by
  refine good_early ar k8 rfl (by omega) ?_
  u_split
  · intro _ _ l; rw [fr32 ar _ _ rfl, fr32 ar _ _ rfl]; exact h.u8 (by omega) (by omega) l
  · intro _ _ l; simp [step, stepActive, onActive]

theorem e9 (ar : Arith) (s : State) (h : U 9 s) : Good ar 9 s := by
  refine good_early ar k9 rfl (by omega) ?_
  u_split
  · intro _ _ l; rw [fr32 ar _ _ rfl, fr32 ar _ _ rfl]; exact h.u8 (by omega) (by omega) l
  · intro _ _ l; simpa [step, stepActive, onActive] using h.u9 (by omega) (by omega) l

theorem e10 (ar : Arith) (s : State) (h : U 10 s) : Good ar 10 s := by
  refine good_early ar k10 rfl (by omega) ?_
  u_split
  · intro _ _ l; rw [fr32 ar _ _ rfl, fr32 ar _ _ rfl]; exact h.u8 (by omega) (by omega) l
  · intro _ _ l
    simp [step, stepActive, onActive, Addr.read, h.u9 (by omega) (by omega) l]

theorem e11 (ar : Arith) (s : State) (h : U 11 s) : Good ar 11 s := by
  refine good_early ar k11 rfl (by omega) ?_
  u_split
  · intro _ _ l; rw [fr32 ar _ _ rfl, fr32 ar _ _ rfl]; exact h.u10 (by omega) (by omega) l
  · intro _ l; simp [step, stepActive, onActive, Src.read, h.u8 (by omega) (by omega) l]

theorem e12 (ar : Arith) (s : State) (h : U 12 s) : Good ar 12 s := by
  refine good_early ar k12 rfl (by omega) ?_
  u_split
  · intro _ l
    simp [P1, step, stepActive, onActive, Src.read, h.u10 (by omega) (by omega) l, h.u11 rfl l]

theorem e13 (ar : Arith) (s : State) (h : U 13 s) : Good ar 13 s := by
  have hctl := control_guard_not_bra ⟨1⟩ ⟨5⟩ s.warp _ (h.u12 rfl)
  cases hb : P1 s with
  | false =>
    rw [hb] at hctl
    have hz : zf s = 0 := by simp [zf, hb]
    refine good_jump ar k13 hctl lbl5 (by omega) ⟨?_, ?_, ?_⟩
    · refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intros; omega)
    · rw [epoch_lo (a := 13) _ (by omega)]; simp [epoch, ep, hz]
    · rw [mu_lo (a := 13) _ (by omega)]; simp [mu, Wf]
  | true =>
    rw [hb] at hctl
    have hs : step ar (guard_not ⟨1⟩ (bra ⟨5⟩)) s = s := rfl
    refine good_next' ar k13 hctl (by omega) ?_
    rw [hs]
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | (intros; omega) | (intro _ _; exact hb)
    · rw [epoch_lo _ (by omega), epoch_lo _ (by omega)]
    · rw [mu_lo _ (by omega), mu_lo _ (by omega)]; omega

end TA

namespace TA

local macro "inv_split" h:ident : tactic =>
  `(tactic| (refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
        | (intros; omega)
        | (intro _ _; exact P1_step _ _ _ rfl (($h).g13 (by omega) (by omega)))
        | (intro _ _; exact ($h).g13 (by omega) (by omega))
        | skip))

/-! ## the instructions that write the registers of the loop -/

theorem g20 (ar : Arith) (s : State) (h : Inv 20 s) : Good ar 20 s := by
  refine good_next ar k20 rfl (by omega) ⟨?_, ?_, ?_⟩
  · inv_split h
    intro _ _ l; simp [step, stepActive, onActive]
  · simp [epoch, ep]
  · simp [mu, Wf]

theorem g101 (ar : Arith) (s : State) (h : Inv 101 s) : Good ar 101 s := by
  refine good_next ar k101 rfl (by omega) ⟨?_, ?_, ?_⟩
  · inv_split h
    intro _ _ l
    simp [step, stepActive, onActive, Src.read, X, h.f1 (by omega) (by omega) l]
  · simp [epoch, ep]
  · simp [mu, Wf]

theorem g102 (ar : Arith) (s : State) (h : Inv 102 s) : Good ar 102 s := by
  refine good_next ar k102 rfl (by omega) ⟨?_, ?_, ?_⟩
  · inv_split h
    · intro _ _ l; rw [fr32 ar _ _ rfl, step_params]; exact h.f2 (by omega) (by omega) l
    · intro _ _ l
      simp [step, stepActive, onActive, Src.read, h.f2 (by omega) (by omega) l]
  · simp [epoch, ep]
  · simp [mu, Wf]

theorem g214 (ar : Arith) (s : State) (h : Inv 214 s) : Good ar 214 s := by
  refine good_next ar k214 rfl (by omega) ⟨?_, ?_, ?_⟩
  · inv_split h
    · intro _ _ l; rw [fr32 ar _ _ rfl, step_params]; exact h.f2 (by omega) (by omega) l
    · intro _ _; rw [step_params]; exact h.f4 (by omega) (by omega)
    · intro _ l
      simp [step, stepActive, onActive, Src.read, h.f2 (by omega) (by omega) l]
  · simp [epoch, ep]
  · simp [mu, Wf]

theorem g215 (ar : Arith) (s : State) (h : Inv 215 s) : Good ar 215 s := by
  refine good_next ar k215 rfl (by omega) ⟨?_, ?_, ?_⟩
  · inv_split h
    · intro _ _ l; rw [fr32 ar _ _ rfl, step_params]; exact h.f2 (by omega) (by omega) l
    · intro _ _; rw [step_params]; exact h.f4 (by omega) (by omega)
    · intro _ l
      simp [step, stepActive, onActive, Src.read, h.f5 rfl l]
  · simp [epoch, ep]
  · simp [mu, Wf]

theorem g216 (ar : Arith) (s : State) (h : Inv 216 s) : Good ar 216 s := by
  refine good_next ar k216 rfl (by omega) ⟨?_, ?_, ?_⟩
  · inv_split h
    · intro _ _; rw [step_params]; exact h.f4 (by omega) (by omega)
    · intro _ l
      simp [step, stepActive, onActive, Src.read, h.f6 rfl l, h.f2 (by omega) (by omega) l]
  · simp [epoch, ep]
  · simp [mu, Wf]

theorem g217 (ar : Arith) (s : State) (h : Inv 217 s) : Good ar 217 s := by
  refine good_next ar k217 rfl (by omega) ⟨?_, ?_, ?_⟩
  · inv_split h
    · intro _ _; rw [step_params]; exact h.f4 (by omega) (by omega)
    · intro _ _ l
      simp [step, stepActive, onActive, Src.read, h.f7 rfl l, Kv]
  · simp [epoch, ep]
  · simp [mu, Wf]

theorem g254 (ar : Arith) (s : State) (h : Inv 254 s) : Good ar 254 s := by
  refine good_next ar k254 rfl (by omega) ⟨?_, ?_, ?_⟩
  · inv_split h
    · intro _ _; rw [step_params]; exact h.f4 (by omega) (by omega)
    · intro _ _ l; rw [fr32 ar _ _ rfl, step_params]; exact h.f8 (by omega) (by omega) l
    · intro _ _ l
      simp [step, stepActive, onActive, Src.read]
  · simp [epoch, ep]
  · simp [mu, Wf]

theorem g289 (ar : Arith) (s : State) (h : Inv 289 s) : Good ar 289 s := by
  have e : FpEq s (step ar (mov_b32 ⟨332⟩ (.reg ⟨301⟩)) s) := fpEq_of ar _ s rfl
  have h' := h.frame e
  have hc : cnt (step ar (mov_b32 ⟨332⟩ (.reg ⟨301⟩)) s) = 0 := h'.f9 (by omega) (by omega) 0
  have hk := Kv_pos _ (h'.f4 (by omega) (by omega))
  have hlt := (Kv s.params).isLt
  refine good_next ar k289 rfl (by omega) ⟨?_, ?_, ?_⟩
  · inv_split h
    · intro _ _; exact h'.f4 (by omega) (by omega)
    · intro _ _ l; exact h'.f8 (by omega) (by omega) l
    · intro _ _ l; rw [hc]; exact h'.f9 (by omega) (by omega) l
    · intro _ _; rw [hc]; exact hk
  · simp [epoch, ep, hc]
  · simp only [mu, Wf, hc, e.par]; simp; omega

theorem g390 (ar : Arith) (s : State) (h : Inv 390 s) : Good ar 390 s := by
  have hp := step_params ar (add_s32 ⟨333⟩ (.reg ⟨333⟩) (.imm 1)) s
  have eff : ∀ l, ((step ar (add_s32 ⟨333⟩ (.reg ⟨333⟩) (.imm 1)) s).warp l).r32 ⟨333⟩ =
      cnt s + 1 := by
    intro l
    simp [step, stepActive, onActive, Src.read, h.f10 (by omega) (by omega) l]
  have hc : cnt (step ar (add_s32 ⟨333⟩ (.reg ⟨333⟩) (.imm 1)) s) = cnt s + 1 := eff 0
  have h11 := h.f11 (by omega) (by omega)
  have hlt := (Kv s.params).isLt
  have hn : (cnt s + 1).toNat = (cnt s).toNat + 1 := by
    rw [BitVec.toNat_add]; simp; omega
  refine good_next ar k390 rfl (by omega) ⟨?_, ?_, ?_⟩
  · inv_split h
    · intro _ _; rw [hp]; exact h.f4 (by omega) (by omega)
    · intro _ _ l; rw [fr32 ar _ _ rfl, hp]; exact h.f8 (by omega) (by omega) l
    · intro _ _ l; rw [eff l, hc]
    · intro _ _; rw [hc, hn, hp]; omega
  · simp only [epoch, hc, hn, hp]; simp [ep]; omega
  · simp only [mu, hc, hn, hp]; simp [Wf]; omega

theorem g396 (ar : Arith) (s : State) (h : Inv 396 s) : Good ar 396 s := by
  have hp := step_params ar (setp_ne_b32 ⟨14⟩ (.reg ⟨9⟩) (.reg ⟨333⟩)) s
  have hc : cnt (step ar (setp_ne_b32 ⟨14⟩ (.reg ⟨9⟩) (.reg ⟨333⟩)) s) = cnt s :=
    fr32 ar _ ⟨333⟩ rfl s 0
  refine good_next ar k396 rfl (by omega) ⟨?_, ?_, ?_⟩
  · inv_split h
    · intro _ _; rw [hp]; exact h.f4 (by omega) (by omega)
    · intro _ _ l; rw [fr32 ar _ _ rfl, hp]; exact h.f8 (by omega) (by omega) l
    · intro _ _ l; rw [fr32 ar _ _ rfl, hc]; exact h.f10 (by omega) (by omega) l
    · intro _ _; rw [hc, hp]; exact h.f12 (by omega) (by omega)
    · intro _ l
      rw [hc, hp]
      simp [step, stepActive, onActive, Src.read, h.f8 (by omega) (by omega) l,
        h.f10 (by omega) (by omega) l]
  · simp only [epoch, hc, hp]; simp [ep]
  · simp only [mu, hc, hp]; simp [Wf]

theorem g397 (ar : Arith) (s : State) (h : Inv 397 s) : Good ar 397 s := by
  have hctl := control_guard_bra ⟨14⟩ ⟨3⟩ s.warp _ (h.f13 rfl)
  have h12 := h.f12 (by omega) (by omega)
  have h4 := h.f4 (by omega) (by omega)
  cases hb : (Kv s.params != cnt s) with
  | true =>
    rw [hb] at hctl
    have hne : Kv s.params ≠ cnt s := by simpa using hb
    have hne' : (Kv s.params).toNat ≠ (cnt s).toNat := fun e => hne (BitVec.eq_of_toNat_eq e)
    refine good_jump ar k397 hctl lbl3 (by omega) ⟨?_, ?_, ?_⟩
    · inv_split h
      · intro _ _ l; exact h.f8 (by omega) (by omega) l
      · intro _ _ l; exact h.f10 (by omega) (by omega) l
    · simp [epoch, ep]
    · simp [mu, Wf]; omega
  | false =>
    rw [hb] at hctl
    have heq : Kv s.params = cnt s := by simpa using hb
    have hs : step ar (guard ⟨14⟩ (bra ⟨3⟩)) s = s := rfl
    refine good_next' ar k397 hctl (by omega) ?_
    rw [hs]
    refine ⟨?_, ?_, ?_⟩
    · inv_split h
    · simp [epoch, ep, Nit_of_false h4, heq]
    · simp [mu, Wf]

theorem g208 (ar : Arith) (s : State) (h : Inv 208 s) : Good ar 208 s := by
  have hctl := control_guard_bra ⟨4⟩ ⟨4⟩ s.warp _ (h.f3 (by omega) (by omega))
  cases hb : (X s.params).slt 32 with
  | true =>
    rw [hb] at hctl
    refine good_jump ar k208 hctl lbl4 (by omega) ⟨?_, ?_, ?_⟩
    · inv_split h
    · simp [epoch, ep, Nit_of_true hb]
    · simp [mu, Wf]
  | false =>
    rw [hb] at hctl
    have hs : step ar (guard ⟨4⟩ (bra ⟨4⟩)) s = s := rfl
    refine good_next' ar k208 hctl (by omega) ?_
    rw [hs]
    refine ⟨?_, ?_, ?_⟩
    · inv_split h
      intro _ _ l; exact h.f2 (by omega) (by omega) l
    · simp [epoch, ep]
    · simp [mu, Wf]

theorem gbar (ar : Arith) (a : Nat) (s : State) (h : Inv a s) (hk : moeGemm2[a]? = some (bar_sync 0))
    (ha : a = 153 ∨ a = 296 ∨ a = 333 ∨ a = 359 ∨ a = 408 ∨ a = 515) : Good ar a s := by
  refine good_bar ar hk (by omega) ⟨h.next (by unfold notLo; omega) (by omega), ?_, ?_⟩
  · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [epoch, ep] <;> omega
  · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mu, Wf]

theorem g538 (ar : Arith) (s : State) (h : Inv 538 s) : Good ar 538 s := by
  have e := fpEq_of ar (guard ⟨22⟩ (st_global_v4_b32 ⟨⟨56⟩, 0⟩ #v[⟨211⟩, ⟨212⟩, ⟨213⟩, ⟨214⟩])) s rfl
  have hp1 : P1 s = true := h.g13 (by omega) (by omega)
  refine good_next ar k538 rfl (by omega) ⟨?_, ?_, ?_⟩
  · refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intros; omega)
  · unfold epoch
    rw [e.zf, e.cnt, e.par]
    simp [ep, zf, hp1]
  · simp [mu, Wf]

theorem g540 (ar : Arith) (s : State) : Good ar 540 s :=
  ⟨⟨540, Status.done⟩, s, warpStep_stop k540 (control_ret _), by simp [mu]⟩

theorem good (ar : Arith) (a : Nat) (s : State) (h0 : Inv a s ∧ U a s) : Good ar a s := by
  obtain ⟨h, hU⟩ := h0
  by_cases hsp : spList.contains a = true
  · simp [spList] at hsp
    rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact e0 ar s hU
    · exact e1 ar s hU
    · exact e2 ar s hU
    · exact e3 ar s hU
    · exact e4 ar s hU
    · exact e5 ar s hU
    · exact e6 ar s hU
    · exact e7 ar s hU
    · exact e8 ar s hU
    · exact e9 ar s hU
    · exact e10 ar s hU
    · exact e11 ar s hU
    · exact e12 ar s hU
    · exact e13 ar s hU
    · exact g20 ar s h
    · exact g101 ar s h
    · exact g102 ar s h
    · exact gbar ar _ s h k153 (by omega)
    · exact g208 ar s h
    · exact g214 ar s h
    · exact g215 ar s h
    · exact g216 ar s h
    · exact g217 ar s h
    · exact g254 ar s h
    · exact g289 ar s h
    · exact gbar ar _ s h k296 (by omega)
    · exact gbar ar _ s h k333 (by omega)
    · exact gbar ar _ s h k359 (by omega)
    · exact g390 ar s h
    · exact g396 ar s h
    · exact g397 ar s h
    · exact gbar ar _ s h k408 (by omega)
    · exact gbar ar _ s h k515 (by omega)
    · exact g538 ar s h
    · exact g540 ar s
  · have hlt := h.lt
    have hk : moeGemm2[a]? = some moeGemm2[a] :=
      List.getElem?_eq_getElem (by rw [moeGemm2_length]; exact hlt)
    have hc := chkA_get hk
    simp only [chkA, Bool.and_eq_true, Bool.or_eq_true, hsp] at hc
    have hc1 := hc.1.resolve_left (by decide)
    simp [spList] at hsp
    have e := fpEq_of ar _ s hc1.2
    exact good_next ar hk hc1.1 (by omega) ⟨(h.frame e).next (by unfold notLo; omega) (by omega),
      epoch_next e (by unfold notEdge; omega), mu_next e (by unfold notEdge; omega) hlt⟩

theorem bar_of_sync {a : Nat} {w : WarpState} (h : atSync moeGemm2 a w) :
    a = 153 ∨ a = 296 ∨ a = 333 ∨ a = 359 ∨ a = 408 ∨ a = 515 := by
  obtain ⟨i, hk, hc⟩ := h
  have h1 := chkA_get hk
  have h2 := control_sync_isBar i w hc
  simp only [chkA, Bool.and_eq_true, Bool.or_eq_true, h2, Bool.not_true] at h1
  simpa [barList] using h1.2

theorem ep_bar {a : Nat} {s : State} (h : Inv a s)
    (ha : a = 153 ∨ a = 296 ∨ a = 333 ∨ a = 359 ∨ a = 408 ∨ a = 515) :
    (a = 153 ∧ epoch a s = 0) ∨
    (a = 296 ∧ epoch a s = 1 + 3 * (cnt s).toNat ∧ (cnt s).toNat < Nit s.params) ∨
    (a = 333 ∧ epoch a s = 2 + 3 * (cnt s).toNat ∧ (cnt s).toNat < Nit s.params) ∨
    (a = 359 ∧ epoch a s = 3 + 3 * (cnt s).toNat ∧ (cnt s).toNat < Nit s.params) ∨
    (a = 408 ∧ epoch a s = 1 + 3 * Nit s.params) ∨
    (a = 515 ∧ epoch a s = 2 + 3 * Nit s.params) := by
  have hN : 290 ≤ a → a ≤ 390 → (cnt s).toNat < Nit s.params := by
    intro h1 h2
    rw [Nit_of_false (h.f4 (by omega) (by omega))]
    exact h.f11 h1 h2
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · left; exact ⟨rfl, by simp [epoch, ep]⟩
  · right; left; exact ⟨rfl, by simp [epoch, ep], hN (by omega) (by omega)⟩
  · right; right; left; exact ⟨rfl, by simp [epoch, ep], hN (by omega) (by omega)⟩
  · right; right; right; left; exact ⟨rfl, by simp [epoch, ep], hN (by omega) (by omega)⟩
  · right; right; right; right; left; exact ⟨rfl, by simp [epoch, ep]⟩
  · right; right; right; right; right; exact ⟨rfl, by simp [epoch, ep]⟩

theorem align (a : Nat) (s : State) (a' : Nat) (s' : State) (h : Inv a s ∧ U a s)
    (h' : Inv a' s' ∧ U a' s')
    (hp : s.params = s'.params) (hs : atSync moeGemm2 a s.warp)
    (hs' : atSync moeGemm2 a' s'.warp) (he : epoch a s = epoch a' s') : a = a' := by
  have h1 := ep_bar h.1 (bar_of_sync hs)
  have h2 := ep_bar h'.1 (bar_of_sync hs')
  rw [← hp] at h2
  omega

end TA

/-- termination certificate of kernel A -/
def certA (ar : Arith) : TCert ar moeGemm2 where
  inv := fun a s => TA.Inv a s ∧ TA.U a s
  epoch := TA.epoch
  mu := TA.mu
  inv_stable := fun _ _ _ _ h => ⟨⟨h.1.lt, h.1.f1, h.1.f2, h.1.f3, h.1.f4, h.1.f5, h.1.f6, h.1.f7,
    h.1.f8, h.1.f9, h.1.f10, h.1.f11, h.1.f12, h.1.f13, h.1.g13⟩,
    ⟨h.2.u0, h.2.u1, h.2.u2, h.2.u3, h.2.u4, h.2.u5, h.2.u6, h.2.u7, h.2.u8, h.2.u9, h.2.u10,
      h.2.u11, h.2.u12⟩⟩
  epoch_stable := fun _ _ _ _ => rfl
  mu_stable := fun _ _ _ _ => rfl
  ok := fun s => ∀ l, (s.warp l).special SpecialReg.ctaidX = (s.warp 0).special SpecialReg.ctaidX
  init := fun s hs => ⟨TA.Inv.early s (by omega), by
    refine ⟨fun _ => hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intros; omega)⟩
  epoch_init := fun s => TA.epoch_lo s (by omega)
  step := TA.good ar
  align := TA.align

theorem moeGemm2_terminates' : TerminatesA := fun ar _ _ _ _ start hv =>
  (certA ar).gterminates start (fun k w l => by
    show (start.warp k w l).special SpecialReg.ctaidX = (start.warp k w 0).special SpecialReg.ctaidX
    rw [(hv k w l).2.1, (hv k w 0).2.1])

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

theorem storeWarp_congr {w : Nat} (act : Fin 32 → Bool) (w1 w2 : WarpState)
    (addrOf : LaneState → BitVec w) (src : Vector Reg32 4) (mem : Mem w)
    (h1 : ∀ l, addrOf (w1 l) = addrOf (w2 l))
    (h2 : ∀ l, readRegs w1 l src = readRegs w2 l src) :
    storeWarp act w1 addrOf src mem = storeWarp act w2 addrOf src mem := by
  unfold storeWarp
  congr 1
  funext m l
  rw [h1, h2]

theorem ldmatrixValue_congr (trans : Bool) (addr : Addr 32) (sh : SharedMem) (w1 w2 : WarpState)
    (h : ∀ l, (w1 l).r32 addr.base = (w2 l).r32 addr.base) (l : Fin 32) (k : Nat) :
    ldmatrixValue trans addr sh w1 l k = ldmatrixValue trans addr sh w2 l k := by
  simp only [ldmatrixValue, ldmatrixRowAddr, Addr.read, h]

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
  | setp_lt_s32 _ a b | setp_gt_s32 _ a b | setp_ne_b32 _ a b | setp_eq_b32 _ a b =>
      a.ok e32 && b.ok e32
  | mad_wide_u32 _ a b _ | mad_wide_s32 _ a b _ => a.ok e32 && b.ok e32
  | mad_lo_s32 _ a b c | bfe_u32 _ a b c | bfe_s32 _ a b c => a.ok e32 && b.ok e32 && c.ok e32
  | cvt_s64_s32 _ a | cvt_rn_f16_f32 _ a | cvt_u64_u32 _ a => a.ok e32
  | shl_b64 _ _ b => b.ok e32
  | selp_b32 _ a b _ => a.ok e32 && b.ok e32
  | mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops =>
      vok e32 ops.a && vok e32 ops.b && vok e32 ops.c
  | ld_shared_v4_b32 _ addr | ldmatrix_sync_aligned_m8n8_x4_shared_b16 _ addr
  | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 _ addr => !e32 addr.base
  | st_shared_v4_b32 addr src => !e32 addr.base && vok e32 src
  | st_global_v4_b32 _ src => vok e32 src
  | cp_async_cg_shared_global dst _ sz => !e32 dst.base && sz.ok e32
  | st_shared_v4_b16 addr src =>
      !e32 addr.base && !e16 src[0] && !e16 src[1] && !e16 src[2] && !e16 src[3]
  | ld_shared_v2_b32 _ addr => !e32 addr.base
  | mul_f32 _ a b | cvt_rn_f16x2_f32 _ a b => a.ok e32 && b.ok e32
  | cvt_f32_f16 _ a => a.ok e16
  | st_shared_v2_b32 addr src => !e32 addr.base && !e32 src[0] && !e32 src[1]
  | atom_global_gpu_acq_rel_add_noftz_f16x2 _ _ _ | mul_hi_s32 _ _ _
  | sub_f32 _ _ _ | max_f32 _ _ _ | div_full_f32 _ _ _ | fma_rn_f32 _ _ _ _
  | ex2_approx_ftz_f32 _ _
  | ld_global_v4_b32 _ _ | st_shared_b32 _ _
  | shfl_sync_bfly_b32 _ _ _ _ _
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
    rw [ea, h.shared]
    exact LaneEq.set32 (LaneEq.set32 (LaneEq.set32 (LaneEq.set32 hl rfl) rfl) rfl) rfl
  | st_shared_v4_b32 addr src =>
    intro act s t hs h
    simp only [Instr.safe, Bool.and_eq_true, Bool.not_eq_true'] at hs
    simp only [stepActive]
    refine ⟨h.lane, ?_, h.global, h.async, h.params⟩
    simp only [h.shared]
    exact storeWarp_congr _ _ _ _ _ _
      (fun l => by simp only [Addr.read, (h.lane l).r32 _ hs.1])
      (fun l => readRegs_congr src _ _ l (h.lane l).r32 hs.2)
  | st_global_v4_b32 addr src =>
    intro act s t hs h
    simp only [Instr.safe] at hs
    simp only [stepActive]
    refine ⟨h.lane, h.shared, ?_, h.async, h.params⟩
    simp only [h.global]
    exact storeWarp_congr _ _ _ _ _ _
      (fun l => by simp only [Addr.read, (h.lane l).r64])
      (fun l => readRegs_congr src _ _ l (h.lane l).r32 hs)
  | ldmatrix_sync_aligned_m8n8_x4_shared_b16 dst addr =>
    intro act s t hs h
    simp only [Instr.safe, Bool.not_eq_true'] at hs
    simp only [stepActive]
    refine StEq.onAct h (fun l => ?_)
    have hv := ldmatrixValue_congr false addr t.shared s.warp t.warp (fun l => (h.lane l).r32 _ hs) l
    simp only [stepLdmatrix, h.shared, hv]
    exact LaneEq.set32 (LaneEq.set32 (LaneEq.set32 (LaneEq.set32 (h.lane l) rfl) rfl) rfl) rfl
  | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 dst addr =>
    intro act s t hs h
    simp only [Instr.safe, Bool.not_eq_true'] at hs
    simp only [stepActive]
    refine StEq.onAct h (fun l => ?_)
    have hv := ldmatrixValue_congr true addr t.shared s.warp t.warp (fun l => (h.lane l).r32 _ hs) l
    simp only [stepLdmatrix, h.shared, hv]
    exact LaneEq.set32 (LaneEq.set32 (LaneEq.set32 (LaneEq.set32 (h.lane l) rfl) rfl) rfl) rfl
  | cp_async_cg_shared_global dst src sz =>
    intro act s t hs h
    simp only [Instr.safe, Bool.and_eq_true, Bool.not_eq_true'] at hs
    simp only [stepActive]
    refine ⟨h.lane, h.shared, h.global, ?_, h.params⟩
    funext l
    simp only [onActive, h.async, h.global, startCopy, Addr.read, (h.lane l).r32 _ hs.1,
      (h.lane l).r64, Src.rc32 (h.lane l) sz hs.2]
  | cp_async_commit_group =>
    intro act s t _ h
    simp only [stepActive]
    exact ⟨h.lane, h.shared, h.global, by simp only [h.async], h.params⟩
  | cp_async_wait_group n =>
    intro act s t _ h
    simp only [stepActive]
    exact ⟨h.lane, by simp only [h.async, h.shared], h.global, by simp only [h.async], h.params⟩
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
  | ld_global_b32 dst addr =>
    intro act s t _ h
    simp only [stepActive]
    refine StEq.onAct h (fun l => ?_)
    have hl := h.lane l
    exact LaneEq.set32 hl (by rw [h.global, hl.r64])
  | ld_shared_v2_b32 dst addr =>
    intro act s t hs h
    simp only [Instr.safe, Bool.not_eq_true'] at hs
    simp only [stepActive]
    refine StEq.onAct h (fun l => ?_)
    have hl := h.lane l
    have ea : addr.read (s.warp l).r32 = addr.read (t.warp l).r32 := by
      simp only [Addr.read, hl.r32 _ hs]
    rw [ea, h.shared]
    exact LaneEq.set32 (LaneEq.set32 hl rfl) rfl
  | st_shared_v4_b16 addr src =>
    intro act s t hs h
    simp only [Instr.safe, Bool.and_eq_true, Bool.not_eq_true'] at hs
    simp only [stepActive]
    refine ⟨h.lane, ?_, h.global, h.async, h.params⟩
    simp only [h.shared]
    unfold storeLanes
    congr 1
    funext m l
    have hl := h.lane l
    simp only [Addr.read, hl.r32 _ hs.1.1.1.1, hl.r16 _ hs.1.1.1.2, hl.r16 _ hs.1.1.2,
      hl.r16 _ hs.1.2, hl.r16 _ hs.2]
  | ld_global_b16 dst addr =>
    intro act s t _ h
    simp only [stepActive]
    refine StEq.onAct h (fun l => ?_)
    have hl := h.lane l
    exact LaneEq.set16 hl (by rw [h.global, hl.r64])
  | st_shared_v2_b32 addr src =>
    intro act s t hs h
    simp only [Instr.safe, Bool.and_eq_true, Bool.not_eq_true'] at hs
    simp only [stepActive]
    refine ⟨h.lane, ?_, h.global, h.async, h.params⟩
    simp only [h.shared]
    unfold storeLanes
    congr 1
    funext m l
    have hl := h.lane l
    simp only [Addr.read, hl.r32 _ hs.1.1, hl.r32 _ hs.1.2, hl.r32 _ hs.2]
  | atom_global_gpu_acq_rel_add_noftz_f16x2 _ _ _ | mul_hi_s32 _ _ _
  | sub_f32 _ _ _ | max_f32 _ _ _ | div_full_f32 _ _ _ | fma_rn_f32 _ _ _ _
  | ex2_approx_ftz_f32 _ _
  | ld_global_v4_b32 _ _ | st_shared_b32 _ _
  | shfl_sync_bfly_b32 _ _ _ _ _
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
  ⟨37, 36, 129, 13, 182, 163, 233, 303, 361, 362⟩,
  ⟨35, 34, 130, 14, 183, 163, 232, 304, 361, 363⟩,
  ⟨33, 32, 131, 15, 184, 163, 231, 305, 361, 364⟩,
  ⟨31, 30, 132, 16, 185, 163, 230, 306, 361, 365⟩,
  ⟨29, 28, 135, 17, 186, 164, 229, 307, 366, 367⟩,
  ⟨27, 26, 136, 18, 187, 164, 228, 308, 366, 368⟩,
  ⟨25, 24, 137, 19, 188, 164, 227, 309, 366, 369⟩,
  ⟨23, 22, 138, 20, 189, 164, 226, 310, 366, 370⟩,
  ⟨21, 20, 133, 24, 191, 174, 225, 311, 372, 373⟩,
  ⟨19, 18, 134, 25, 192, 174, 224, 312, 372, 374⟩,
  ⟨17, 16, 139, 26, 193, 174, 223, 313, 372, 375⟩,
  ⟨15, 14, 140, 27, 194, 174, 222, 314, 372, 376⟩,
  ⟨13, 12, 141, 28, 195, 175, 221, 315, 377, 378⟩,
  ⟨11, 10, 142, 29, 196, 175, 220, 316, 377, 379⟩,
  ⟨9, 8, 143, 30, 197, 175, 219, 317, 377, 380⟩,
  ⟨7, 6, 144, 31, 198, 175, 218, 318, 377, 381⟩]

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
  else if a ≤ 397 then CS.halves
  else CS.none

def Chan.xof (c : Chan) (st : CS) : Nat :=
  match st with
  | CS.f1 => c.x1
  | _ => c.x0

/-- a `mov.u32 r, 0` of kernel A at instruction `pc` directly before a `ld.global.b32 r` -/
structure Dead where
  pc : Nat
  r : Nat
  deriving DecidableEq

def deads : List Dead :=
  [⟨9, 43⟩, ⟨58, 49⟩, ⟨60, 50⟩, ⟨62, 51⟩, ⟨64, 52⟩, ⟨66, 53⟩, ⟨68, 54⟩, ⟨70, 55⟩, ⟨72, 56⟩, ⟨74, 57⟩, ⟨76, 58⟩, ⟨93, 59⟩]

/-- register `r` of kernel A holds 0 in all lanes at the instructions `lo < a ≤ 289`:
instruction `lo` writes 0 into it, instruction `q` (not in kernel B) writes 0 again -/
structure Zero where
  r : Nat
  lo : Nat
  q : Nat
  deriving DecidableEq

def zeros : List Zero := [
  ⟨301, 176, 255⟩,
  ⟨302, 177, 259⟩,
  ⟨303, 178, 260⟩,
  ⟨304, 179, 261⟩,
  ⟨305, 180, 262⟩,
  ⟨306, 181, 263⟩,
  ⟨307, 182, 264⟩,
  ⟨308, 183, 265⟩,
  ⟨309, 184, 266⟩,
  ⟨310, 185, 267⟩,
  ⟨311, 186, 268⟩,
  ⟨312, 187, 269⟩,
  ⟨313, 188, 270⟩,
  ⟨314, 189, 271⟩,
  ⟨315, 190, 272⟩,
  ⟨316, 191, 273⟩,
  ⟨317, 192, 274⟩,
  ⟨318, 193, 275⟩,
  ⟨319, 194, 276⟩,
  ⟨320, 195, 277⟩,
  ⟨321, 196, 278⟩,
  ⟨322, 197, 279⟩,
  ⟨323, 198, 280⟩,
  ⟨324, 199, 281⟩,
  ⟨325, 200, 282⟩,
  ⟨326, 201, 283⟩,
  ⟨327, 202, 284⟩,
  ⟨328, 203, 285⟩,
  ⟨329, 204, 286⟩,
  ⟨330, 205, 287⟩,
  ⟨331, 206, 288⟩,
  ⟨332, 207, 289⟩]

def Zero.on (z : Zero) (a : Nat) : Bool := decide (z.lo < a) && decide (a ≤ 289)

inductive Kind where
  | gen
  | wait
  | dmov (d : Dead)
  | ldg (d : Dead)
  | unpack (c : Chan) (st : CS)
  | pack (c : Chan)
  | ldm (dB : Vector Reg32 4)
  | zmov (z : Zero)

def ldms : List (Nat × Vector Reg32 4) := [
  (163, #v[⟨129⟩, ⟨130⟩, ⟨131⟩, ⟨132⟩]),
  (164, #v[⟨135⟩, ⟨136⟩, ⟨137⟩, ⟨138⟩]),
  (174, #v[⟨133⟩, ⟨134⟩, ⟨139⟩, ⟨140⟩]),
  (175, #v[⟨141⟩, ⟨142⟩, ⟨143⟩, ⟨144⟩]),
  (361, #v[⟨129⟩, ⟨130⟩, ⟨131⟩, ⟨132⟩]),
  (366, #v[⟨135⟩, ⟨136⟩, ⟨137⟩, ⟨138⟩]),
  (372, #v[⟨133⟩, ⟨134⟩, ⟨139⟩, ⟨140⟩]),
  (377, #v[⟨141⟩, ⟨142⟩, ⟨143⟩, ⟨144⟩])]

def kind (a : Nat) : Kind :=
  if a == 295 || a == 358 then Kind.wait else
  match deads.find? (fun d => d.pc == a) with
  | some d => Kind.dmov d
  | none =>
  match deads.find? (fun d => d.pc + 1 == a) with
  | some d => Kind.ldg d
  | none =>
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
  | none =>
  match zeros.find? (fun z => z.q == a) with
  | some z => Kind.zmov z
  | none => Kind.gen

def rem (a : Nat) : Bool :=
  match kind a with
  | Kind.wait | Kind.unpack _ _ | Kind.pack _ | Kind.dmov _ | Kind.zmov _ => true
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

theorem B_eq : moeGemm2B = optFrom 0 moeGemm2 := by rfl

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

theorem B_get {a : Nat} {i : Instr} (h : moeGemm2[a]? = some i) (hr : rem a = false) :
    moeGemm2B[f a]? = some (rep a i) := by
  have := optFrom_get moeGemm2 0 a i h (by simpa using hr)
  rw [B_eq]
  simpa [f] using this

theorem moeGemm2B_length : moeGemm2B.length = 447 := by decide +kernel

theorem f_end : f 541 = 447 := by decide +kernel

end OPT

namespace OPT

/-! ## the relation between a warp of A and a warp of B -/

def link (c : Chan) (st : CS) (sA sB : State) : Prop :=
  match st with
  | CS.none => True
  | CS.f0 => ∀ l, (sA.warp l).r32 ⟨c.x0⟩ = (sB.warp l).r32 ⟨c.p⟩
  | CS.f1 => ∀ l, (sA.warp l).r32 ⟨c.x1⟩ = (sB.warp l).r32 ⟨c.p⟩
  | CS.halves => ∀ l, (sA.warp l).r16 ⟨c.hi⟩ ++ (sA.warp l).r16 ⟨c.lo⟩ = (sB.warp l).r32 ⟨c.p⟩
  | CS.agree => ∀ l, (sA.warp l).r32 ⟨c.p⟩ = (sB.warp l).r32 ⟨c.p⟩

def d16 (r : Reg16) : Bool := decide (6 ≤ r.id) && decide (r.id ≤ 37)

def d32 (r : Reg32) : Bool :=
  (chans.any fun c => r.id == c.p || r.id == c.x0 || r.id == c.x1) ||
  deads.any fun d => r.id == d.r

def dyn (a : Nat) (r : Reg32) : Bool :=
  (chans.any fun c => (r.id == c.p && c.st a != CS.agree) || r.id == c.x0 || r.id == c.x1) ||
  deads.any fun d => r.id == d.r && a == d.pc + 1

def asyncRange (a : Nat) : Bool :=
  (decide (153 ≤ a) && decide (a ≤ 295)) || (decide (358 ≤ a) && decide (a ≤ 397))

/-- the register of a removed `mov` is equal in A and B, but not directly after the `mov` -/
def DL (a : Nat) (sA sB : State) : Prop :=
  ∀ d ∈ deads, a ≠ d.pc + 1 → ∀ l, (sA.warp l).r32 ⟨d.r⟩ = (sB.warp l).r32 ⟨d.r⟩

/-- relation between the state of a warp of A at instruction `a` and of the same warp of B -/
structure Rs (a : Nat) (sA sB : State) : Prop where
  eq : StEq d16 d32 sA sB
  links : ∀ c ∈ chans, link c (c.st a) sA sB
  dl : DL a sA sB
  asy : asyncRange a = true → ∀ l, (sA.async l).groups.length ≤ 2

theorem StEq.mono {e16 : Reg16 → Bool} {e32 e32' : Reg32 → Bool} {s t : State}
    (hm : ∀ r, e32 r = false → e32' r = false) (h : StEq e16 e32' s t) : StEq e16 e32 s t :=
  ⟨fun l => ⟨(h.lane l).r16, fun r hr => (h.lane l).r32 r (hm r hr), (h.lane l).r64,
    (h.lane l).special, (h.lane l).pred⟩, h.shared, h.global, h.async, h.params⟩

theorem dyn_le (a : Nat) (r : Reg32) (h : d32 r = false) : dyn a r = false := by
  simp only [d32, dyn, Bool.or_eq_false_iff, List.any_eq_false] at h ⊢
  refine ⟨fun c hc => ?_, fun d hd => ?_⟩
  · have := h.1 c hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, not_or] at this ⊢
    exact ⟨⟨fun h1 => this.1.1 h1.1, this.1.2⟩, this.2⟩
  · have := h.2 d hd
    simp only [Bool.and_eq_true, not_and]
    intro h1; exact absurd h1 this

theorem dyn_of {a : Nat} {sA sB : State} (h : StEq d16 d32 sA sB)
    (hl : ∀ c ∈ chans, link c (c.st a) sA sB) (hd : DL a sA sB) : StEq d16 (dyn a) sA sB := by
  refine ⟨fun l => ⟨(h.lane l).r16, fun r hr => ?_, (h.lane l).r64, (h.lane l).special,
    (h.lane l).pred⟩, h.shared, h.global, h.async, h.params⟩
  cases hd32 : d32 r with
  | false => exact (h.lane l).r32 r hd32
  | true =>
    simp only [d32, Bool.or_eq_true, List.any_eq_true] at hd32
    simp only [dyn, Bool.or_eq_false_iff, List.any_eq_false] at hr
    rcases hd32 with ⟨c, hc, hcr⟩ | ⟨d, hdm, hdr⟩
    · have hx := hr.1 c hc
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
    · have hx := hr.2 d hdm
      simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hx hdr
      have er : r = ⟨d.r⟩ := by cases r; simp only at hdr; rw [hdr]
      rw [er]; exact hd d hdm (hx hdr) l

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

def keepD (a a' : Nat) (d : Dead) : Bool := a' == d.pc + 1 || a != d.pc + 1

def compatD (a a' : Nat) : Bool := deads.all fun d => keepD a a' d

def frameD (i : Instr) : Bool := deads.all fun d => !i.wr32 ⟨d.r⟩

theorem DL.keep {a a' : Nat} {sA sB : State} (h : DL a sA sB) (hc : compatD a a' = true) :
    DL a' sA sB := by
  intro d hm hne l
  have hk := List.all_eq_true.1 hc d hm
  simp only [keepD, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hk
  exact h d hm (hk.resolve_left hne) l

theorem DL.stepA (ar : Arith) (i : Instr) {a : Nat} {sA sB : State} (h : DL a sA sB)
    (hf : frameD i = true) : DL a (step ar i sA) sB := by
  intro d hm hne l
  have hw := List.all_eq_true.1 hf d hm
  simp only [Bool.not_eq_true'] at hw
  rw [fr32 ar i _ hw]; exact h d hm hne l

theorem DL.stepB (ar : Arith) (i : Instr) {a : Nat} {sA sB : State} (h : DL a sA sB)
    (hf : frameD i = true) : DL a sA (step ar i sB) := by
  intro d hm hne l
  have hw := List.all_eq_true.1 hf d hm
  simp only [Bool.not_eq_true'] at hw
  rw [fr32 ar i _ hw]; exact h d hm hne l

theorem Rs.weaken {a a' : Nat} {sA sB : State} (h : Rs a sA sB) (hc : compat a a' = true)
    (hd : compatD a a' = true) (ha : asyncRange a' = true → asyncRange a = true) : Rs a' sA sB :=
  ⟨h.eq, fun c hm => keep_link (List.all_eq_true.1 hc c hm) (h.links c hm), h.dl.keep hd,
    fun h' => h.asy (ha h')⟩

def frameOK (i : Instr) : Bool := chans.all fun c => fAok c i

def isWait2 (i : Instr) : Bool :=
  match i with
  | cp_async_wait_group n => n == 2
  | _ => false

theorem isWait2_eq {i : Instr} (h : isWait2 i = true) : i = cp_async_wait_group 2 := by
  unfold isWait2 at h
  split at h
  · simp only [beq_iff_eq] at h; rw [h]
  · cases h

def asyncOK (a a' : Nat) (i : Instr) : Bool :=
  !asyncRange a' || (asyncRange a && i.noCommit) || isWait2 i

/-- step of an instruction that is the same in A and in B -/
theorem gen_step (ar : Arith) {a : Nat} {i : Instr} {sA sB : State} (hR : Rs a sA sB)
    (hsafe : i.safe d16 (dyn a) = true) (hfr : frameOK i = true) (hfd : frameD i = true)
    (hcompat : compat a (a + 1) = true) (hcd : compatD a (a + 1) = true)
    (hasy : asyncOK a (a + 1) i = true) :
    Rs (a + 1) (step ar i sA) (step ar i sB) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact StEq.mono (dyn_le a) (stepActive_congr ar i _ _ _ hsafe (dyn_of hR.eq hR.links hR.dl))
  · intro c hm
    have hf := List.all_eq_true.1 hfr c hm
    have hk := List.all_eq_true.1 hcompat c hm
    have hf' := hf
    simp only [fAok, Bool.and_eq_true, Bool.not_eq_true'] at hf'
    exact keep_link hk (link_stepB ar c _ i (link_stepA ar c _ i (hR.links c hm) hf) hf'.1.1.2)
  · exact ((hR.dl.stepA ar i hfd).stepB ar i hfd).keep hcd
  · intro h' l
    simp only [asyncOK, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hasy
    rcases hasy with (h1 | h1) | h1
    · rw [h1] at h'; cases h'
    · exact Nat.le_trans (groups_le ar i _ sA l h1.2) (hR.asy h1.1 l)
    · rw [isWait2_eq h1]; exact wait_le ar 2 sA l

def jumpOK (a : Nat) (i : Instr) : Bool :=
  match i.core with
  | bra t =>
    (match findLabel moeGemm2 t with
     | some a' => (findLabel moeGemm2B t == some (f a')) && compat a a' && compatD a a' &&
        (!asyncRange a' || asyncRange a)
     | none => findLabel moeGemm2B t == none)
  | _ => true

theorem jumpOK_use {a a' : Nat} {i : Instr} {t : Label} (h : jumpOK a i = true)
    (hc : i.core = bra t) (hf : findLabel moeGemm2 t = some a') :
    findLabel moeGemm2B t = some (f a') ∧ compat a a' = true ∧ compatD a a' = true ∧
      (asyncRange a' = true → asyncRange a = true) := by
  unfold jumpOK at h
  rw [hc] at h
  simp only [hf, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1.1.1, h.1.1.2, h.1.2, fun h' => ?_⟩
  rcases h.2 with h2 | h2
  · rw [h2] at h'; cases h'
  · exact h2

theorem jumpOK_none {a : Nat} {i : Instr} {t : Label} (h : jumpOK a i = true)
    (hc : i.core = bra t) (hf : findLabel moeGemm2 t = none) :
    findLabel moeGemm2B t = none := by
  unfold jumpOK at h
  rw [hc] at h
  simpa [hf] using h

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
  simp only [d32, Bool.or_eq_true, List.any_eq_true]
  exact Or.inl ⟨c, hm, by simp⟩

theorem d32_dead {d : Dead} (hm : d ∈ deads) : d32 ⟨d.r⟩ = true := by
  simp only [d32, Bool.or_eq_true, List.any_eq_true]
  exact Or.inr ⟨d, hm, by simp⟩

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
    step ar i s = { s with warp := stepLdmatrix tr dst addr s.shared s.warp } := by
  unfold ldmParts at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    subst h0; subst h1; subst h2
    exact ⟨rfl, rfl, by simp only [step, stepActive, onActive_true]⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    subst h0; subst h1; subst h2
    exact ⟨rfl, rfl, by simp only [step, stepActive, onActive_true]⟩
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

theorem ldm_val (tr : Bool) (dst : Vector Reg32 4) (addr : Addr 32) (sh : SharedMem)
    (w : WarpState) (l : Fin 32) (hd : distinct4 dst = true) :
    ((stepLdmatrix tr dst addr sh w) l).r32 dst[0] = ldmatrixValue tr addr sh w l 0 ∧
    ((stepLdmatrix tr dst addr sh w) l).r32 dst[1] = ldmatrixValue tr addr sh w l 1 ∧
    ((stepLdmatrix tr dst addr sh w) l).r32 dst[2] = ldmatrixValue tr addr sh w l 2 ∧
    ((stepLdmatrix tr dst addr sh w) l).r32 dst[3] = ldmatrixValue tr addr sh w l 3 := by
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
    (hfd : frameD i = true) (hcd : compatD a (a + 1) = true)
    (hasy : asyncRange (a + 1) = true → asyncRange a = true) : Rs (a + 1) (step ar i sA) sB := by
  obtain ⟨_, hnc, heff⟩ := isUnpack_eff ar hi sA
  refine ⟨?_, ?_, (hR.dl.stepA ar i hfd).keep hcd, ?_⟩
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
    (hfd : frameD i = true) (hcd : compatD a (a + 1) = true)
    (hasy : asyncRange (a + 1) = true → asyncRange a = true) : Rs (a + 1) (step ar i sA) sB := by
  obtain ⟨_, hnc, heff⟩ := isPack_eff ar hi sA
  refine ⟨?_, ?_, (hR.dl.stepA ar i hfd).keep hcd, ?_⟩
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
    (hfdA : frameD iA = true) (hfdB : frameD iB = true) (hcd : compatD a (a + 1) = true)
    (hasy : asyncRange (a + 1) = true → asyncRange a = true) :
    Rs (a + 1) (step ar iA sA) (step ar iB sB) := by
  obtain ⟨_, hncA, heA⟩ := ldm_eff ar hA sA
  obtain ⟨_, _, heB⟩ := ldm_eff ar hB sB
  have hdyn := dyn_of hR.eq hR.links hR.dl
  have hval : ∀ l k, ldmatrixValue tr addr sA.shared sA.warp l k =
      ldmatrixValue tr addr sB.shared sB.warp l k := by
    intro l k
    rw [hR.eq.shared]
    exact ldmatrixValue_congr tr addr _ _ _ (fun l' => (hdyn.lane l').r32 _ hbase) l k
  simp only [Bool.and_eq_true] at hD
  obtain ⟨⟨⟨⟨⟨⟨⟨hA0, hA1⟩, hA2⟩, hA3⟩, hB0⟩, hB1⟩, hB2⟩, hB3⟩ := hD
  refine ⟨?_, ?_, ((hR.dl.stepA ar iA hfdA).stepB ar iB hfdB).keep hcd, ?_⟩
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
        have vA := ldm_val tr dA addr sA.shared sA.warp l hdA
        have vB := ldm_val tr dB addr sB.shared sB.warp l hdB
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

def isDmov (i : Instr) (r : Nat) : Bool :=
  match i with
  | mov_u32 dst _ => dst == (⟨r⟩ : Reg32)
  | _ => false

theorem isDmov_eff (ar : Arith) {i : Instr} {r : Nat} (h : isDmov i r = true) (s : State) :
    i.plain = true ∧ i.noCommit = true ∧
    ∃ v : Fin 32 → BitVec 32,
      step ar i s = { s with warp := fun l => (s.warp l).set32 ⟨r⟩ (v l) } := by
  unfold isDmov at h
  split at h
  · next dst src =>
    simp only [beq_iff_eq] at h
    refine ⟨rfl, rfl, fun l => src.read (s.warp l), ?_⟩
    simp only [step, stepActive, h, onActive_true]
  · cases h

def isLdg (i : Instr) (r : Nat) : Bool :=
  match i with
  | ld_global_b32 dst _ => dst == (⟨r⟩ : Reg32)
  | _ => false

theorem isLdg_eff (ar : Arith) {i : Instr} {r : Nat} (h : isLdg i r = true) :
    i.plain = true ∧ i.noCommit = true ∧
    ∃ addr : Addr 64, ∀ s : State, step ar i s = { s with warp := fun l =>
      (LaneState.set32 (s.warp l) ⟨r⟩ (s.global.read32 (addr.read (s.warp l).r64))) } := by
  unfold isLdg at h
  split at h
  · next dst addr =>
    simp only [beq_iff_eq] at h
    refine ⟨rfl, rfl, addr, fun s => ?_⟩
    simp only [step, stepActive, h, onActive_true]
  · cases h

def othD (a : Nat) (i : Instr) (d : Dead) : Bool :=
  deads.all fun d' => d' == d || (keepD a (a + 1) d' && !i.wr32 ⟨d'.r⟩)

def othC (a : Nat) (i : Instr) : Bool := chans.all fun c => keepOK a (a + 1) c && fAok c i

/-- A writes 0 into a register that the next instruction loads: B does no step -/
theorem dmov_step (ar : Arith) {a : Nat} {i : Instr} {d : Dead} {sA sB : State}
    (hR : Rs a sA sB) (hi : isDmov i d.r = true) (hm : d ∈ deads) (ha : a = d.pc)
    (hoc : othC a i = true) (hod : othD a i d = true)
    (hasy : asyncRange (a + 1) = true → asyncRange a = true) : Rs (a + 1) (step ar i sA) sB := by
  obtain ⟨_, hnc, v, heff⟩ := isDmov_eff ar hi sA
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heff]
    exact ⟨fun l => LaneEq.set32_left (hR.eq.lane l) _ (d32_dead hm),
      hR.eq.shared, hR.eq.global, hR.eq.async, hR.eq.params⟩
  · intro c hc
    have ho := List.all_eq_true.1 hoc c hc
    simp only [Bool.and_eq_true] at ho
    exact keep_link ho.1 (link_stepA ar c _ i (hR.links c hc) ho.2)
  · intro d' hm' hne l
    have ho := List.all_eq_true.1 hod d' hm'
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ho
    rcases ho with hdd | ⟨hk, hw⟩
    · rw [hdd] at hne; exact absurd (by rw [ha]) hne
    · simp only [keepD, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hk
      rw [fr32 ar i _ hw]
      exact hR.dl d' hm' (hk.resolve_left hne) l
  · intro h' l
    exact Nat.le_trans (groups_le ar i _ sA l hnc) (hR.asy (hasy h') l)

/-- the load after a `mov` that B does not have: the register is equal again -/
theorem ldg_step (ar : Arith) {a : Nat} {i : Instr} {d : Dead} {sA sB : State}
    (hR : Rs a sA sB) (hi : isLdg i d.r = true)
    (hoc : othC a i = true) (hod : othD a i d = true)
    (hasy : asyncRange (a + 1) = true → asyncRange a = true) :
    Rs (a + 1) (step ar i sA) (step ar i sB) := by
  obtain ⟨_, hnc, addr, heff⟩ := isLdg_eff ar hi
  have hval : ∀ l, sA.global.read32 (addr.read (sA.warp l).r64) =
      sB.global.read32 (addr.read (sB.warp l).r64) := by
    intro l; rw [hR.eq.global, (hR.eq.lane l).r64]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heff sA, heff sB]
    exact ⟨fun l => LaneEq.set32 (hR.eq.lane l) (hval l), hR.eq.shared, hR.eq.global,
      hR.eq.async, hR.eq.params⟩
  · intro c hc
    have ho := List.all_eq_true.1 hoc c hc
    simp only [Bool.and_eq_true] at ho
    have hf' := ho.2
    simp only [fAok, Bool.and_eq_true, Bool.not_eq_true'] at hf'
    exact keep_link ho.1
      (link_stepB ar c _ i (link_stepA ar c _ i (hR.links c hc) ho.2) hf'.1.1.2)
  · intro d' hm' hne l
    have ho := List.all_eq_true.1 hod d' hm'
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ho
    rcases ho with hdd | ⟨hk, hw⟩
    · rw [hdd, heff sA, heff sB]
      simp only [set32_r32, ite_true]
      exact hval l
    · simp only [keepD, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hk
      rw [fr32 ar i _ hw, fr32 ar i _ hw]
      exact hR.dl d' hm' (hk.resolve_left hne) l
  · intro h' l
    exact Nat.le_trans (groups_le ar i _ sA l hnc) (hR.asy (hasy h') l)

/-! ## registers of kernel A that hold 0 (kernel B does not have the second `mov` of 0) -/

def Z (a : Nat) (sA : State) : Prop :=
  ∀ z ∈ zeros, z.on a = true → ∀ l, (sA.warp l).r32 ⟨z.r⟩ = 0

def zsrc (a : Nat) : Src32 → Bool
  | .imm v => v == 0
  | .reg r => zeros.any fun z => r == (⟨z.r⟩ : Reg32) && z.on a

def isZset (i : Instr) (r a : Nat) : Bool :=
  match i with
  | mov_b32 dst src => dst == (⟨r⟩ : Reg32) && zsrc a src
  | _ => false

theorem zsrc_read {a : Nat} {sA : State} (hZ : Z a sA) {src : Src32} (h : zsrc a src = true)
    (l : Fin 32) : src.read (sA.warp l).r32 = 0 := by
  cases src with
  | imm v => simp only [zsrc, beq_iff_eq] at h; subst h; rfl
  | reg r =>
    simp only [zsrc, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨z, hm, hr, hon⟩ := h
    subst hr
    exact hZ z hm hon l

theorem isZset_eff (ar : Arith) {i : Instr} {r a : Nat} {sA : State} (hZ : Z a sA)
    (h : isZset i r a = true) : i.plain = true ∧ i.noCommit = true ∧
    step ar i sA = { sA with warp := fun l => (sA.warp l).set32 ⟨r⟩ 0 } := by
  unfold isZset at h
  split at h
  · next dst src =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨rfl, rfl, ?_⟩
    simp only [step, stepActive, h1, onActive_true, zsrc_read hZ h2]
  · cases h

theorem set32_same (s : LaneState) (r : Reg32) (v : BitVec 32) (h : s.r32 r = v) :
    s.set32 r v = s := by
  apply LaneState.ext
  · rfl
  · funext r'; simp only [set32_r32]; split
    · next e => rw [e, h]
    · rfl
  · rfl
  · rfl
  · rfl

def zOK (a : Nat) (i : Instr) : Bool :=
  zeros.all fun z => !z.on (a + 1) || (z.on a && !i.wr32 ⟨z.r⟩) || isZset i z.r a

theorem Z.step (ar : Arith) {a : Nat} {i : Instr} {sA : State} (hZ : Z a sA)
    (hz : zOK a i = true) : Z (a + 1) (step ar i sA) := by
  intro z hm hon l
  have h := List.all_eq_true.1 hz z hm
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with (h | ⟨h1, h2⟩) | h
  · rw [h] at hon; cases hon
  · rw [fr32 ar i _ h2]; exact hZ z hm h1 l
  · rw [(isZset_eff ar hZ h).2.2]; simp

def zkeep (a a' : Nat) : Bool := zeros.all fun z => !z.on a' || z.on a

theorem Z.keep {a a' : Nat} {sA : State} (hZ : Z a sA) (hk : zkeep a a' = true) : Z a' sA := by
  intro z hm hon l
  have h := List.all_eq_true.1 hk z hm
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with h | h
  · rw [h] at hon; cases hon
  · exact hZ z hm h l

theorem Z.init (s : State) : Z 0 s := by
  intro z _ hon
  simp [Zero.on] at hon

def zjump (a : Nat) (i : Instr) : Bool :=
  match i.core with
  | bra t =>
    (match findLabel moeGemm2 t with
     | some a' => zkeep a a'
     | none => true)
  | _ => true

theorem zjump_use {a a' : Nat} {i : Instr} {t : Label} (h : zjump a i = true)
    (hc : i.core = bra t) (hf : findLabel moeGemm2 t = some a') : zkeep a a' = true := by
  unfold zjump at h
  rw [hc] at h
  simpa [hf] using h

def zchk (a : Nat) (i : Instr) : Bool := zOK a i && (!i.isBar || zkeep a (a + 1)) && zjump a i

/-- A writes 0 into a register that holds 0: the state of A does not change -/
theorem zmov_id (ar : Arith) {a : Nat} {i : Instr} {z : Zero} {sA : State} (hZ : Z a sA)
    (hi : isZset i z.r a = true) (hm : z ∈ zeros) (hon : z.on a = true) : step ar i sA = sA := by
  rw [(isZset_eff ar hZ hi).2.2]
  have e : (fun l => (sA.warp l).set32 ⟨z.r⟩ 0) = sA.warp :=
    funext fun l => set32_same _ _ _ (hZ z hm hon l)
  rw [e]

/-! ## the check of all instructions of kernel A -/

def chk (a : Nat) (i : Instr) : Bool :=
  match kind a with
  | Kind.gen =>
      i.safe d16 (dyn a) && frameOK i && compat a (a + 1) && asyncOK a (a + 1) i && jumpOK a i &&
      (frameD i && compatD a (a + 1))
  | Kind.wait =>
      isWait2 i && asyncRange a && compat a (a + 1) && (!asyncRange (a + 1) || asyncRange a) &&
      compatD a (a + 1)
  | Kind.dmov d =>
      isDmov i d.r && deads.contains d && a == d.pc && othC a i && othD a i d &&
      (!asyncRange (a + 1) || asyncRange a)
  | Kind.ldg d =>
      isLdg i d.r && othC a i && othD a i d && (!asyncRange (a + 1) || asyncRange a)
  | Kind.unpack c st0 =>
      isUnpack i c.lo c.hi (c.xof st0) && chans.contains c && c.st a == st0 &&
      (st0 == CS.f0 || st0 == CS.f1) && c.st (a + 1) == CS.halves && c.lo != c.hi &&
      d16 ⟨c.lo⟩ && d16 ⟨c.hi⟩ &&
      (chans.all fun c' => c' == c || (keepOK a (a + 1) c' && fAok c' i)) &&
      (!asyncRange (a + 1) || asyncRange a) && (frameD i && compatD a (a + 1))
  | Kind.pack c =>
      isPack i c.p c.lo c.hi && chans.contains c && c.st a == CS.halves &&
      c.st (a + 1) == CS.agree &&
      (chans.all fun c' => c' == c || (keepOK a (a + 1) c' && fAok c' i)) &&
      (!asyncRange (a + 1) || asyncRange a) && (frameD i && compatD a (a + 1))
  | Kind.ldm dB =>
      match ldmParts i with
      | some (_, dA, addr) =>
          !dyn a addr.base && distinct4 dA && distinct4 dB &&
          (d32 dA[0] && d32 dA[1] && d32 dA[2] && d32 dA[3] &&
            d32 dB[0] && d32 dB[1] && d32 dB[2] && d32 dB[3]) &&
          (chans.all fun c => inG a dA dB c ||
            (keepOK a (a + 1) c && fAok c i && !(rep a i).wr32 ⟨c.p⟩)) &&
          (!asyncRange (a + 1) || asyncRange a) &&
          (frameD i && frameD (rep a i) && compatD a (a + 1))
      | none => false
  | Kind.zmov z =>
      isZset i z.r a && zeros.contains z && z.on a && compat a (a + 1) && compatD a (a + 1) &&
      (!asyncRange (a + 1) || asyncRange a)

theorem chk_all : allIdx chk 0 moeGemm2 = true := by decide +kernel

theorem noShfl_all : allIdx (fun _ i => i.noShfl) 0 moeGemm2 = true := by decide +kernel

theorem noShfl_get {a : Nat} {i : Instr} (h : moeGemm2[a]? = some i) : i.noShfl = true := by
  have := allIdx_get moeGemm2 0 noShfl_all a i h
  simpa using this

theorem chk_get {a : Nat} {i : Instr} (h : moeGemm2[a]? = some i) : chk a i = true := by
  have := allIdx_get moeGemm2 0 chk_all a i h
  simpa using this

theorem zchk_all : allIdx zchk 0 moeGemm2 = true := by decide +kernel

theorem zchk_get {a : Nat} {i : Instr} (h : moeGemm2[a]? = some i) : zchk a i = true := by
  have := allIdx_get moeGemm2 0 zchk_all a i h
  simpa using this

end OPT

namespace OPT

/-! ## the simulation of kernel A by kernel B -/

theorem f_keep {a : Nat} (h : rem a = false) : f (a + 1) = f a + 1 := by
  rw [f_succ, h]; rfl

theorem f_drop {a : Nat} (h : rem a = true) : f (a + 1) = f a := by
  rw [f_succ, h]; rfl

theorem wait2_not_bar {i : Instr} (h : isWait2 i = true) : i.isBar = false := by
  rw [isWait2_eq h]; rfl

theorem init_none : (chans.all fun c => c.st 0 == CS.none) = true := by decide

theorem Rs.init (s : State) : Rs 0 s s := by
  refine ⟨⟨fun l => ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, ?_,
    fun _ _ _ _ => rfl, ?_⟩
  · intro c hm
    have := List.all_eq_true.1 init_none c hm
    simp only [beq_iff_eq] at this
    rw [this]; trivial
  · intro h; cases h

theorem Rs.stable {a : Nat} {sA sB : State} (sh : SharedMem) (gl : GlobalMem) (h : Rs a sA sB) :
    Rs a { sA with shared := sh, global := gl } { sB with shared := sh, global := gl } := by
  refine ⟨⟨h.eq.lane, rfl, rfl, h.eq.async, h.eq.params⟩, fun c hm => ?_, h.dl, h.asy⟩
  have := h.links c hm
  cases hs : c.st a <;> rw [hs] at this <;> exact this

/-- one step of a warp of A: B does no step, or the two kernels have no step, or they do the
same step -/
theorem sim_step (ar : Arith) (a : Nat) (sA sB : State) (hR : Rs a sA sB) (hZ : Z a sA) :
    (∃ sA', warpStep ar moeGemm2 a sA = some (⟨a + 1, Status.running⟩, sA') ∧ f (a + 1) = f a ∧
       (Rs (a + 1) sA' sB ∧ Z (a + 1) sA')) ∨
    (warpStep ar moeGemm2 a sA = none ∧ warpStep ar moeGemm2B (f a) sB = none) ∨
    (∃ pA sA' sB', warpStep ar moeGemm2 a sA = some (pA, sA') ∧
       warpStep ar moeGemm2B (f a) sB = some (⟨f pA.pc, pA.status⟩, sB') ∧
       sA'.shared = sB'.shared ∧ sA'.global = sB'.global ∧
       match pA.status with
       | Status.running => Rs pA.pc sA' sB' ∧ Z pA.pc sA'
       | Status.waiting => f (a + 1) = f a + 1 ∧ (Rs (a + 1) sA' sB' ∧ Z (a + 1) sA')
       | Status.done => True) := by
  cases hk : moeGemm2[a]? with
  | none =>
    right; left
    have hlen : 541 ≤ a := by
      have := List.getElem?_eq_none_iff.1 hk
      rw [moeGemm2_length] at this; exact this
    have hB : moeGemm2B[f a]? = none := by
      apply List.getElem?_eq_none_iff.2
      rw [moeGemm2B_length, ← f_end]; exact f_mono _ _ hlen
    exact ⟨by simp [warpStep, hk], by simp [warpStep, hB]⟩
  | some i =>
    have hc := chk_get hk
    have hzc := zchk_get hk
    simp only [zchk, Bool.and_eq_true] at hzc
    obtain ⟨⟨hzok, hzbar⟩, hzj⟩ := hzc
    have hpred : ∀ l, (sA.warp l).pred = (sB.warp l).pred := fun l => (hR.eq.lane l).pred
    have hctl : i.control sA.warp = i.control sB.warp := control_congr i _ _ hpred (noShfl_get hk)
    unfold chk at hc
    cases hkind : kind a with
    | gen =>
      rw [hkind] at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨hsafe, hfr⟩, hcompat⟩, hasy⟩, hjump⟩, hfd, hcd⟩ := hc
      have hrem : rem a = false := by simp only [rem, hkind]
      have hrep : rep a i = i := by simp only [rep, hkind]
      have hB := B_get hk hrem
      rw [hrep] at hB
      right
      cases hctlA : i.control sA.warp with
      | none =>
        left
        exact ⟨by simp [warpStep, hk, hctlA], by simp [warpStep, hB, ← hctl, hctlA]⟩
      | some ctl =>
        have hctlB : i.control sB.warp = some ctl := by rw [← hctl]; exact hctlA
        cases ctl with
        | next =>
          right
          have hR' := gen_step ar hR hsafe hfr hfd hcompat hcd hasy
          refine ⟨⟨a + 1, Status.running⟩, step ar i sA, step ar i sB, warpStep_next hk hctlA, ?_,
            hR'.eq.shared, hR'.eq.global, And.intro hR' (hZ.step ar hzok)⟩
          rw [warpStep_next hB hctlB]
          simp only [f_keep hrem]
        | jump t =>
          have hcore := (control_jump_core i _ t hctlA).resolve_right
            (safe_core_ne_bra_uni _ _ i t hsafe)
          cases hf : findLabel moeGemm2 t with
          | none =>
            left
            have hfB := jumpOK_none hjump hcore hf
            exact ⟨by simp [warpStep, hk, hctlA, hf], by simp [warpStep, hB, hctlB, hfB]⟩
          | some a' =>
            right
            obtain ⟨hfB, hcp, hcpd, hasy'⟩ := jumpOK_use hjump hcore hf
            exact ⟨⟨a', Status.running⟩, sA, sB, warpStep_jump hk hctlA hf,
              warpStep_jump hB hctlB hfB, hR.eq.shared, hR.eq.global,
              And.intro (hR.weaken hcp hcpd hasy') (hZ.keep (zjump_use hzj hcore hf))⟩
        | stop =>
          right
          exact ⟨⟨a, Status.done⟩, sA, sB, warpStep_stop hk hctlA, warpStep_stop hB hctlB,
            hR.eq.shared, hR.eq.global, trivial⟩
        | sync =>
          right
          have hbar := control_sync_isBar i _ hctlA
          refine ⟨⟨a, Status.waiting⟩, sA, sB, warpStep_sync hk hctlA, warpStep_sync hB hctlB,
            hR.eq.shared, hR.eq.global, f_keep hrem, ?_, hZ.keep (imp_of_or hzbar hbar)⟩
          refine hR.weaken hcompat hcd fun h' => ?_
          simp only [asyncOK, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hasy
          rcases hasy with (h1 | h1) | h1
          · rw [h1] at h'; cases h'
          · exact h1.1
          · rw [wait2_not_bar h1] at hbar; cases hbar
    | wait =>
      rw [hkind] at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨hw2, har⟩, hcompat⟩, hasy⟩, hcd⟩ := hc
      have hrem : rem a = true := by simp only [rem, hkind]
      have hi := isWait2_eq hw2
      subst hi
      left
      have hz := hZ.step ar hzok
      rw [wait_noop ar 2 sA (hR.asy har)] at hz
      refine ⟨step ar _ sA, warpStep_next hk (control_plain _ _ rfl), f_drop hrem, ?_⟩
      rw [wait_noop ar 2 sA (hR.asy har)]
      exact ⟨hR.weaken hcompat hcd (imp_of_or hasy), hz⟩
    | dmov d =>
      rw [hkind] at hc
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
      obtain ⟨⟨⟨⟨⟨hi, hm⟩, ha⟩, hoc⟩, hod⟩, hasy⟩ := hc
      have hrem : rem a = true := by simp only [rem, hkind]
      left
      exact ⟨step ar i sA, warpStep_next hk (control_plain _ _ (isDmov_eff ar hi sA).1),
        f_drop hrem, dmov_step ar hR hi hm ha hoc hod (imp_of_or hasy), hZ.step ar hzok⟩
    | ldg d =>
      rw [hkind] at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨hi, hoc⟩, hod⟩, hasy⟩ := hc
      have hrem : rem a = false := by simp only [rem, hkind]
      have hrep : rep a i = i := by simp only [rep, hkind]
      have hB := B_get hk hrem
      rw [hrep] at hB
      have hpl := (isLdg_eff ar hi).1
      have hR' := ldg_step ar hR hi hoc hod (imp_of_or hasy)
      right; right
      refine ⟨⟨a + 1, Status.running⟩, step ar i sA, step ar i sB,
        warpStep_next hk (control_plain _ _ hpl), ?_, hR'.eq.shared, hR'.eq.global,
        And.intro hR' (hZ.step ar hzok)⟩
      rw [warpStep_next hB (control_plain _ _ hpl)]
      simp only [f_keep hrem]
    | unpack c st0 =>
      rw [hkind] at hc
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.contains_iff_mem,
        Bool.or_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hiu, hm⟩, hst⟩, hst0⟩, hst'⟩, hne⟩, hdlo⟩, hdhi⟩, hoth⟩, hasy⟩, hfd, hcd⟩ :=
        hc
      have hrem : rem a = true := by simp only [rem, hkind]
      left
      exact ⟨step ar i sA, warpStep_next hk (control_plain _ _ (isUnpack_eff ar hiu sA).1),
        f_drop hrem, unpack_step ar hR hiu hm hst hst0 hst' hne hdlo hdhi hoth hfd hcd
          (imp_of_or (by simpa using hasy)), hZ.step ar hzok⟩
    | pack c =>
      rw [hkind] at hc
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
      obtain ⟨⟨⟨⟨⟨⟨hip, hm⟩, hst⟩, hst'⟩, hoth⟩, hasy⟩, hfd, hcd⟩ := hc
      have hrem : rem a = true := by simp only [rem, hkind]
      left
      exact ⟨step ar i sA, warpStep_next hk (control_plain _ _ (isPack_eff ar hip sA).1),
        f_drop hrem, pack_step ar hR hip hm hst hst' hoth hfd hcd (imp_of_or hasy), hZ.step ar hzok⟩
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
        obtain ⟨⟨⟨⟨⟨⟨hbase, hdA⟩, hdB⟩, hD⟩, hch⟩, hasy⟩, ⟨hfdA, hfdB⟩, hcd⟩ := hc
        have hpB := rep_ldm hkind hparts
        have hplA := control_plain i sA.warp (ldm_eff ar hparts sA).1
        have hplB := control_plain (rep a i) sB.warp (ldm_eff ar hpB sB).1
        have hR' := ldm_step ar hR hparts hpB hbase hdA hdB
          (by simpa only [Bool.and_eq_true] using hD) hch hfdA hfdB hcd
          (imp_of_or (by simpa using hasy))
        right; right
        refine ⟨⟨a + 1, Status.running⟩, step ar i sA, step ar (rep a i) sB,
          warpStep_next hk hplA, ?_, hR'.eq.shared, hR'.eq.global,
          And.intro hR' (hZ.step ar hzok)⟩
        rw [warpStep_next hB hplB]
        simp only [f_keep hrem]
    | zmov z =>
      rw [hkind] at hc
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
      obtain ⟨⟨⟨⟨⟨hi, hm⟩, hon⟩, hcompat⟩, hcd⟩, hasy⟩ := hc
      have hrem : rem a = true := by simp only [rem, hkind]
      have heq := zmov_id ar hZ hi hm hon
      have hz := hZ.step ar hzok
      left
      refine ⟨step ar i sA, warpStep_next hk (control_plain _ _ (isZset_eff ar hZ hi).1),
        f_drop hrem, ?_⟩
      rw [heq] at hz ⊢
      exact ⟨hR.weaken hcompat hcd (imp_of_or hasy), hz⟩

/-- kernel B simulates kernel A -/
def simB (ar : Arith) : FSim ar moeGemm2 moeGemm2B where
  f := f
  R := fun a sA sB => Rs a sA sB ∧ Z a sA
  f_mono := f_mono
  f_zero := rfl
  R_mem := fun _ _ _ h => ⟨h.1.eq.shared, h.1.eq.global⟩
  R_stable := fun _ _ _ sh gl h => ⟨h.1.stable sh gl, h.2⟩
  init := fun s => ⟨Rs.init s, Z.init s⟩
  step := fun a sA sB h => sim_step ar a sA sB h.1 h.2

end OPT

theorem moeGemm2_equiv' : Equivalent moeGemm2B :=
  fun gx gy gz n => FSim.gridEquiv OPT.simB gx gy gz n

theorem moeGemm2B_terminates' : TerminatesB moeGemm2B := fun ar gx gy gz n start hv =>
  ((moeGemm2_equiv' gx gy gz n ar start).1).1 (moeGemm2_terminates' ar gx gy gz n start hv)

--- AGENT
