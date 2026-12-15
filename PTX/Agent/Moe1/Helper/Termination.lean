import Agent.Moe1.Helper.StoreFrame
import Agent.Moe1.Spec
import Agent.Moe1.KernelB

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
  | _ => intro act s; first | rfl | simp [stepActive]


/-- registers that an instruction can write -/
def Instr.wr32 (r : Reg32) : Instr → Bool
  | mov_b32 d _ | mov_u32 d _ | mov_b32_pack d _ | mov_b32_global_smem d
  | add_s32 d _ _ | sub_s32 d _ _ | mul_lo_s32 d _ _ | mad_lo_s32 d _ _ _
  | div_s32 d _ _ | rem_s32 d _ _ | min_s32 d _ _
  | and_b32 d _ _ | or_b32 d _ _ | xor_b32 d _ _ | shl_b32 d _ _ | shr_s32 d _ _ | shr_u32 d _ _
  | bfe_u32 d _ _ _ | bfe_s32 d _ _ _ | add_f32 d _ _ | ld_param_b32 d _ | selp_b32 d _ _ _
  | ld_global_b32 d _ => r == d
  | mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops =>
      r == ops.d[0] || r == ops.d[1] || r == ops.d[2] || r == ops.d[3]
  | ld_shared_v4_b32 dst _ | ldmatrix_sync_aligned_m8n8_x4_shared_b16 dst _
  | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 dst _ =>
      r == dst[0] || r == dst[1] || r == dst[2] || r == dst[3]
  | ld_shared_v2_b32 dst _ => r == dst[0] || r == dst[1]
  | atom_global_gpu_acq_rel_add_noftz_f16x2 _ _ _ | mul_hi_s32 _ _ _
  | sub_f32 _ _ _ | mul_f32 _ _ _ | max_f32 _ _ _ | div_full_f32 _ _ _ | fma_rn_f32 _ _ _ _
  | ex2_approx_ftz_f32 _ _ | cvt_f32_f16 _ _ | cvt_rn_f16x2_f32 _ _ _ | ld_global_b16 _ _
  | ld_global_v4_b32 _ _ | st_shared_b32 _ _
  | st_shared_v2_b32 _ _ | shfl_sync_bfly_b32 _ _ _ _ _
  | bra_uni _ => true
  | guard _ i | guard_not _ i => i.wr32 r
  | _ => false

def Instr.wr16 (r : Reg16) : Instr → Bool
  | mov_u16 d _ | mov_b16 d _ | cvt_rn_f16_f32 d _ => r == d
  | mov_b32_unpack dst _ => r == dst[0] || r == dst[1]
  | atom_global_gpu_acq_rel_add_noftz_f16x2 _ _ _ | mul_hi_s32 _ _ _
  | sub_f32 _ _ _ | mul_f32 _ _ _ | max_f32 _ _ _ | div_full_f32 _ _ _ | fma_rn_f32 _ _ _ _
  | ex2_approx_ftz_f32 _ _ | cvt_f32_f16 _ _ | cvt_rn_f16x2_f32 _ _ _ | ld_global_b16 _ _
  | ld_global_v4_b32 _ _ | st_shared_b32 _ _
  | st_shared_v2_b32 _ _ | shfl_sync_bfly_b32 _ _ _ _ _
  | bra_uni _ => true
  | guard _ i | guard_not _ i => i.wr16 r
  | _ => false

def Instr.wrP (p : PredReg) : Instr → Bool
  | setp_lt_s32 d _ _ | setp_gt_s32 d _ _ | setp_ne_b32 d _ _ | and_pred d _ _
  | setp_eq_b32 d _ _ => p == d
  | atom_global_gpu_acq_rel_add_noftz_f16x2 _ _ _ | mul_hi_s32 _ _ _
  | sub_f32 _ _ _ | mul_f32 _ _ _ | max_f32 _ _ _ | div_full_f32 _ _ _ | fma_rn_f32 _ _ _ _
  | ex2_approx_ftz_f32 _ _ | cvt_f32_f16 _ _ | cvt_rn_f16x2_f32 _ _ _ | ld_global_b16 _ _
  | ld_global_v4_b32 _ _ | st_shared_b32 _ _
  | st_shared_v2_b32 _ _ | shfl_sync_bfly_b32 _ _ _ _ _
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
  | _ => intro act s l _; first | exact Nat.le_refl _ | simp [stepActive]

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
    intro l; simp [AsyncState.wait, hd, Nat.sub_eq_zero_of_le (h l)]
  have he : stepStores ar (fun _ => true) (cp_async_wait_group n) s = s := by
    simp [stepStores, Instr.accesses, hd, foldl_const]
  have e2 : (onActive (fun _ => true) s.async fun lane => (s.async lane).wait n) = s.async := by
    funext l; simp [onActive, hw]
  simp only [step, stepActive, he, e2]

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


theorem moeGemm1_length : moeGemm1.length = 494 := by decide +kernel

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
def cnt (s : State) : BitVec 32 := (s.warp 0).r32 ⟨280⟩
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
  lt : a < 494
  f1 : 21 ≤ a → a ≤ 91 → ∀ l, (s.warp l).r32 ⟨36⟩ = s.params.b32 8
  f2 : 92 ≤ a → a ≤ 206 → ∀ l, (s.warp l).r32 ⟨97⟩ = X s.params
  f3 : 93 ≤ a → a ≤ 198 → ∀ l, (s.warp l).pred ⟨4⟩ = (X s.params).slt 32
  f4 : 199 ≤ a → a ≤ 419 → (X s.params).slt 32 = false
  f5 : a = 205 → ∀ l, (s.warp l).r32 ⟨98⟩ = (X s.params).sshiftRight 31
  f6 : a = 206 → ∀ l, (s.warp l).r32 ⟨99⟩ = (X s.params).sshiftRight 31 >>> 27
  f7 : a = 207 → ∀ l, (s.warp l).r32 ⟨100⟩ = X s.params + ((X s.params).sshiftRight 31 >>> 27)
  f8 : 208 ≤ a → a ≤ 387 → ∀ l, (s.warp l).r32 ⟨9⟩ = Kv s.params
  f9 : 245 ≤ a → a ≤ 279 → ∀ l, (s.warp l).r32 ⟨280⟩ = 0
  f10 : 280 ≤ a → a ≤ 387 → ∀ l, (s.warp l).r32 ⟨280⟩ = cnt s
  f11 : 280 ≤ a → a ≤ 380 → (cnt s).toNat < (Kv s.params).toNat
  f12 : 381 ≤ a → a ≤ 387 → (cnt s).toNat ≤ (Kv s.params).toNat
  f13 : a = 387 → ∀ l, (s.warp l).pred ⟨14⟩ = (Kv s.params != cnt s)
  g13 : 14 ≤ a → a ≤ 491 → P1 s = true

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
  u9 : 9 ≤ a → a ≤ 10 → ∀ l, (s.warp l).r64 ⟨11⟩ = (s.warp 0).r64 ⟨11⟩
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
  r97 : ∀ l, (s'.warp l).r32 ⟨97⟩ = (s.warp l).r32 ⟨97⟩
  r98 : ∀ l, (s'.warp l).r32 ⟨98⟩ = (s.warp l).r32 ⟨98⟩
  r99 : ∀ l, (s'.warp l).r32 ⟨99⟩ = (s.warp l).r32 ⟨99⟩
  r100 : ∀ l, (s'.warp l).r32 ⟨100⟩ = (s.warp l).r32 ⟨100⟩
  r9 : ∀ l, (s'.warp l).r32 ⟨9⟩ = (s.warp l).r32 ⟨9⟩
  r280 : ∀ l, (s'.warp l).r32 ⟨280⟩ = (s.warp l).r32 ⟨280⟩
  p4 : ∀ l, (s'.warp l).pred ⟨4⟩ = (s.warp l).pred ⟨4⟩
  p14 : ∀ l, (s'.warp l).pred ⟨14⟩ = (s.warp l).pred ⟨14⟩
  p1 : ∀ l, (s'.warp l).pred ⟨1⟩ = (s.warp l).pred ⟨1⟩

theorem FpEq.cnt {s s' : State} (e : FpEq s s') : cnt s' = cnt s := e.r280 0
theorem FpEq.P1 {s s' : State} (e : FpEq s s') : P1 s' = P1 s := e.p1 0
theorem FpEq.zf {s s' : State} (e : FpEq s s') : zf s' = zf s := by
  unfold TA.zf; rw [e.P1, e.par]

theorem Inv.frame {a : Nat} {s s' : State} (h : Inv a s) (e : FpEq s s') : Inv a s' := by
  have hc := e.cnt
  refine ⟨h.lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h1 h2 l; rw [e.r36, e.par]; exact h.f1 h1 h2 l
  · intro h1 h2 l; rw [e.r97, e.par]; exact h.f2 h1 h2 l
  · intro h1 h2 l; rw [e.p4, e.par]; exact h.f3 h1 h2 l
  · intro h1 h2; rw [e.par]; exact h.f4 h1 h2
  · intro h1 l; rw [e.r98, e.par]; exact h.f5 h1 l
  · intro h1 l; rw [e.r99, e.par]; exact h.f6 h1 l
  · intro h1 l; rw [e.r100, e.par]; exact h.f7 h1 l
  · intro h1 h2 l; rw [e.r9, e.par]; exact h.f8 h1 h2 l
  · intro h1 h2 l; rw [e.r280]; exact h.f9 h1 h2 l
  · intro h1 h2 l; rw [e.r280, hc]; exact h.f10 h1 h2 l
  · intro h1 h2; rw [hc, e.par]; exact h.f11 h1 h2
  · intro h1 h2; rw [hc, e.par]; exact h.f12 h1 h2
  · intro h1 l; rw [e.p14, hc, e.par]; exact h.f13 h1 l
  · intro h1 h2; rw [e.P1]; exact h.g13 h1 h2

def notLo (a : Nat) : Prop :=
  a ≠ 13 ∧ a ≠ 20 ∧ a ≠ 91 ∧ a ≠ 92 ∧ a ≠ 198 ∧ a ≠ 204 ∧ a ≠ 205 ∧ a ≠ 206 ∧ a ≠ 207 ∧ a ≠ 244 ∧
  a ≠ 279 ∧ a ≠ 380 ∧ a ≠ 386

theorem Inv.next {a : Nat} {s : State} (h : Inv a s) (hn : notLo a) (hl : a + 1 < 494) :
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
  if a ≤ 279 then 8589934592
  else if a ≤ 380 then 2 * (k - c)
  else if a ≤ 387 then 2 * (k - c) + 2
  else 0

def ep (a c m z : Nat) : Nat :=
  if a ≤ 143 then 0
  else if a ≤ 279 then 1
  else if a ≤ 286 then 1 + 3 * c
  else if a ≤ 323 then 2 + 3 * c
  else if a ≤ 349 then 3 + 3 * c
  else if a ≤ 380 then 4 + 3 * c
  else if a ≤ 387 then 1 + 3 * c
  else if a ≤ 426 then 1 + 3 * m
  else if a ≤ 468 then 2 + 3 * m
  else if a ≤ 491 then 3 + 3 * m
  else z

theorem Wf_cases (a c k : Nat) :
    (a ≤ 279 ∧ Wf a c k = 8589934592) ∨ (279 < a ∧ a ≤ 380 ∧ Wf a c k = 2 * (k - c)) ∨
    (380 < a ∧ a ≤ 387 ∧ Wf a c k = 2 * (k - c) + 2) ∨ (387 < a ∧ Wf a c k = 0) := by
  unfold Wf
  repeat' split
  all_goals omega

theorem ep_cases (a c m z : Nat) :
    (a ≤ 143 ∧ ep a c m z = 0) ∨ (143 < a ∧ a ≤ 279 ∧ ep a c m z = 1) ∨
    (279 < a ∧ a ≤ 286 ∧ ep a c m z = 1 + 3 * c) ∨ (286 < a ∧ a ≤ 323 ∧ ep a c m z = 2 + 3 * c) ∨
    (323 < a ∧ a ≤ 349 ∧ ep a c m z = 3 + 3 * c) ∨ (349 < a ∧ a ≤ 380 ∧ ep a c m z = 4 + 3 * c) ∨
    (380 < a ∧ a ≤ 387 ∧ ep a c m z = 1 + 3 * c) ∨ (387 < a ∧ a ≤ 426 ∧ ep a c m z = 1 + 3 * m) ∨
    (426 < a ∧ a ≤ 468 ∧ ep a c m z = 2 + 3 * m) ∨ (468 < a ∧ a ≤ 491 ∧ ep a c m z = 3 + 3 * m) ∨
    (491 < a ∧ ep a c m z = z) := by
  unfold ep
  repeat' split
  all_goals omega

def mu (a : Nat) (s : State) : Nat :=
  Wf a (cnt s).toNat (Kv s.params).toNat * 1000 + (494 - a) + 1

def epoch (a : Nat) (s : State) : Nat := ep a (cnt s).toNat (Nit s.params) (zf s)

theorem epoch_lo {a : Nat} (s : State) (h : a ≤ 143) : epoch a s = 0 := by
  have h1 := ep_cases a (cnt s).toNat (Nit s.params) (zf s)
  unfold epoch; omega

theorem mu_lo {a : Nat} (s : State) (h : a ≤ 279) : mu a s = 8589934592 * 1000 + (494 - a) + 1 := by
  have h1 := Wf_cases a (cnt s).toNat (Kv s.params).toNat
  unfold mu; omega

def notEdge (a : Nat) : Prop :=
  a ≠ 143 ∧ a ≠ 279 ∧ a ≠ 286 ∧ a ≠ 323 ∧ a ≠ 349 ∧ a ≠ 380 ∧ a ≠ 387 ∧ a ≠ 426 ∧ a ≠ 468 ∧ a ≠ 491

theorem epoch_next {a : Nat} {s s' : State} (e : FpEq s s') (hn : notEdge a) :
    epoch (a + 1) s' = epoch a s := by
  unfold notEdge at hn
  simp only [epoch, e.cnt, e.par, e.zf]
  have h1 := ep_cases a (cnt s).toNat (Nit s.params) (zf s)
  have h2 := ep_cases (a + 1) (cnt s).toNat (Nit s.params) (zf s)
  omega

theorem mu_next {a : Nat} {s s' : State} (e : FpEq s s') (hn : notEdge a) (hl : a < 494) :
    mu (a + 1) s' < mu a s := by
  unfold notEdge at hn
  simp only [mu, e.cnt, e.par]
  have h1 := Wf_cases a (cnt s).toNat (Kv s.params).toNat
  have h2 := Wf_cases (a + 1) (cnt s).toNat (Kv s.params).toNat
  omega

def fpOK (i : Instr) : Bool :=
  !i.wr32 ⟨36⟩ && !i.wr32 ⟨97⟩ && !i.wr32 ⟨98⟩ && !i.wr32 ⟨99⟩ && !i.wr32 ⟨100⟩ &&
  !i.wr32 ⟨9⟩ && !i.wr32 ⟨280⟩ && !i.wrP ⟨4⟩ && !i.wrP ⟨14⟩ && !i.wrP ⟨1⟩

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
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 91, 92, 143, 198, 204, 205, 206, 207, 244, 279,
   286, 323, 349, 380, 386, 387, 426, 468, 491, 493]

def barList : List Nat := [143, 286, 323, 349, 426, 468]

def chkA (a : Nat) (i : Instr) : Bool :=
  (spList.contains a || (i.plain && fpOK i)) && (!i.isBar || barList.contains a)

theorem chkA_all : allIdx chkA 0 moeGemm1 = true := by decide +kernel

theorem chkA_get {a : Nat} {i : Instr} (h : moeGemm1[a]? = some i) : chkA a i = true := by
  have := allIdx_get moeGemm1 0 chkA_all a i h
  simpa using this

end TA

namespace TA

/-- result of a step of the certificate -/
def Good (ar : Arith) (a : Nat) (s : State) : Prop :=
  ∃ p s', warpStep ar moeGemm1 a s = some (p, s') ∧
    match p.status with
    | Status.running => (Inv p.pc s' ∧ U p.pc s') ∧ epoch p.pc s' = epoch a s ∧ mu p.pc s' < mu a s
    | Status.waiting => (Inv (a + 1) s ∧ U (a + 1) s) ∧ epoch (a + 1) s = epoch a s + 1 ∧
        mu (a + 1) s < mu a s
    | Status.done => 0 < mu a s

theorem good_next (ar : Arith) {a : Nat} {s : State} {i : Instr} (hk : moeGemm1[a]? = some i)
    (hp : i.plain = true) (ha : 13 ≤ a)
    (h : Inv (a + 1) (step ar i s) ∧ epoch (a + 1) (step ar i s) = epoch a s ∧
      mu (a + 1) (step ar i s) < mu a s) : Good ar a s :=
  ⟨⟨a + 1, Status.running⟩, step ar i s, warpStep_next hk (control_plain i _ hp),
    ⟨h.1, U.late _ (by simp only; omega)⟩, h.2⟩

theorem good_next' (ar : Arith) {a : Nat} {s : State} {i : Instr} (hk : moeGemm1[a]? = some i)
    (hc : i.control s.warp = some Control.next) (ha : 13 ≤ a)
    (h : Inv (a + 1) (step ar i s) ∧ epoch (a + 1) (step ar i s) = epoch a s ∧
      mu (a + 1) (step ar i s) < mu a s) : Good ar a s :=
  ⟨⟨a + 1, Status.running⟩, step ar i s, warpStep_next hk hc,
    ⟨h.1, U.late _ (by simp only; omega)⟩, h.2⟩

theorem good_jump (ar : Arith) {a a' : Nat} {s : State} {i : Instr} {t : Label}
    (hk : moeGemm1[a]? = some i) (hc : i.control s.warp = some (Control.jump t))
    (hf : findLabel moeGemm1 t = some a') (ha : 14 ≤ a')
    (h : Inv a' s ∧ epoch a' s = epoch a s ∧ mu a' s < mu a s) : Good ar a s :=
  ⟨⟨a', Status.running⟩, s, warpStep_jump hk hc hf, ⟨h.1, U.late _ ha⟩, h.2⟩

theorem good_bar (ar : Arith) {a k : Nat} {s : State} (hk : moeGemm1[a]? = some (bar_sync k))
    (ha : 13 ≤ a)
    (h : Inv (a + 1) s ∧ epoch (a + 1) s = epoch a s + 1 ∧ mu (a + 1) s < mu a s) : Good ar a s :=
  ⟨⟨a, Status.waiting⟩, s, warpStep_sync hk (control_bar k _), ⟨h.1, U.late _ (by omega)⟩, h.2⟩

theorem good_early (ar : Arith) {a : Nat} {s : State} {i : Instr} (hk : moeGemm1[a]? = some i)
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

theorem k0 : moeGemm1[0]? = some (ld_param_b32 ⟨35⟩ 7) := rfl
theorem k1 : moeGemm1[1]? = some (mov_u32 ⟨1⟩ (.special .ctaidX)) := rfl
theorem k2 : moeGemm1[2]? = some (add_s32 ⟨44⟩ (.reg ⟨35⟩) (.imm 63)) := rfl
theorem k3 : moeGemm1[3]? = some (shr_s32 ⟨45⟩ (.reg ⟨44⟩) (.imm 31)) := rfl
theorem k4 : moeGemm1[4]? = some (shr_u32 ⟨46⟩ (.reg ⟨45⟩) (.imm 26)) := rfl
theorem k5 : moeGemm1[5]? = some (add_s32 ⟨47⟩ (.reg ⟨44⟩) (.reg ⟨46⟩)) := rfl
theorem k6 : moeGemm1[6]? = some (shr_s32 ⟨48⟩ (.reg ⟨47⟩) (.imm 6)) := rfl
theorem k7 : moeGemm1[7]? = some (rem_s32 ⟨2⟩ (.reg ⟨1⟩) (.reg ⟨48⟩)) := rfl
theorem k8 : moeGemm1[8]? = some (ld_param_b64 ⟨11⟩ 6) := rfl
theorem k9 : moeGemm1[9]? = some (mov_u32 ⟨43⟩ (.src (.imm 0))) := rfl
theorem k10 : moeGemm1[10]? = some (ld_global_b32 ⟨43⟩ ⟨⟨11⟩, 0⟩) := rfl
theorem k11 : moeGemm1[11]? = some (shl_b32 ⟨3⟩ (.reg ⟨2⟩) (.imm 6)) := rfl
theorem k12 : moeGemm1[12]? = some (setp_lt_s32 ⟨1⟩ (.reg ⟨3⟩) (.reg ⟨43⟩)) := rfl
theorem k13 : moeGemm1[13]? = some (guard_not ⟨1⟩ (bra ⟨6⟩)) := rfl
theorem k20 : moeGemm1[20]? = some (ld_param_b32 ⟨36⟩ 8) := rfl
theorem k91 : moeGemm1[91]? = some (add_s32 ⟨97⟩ (.reg ⟨36⟩) (.imm 31)) := rfl
theorem k92 : moeGemm1[92]? = some (setp_lt_s32 ⟨4⟩ (.reg ⟨97⟩) (.imm 32)) := rfl
theorem k143 : moeGemm1[143]? = some (bar_sync 0) := rfl
theorem k198 : moeGemm1[198]? = some (guard ⟨4⟩ (bra ⟨5⟩)) := rfl
theorem k204 : moeGemm1[204]? = some (shr_s32 ⟨98⟩ (.reg ⟨97⟩) (.imm 31)) := rfl
theorem k205 : moeGemm1[205]? = some (shr_u32 ⟨99⟩ (.reg ⟨98⟩) (.imm 27)) := rfl
theorem k206 : moeGemm1[206]? = some (add_s32 ⟨100⟩ (.reg ⟨97⟩) (.reg ⟨99⟩)) := rfl
theorem k207 : moeGemm1[207]? = some (shr_s32 ⟨9⟩ (.reg ⟨100⟩) (.imm 5)) := rfl
theorem k244 : moeGemm1[244]? = some (mov_b32 ⟨280⟩ (.imm 0)) := rfl
theorem k279 : moeGemm1[279]? = some (mov_b32 ⟨279⟩ (.reg ⟨248⟩)) := rfl
theorem k286 : moeGemm1[286]? = some (bar_sync 0) := rfl
theorem k323 : moeGemm1[323]? = some (bar_sync 0) := rfl
theorem k349 : moeGemm1[349]? = some (bar_sync 0) := rfl
theorem k380 : moeGemm1[380]? = some (add_s32 ⟨280⟩ (.reg ⟨280⟩) (.imm 1)) := rfl
theorem k386 : moeGemm1[386]? = some (setp_ne_b32 ⟨14⟩ (.reg ⟨9⟩) (.reg ⟨280⟩)) := rfl
theorem k387 : moeGemm1[387]? = some (guard ⟨14⟩ (bra ⟨3⟩)) := rfl
theorem k426 : moeGemm1[426]? = some (bar_sync 0) := rfl
theorem k468 : moeGemm1[468]? = some (bar_sync 0) := rfl
theorem k491 : moeGemm1[491]? = some (guard ⟨18⟩ (st_global_v4_b32 ⟨⟨47⟩, 0⟩ #v[⟨210⟩, ⟨211⟩, ⟨212⟩, ⟨213⟩])) := rfl
theorem k493 : moeGemm1[493]? = some ret := rfl
theorem lbl3 : findLabel moeGemm1 ⟨3⟩ = some 280 := by decide +kernel
theorem lbl5 : findLabel moeGemm1 ⟨5⟩ = some 420 := by decide +kernel
theorem lbl6 : findLabel moeGemm1 ⟨6⟩ = some 492 := by decide +kernel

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
    simp [step, stepActive, onActive, Instr.loaded, Instr.accesses, Addr.read, h.u9 (by omega) (by omega) l]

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
  have hctl := control_guard_not_bra ⟨1⟩ ⟨6⟩ s.warp _ (h.u12 rfl)
  cases hb : P1 s with
  | false =>
    rw [hb] at hctl
    have hz : zf s = 0 := by simp [zf, hb]
    refine good_jump ar k13 hctl lbl6 (by omega) ⟨?_, ?_, ?_⟩
    · refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intros; omega)
    · rw [epoch_lo (a := 13) _ (by omega)]; simp [epoch, ep, hz]
    · rw [mu_lo (a := 13) _ (by omega)]; simp [mu, Wf]
  | true =>
    rw [hb] at hctl
    have hs : step ar (guard_not ⟨1⟩ (bra ⟨6⟩)) s = s := rfl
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

theorem g91 (ar : Arith) (s : State) (h : Inv 91 s) : Good ar 91 s := by
  refine good_next ar k91 rfl (by omega) ⟨?_, ?_, ?_⟩
  · inv_split h
    intro _ _ l
    simp [step, stepActive, onActive, Src.read, X, h.f1 (by omega) (by omega) l]
  · simp [epoch, ep]
  · simp [mu, Wf]

theorem g92 (ar : Arith) (s : State) (h : Inv 92 s) : Good ar 92 s := by
  refine good_next ar k92 rfl (by omega) ⟨?_, ?_, ?_⟩
  · inv_split h
    · intro _ _ l; rw [fr32 ar _ _ rfl, step_params]; exact h.f2 (by omega) (by omega) l
    · intro _ _ l
      simp [step, stepActive, onActive, Src.read, h.f2 (by omega) (by omega) l]
  · simp [epoch, ep]
  · simp [mu, Wf]

theorem g204 (ar : Arith) (s : State) (h : Inv 204 s) : Good ar 204 s := by
  refine good_next ar k204 rfl (by omega) ⟨?_, ?_, ?_⟩
  · inv_split h
    · intro _ _ l; rw [fr32 ar _ _ rfl, step_params]; exact h.f2 (by omega) (by omega) l
    · intro _ _; rw [step_params]; exact h.f4 (by omega) (by omega)
    · intro _ l
      simp [step, stepActive, onActive, Src.read, h.f2 (by omega) (by omega) l]
  · simp [epoch, ep]
  · simp [mu, Wf]

theorem g205 (ar : Arith) (s : State) (h : Inv 205 s) : Good ar 205 s := by
  refine good_next ar k205 rfl (by omega) ⟨?_, ?_, ?_⟩
  · inv_split h
    · intro _ _ l; rw [fr32 ar _ _ rfl, step_params]; exact h.f2 (by omega) (by omega) l
    · intro _ _; rw [step_params]; exact h.f4 (by omega) (by omega)
    · intro _ l
      simp [step, stepActive, onActive, Src.read, h.f5 rfl l]
  · simp [epoch, ep]
  · simp [mu, Wf]

theorem g206 (ar : Arith) (s : State) (h : Inv 206 s) : Good ar 206 s := by
  refine good_next ar k206 rfl (by omega) ⟨?_, ?_, ?_⟩
  · inv_split h
    · intro _ _; rw [step_params]; exact h.f4 (by omega) (by omega)
    · intro _ l
      simp [step, stepActive, onActive, Src.read, h.f6 rfl l, h.f2 (by omega) (by omega) l]
  · simp [epoch, ep]
  · simp [mu, Wf]

theorem g207 (ar : Arith) (s : State) (h : Inv 207 s) : Good ar 207 s := by
  refine good_next ar k207 rfl (by omega) ⟨?_, ?_, ?_⟩
  · inv_split h
    · intro _ _; rw [step_params]; exact h.f4 (by omega) (by omega)
    · intro _ _ l
      simp [step, stepActive, onActive, Src.read, h.f7 rfl l, Kv]
  · simp [epoch, ep]
  · simp [mu, Wf]

theorem g244 (ar : Arith) (s : State) (h : Inv 244 s) : Good ar 244 s := by
  refine good_next ar k244 rfl (by omega) ⟨?_, ?_, ?_⟩
  · inv_split h
    · intro _ _; rw [step_params]; exact h.f4 (by omega) (by omega)
    · intro _ _ l; rw [fr32 ar _ _ rfl, step_params]; exact h.f8 (by omega) (by omega) l
    · intro _ _ l
      simp [step, stepActive, onActive, Src.read]
  · simp [epoch, ep]
  · simp [mu, Wf]

theorem g279 (ar : Arith) (s : State) (h : Inv 279 s) : Good ar 279 s := by
  have e : FpEq s (step ar (mov_b32 ⟨279⟩ (.reg ⟨248⟩)) s) := fpEq_of ar _ s rfl
  have h' := h.frame e
  have hc : cnt (step ar (mov_b32 ⟨279⟩ (.reg ⟨248⟩)) s) = 0 := h'.f9 (by omega) (by omega) 0
  have hk := Kv_pos _ (h'.f4 (by omega) (by omega))
  have hlt := (Kv s.params).isLt
  refine good_next ar k279 rfl (by omega) ⟨?_, ?_, ?_⟩
  · inv_split h
    · intro _ _; exact h'.f4 (by omega) (by omega)
    · intro _ _ l; exact h'.f8 (by omega) (by omega) l
    · intro _ _ l; rw [hc]; exact h'.f9 (by omega) (by omega) l
    · intro _ _; rw [hc]; exact hk
  · simp [epoch, ep, hc]
  · simp only [mu, Wf, hc, e.par]; simp; omega

theorem g380 (ar : Arith) (s : State) (h : Inv 380 s) : Good ar 380 s := by
  have hp := step_params ar (add_s32 ⟨280⟩ (.reg ⟨280⟩) (.imm 1)) s
  have eff : ∀ l, ((step ar (add_s32 ⟨280⟩ (.reg ⟨280⟩) (.imm 1)) s).warp l).r32 ⟨280⟩ =
      cnt s + 1 := by
    intro l
    simp [step, stepActive, onActive, Src.read, h.f10 (by omega) (by omega) l]
  have hc : cnt (step ar (add_s32 ⟨280⟩ (.reg ⟨280⟩) (.imm 1)) s) = cnt s + 1 := eff 0
  have h11 := h.f11 (by omega) (by omega)
  have hlt := (Kv s.params).isLt
  have hn : (cnt s + 1).toNat = (cnt s).toNat + 1 := by
    rw [BitVec.toNat_add]; simp; omega
  refine good_next ar k380 rfl (by omega) ⟨?_, ?_, ?_⟩
  · inv_split h
    · intro _ _; rw [hp]; exact h.f4 (by omega) (by omega)
    · intro _ _ l; rw [fr32 ar _ _ rfl, hp]; exact h.f8 (by omega) (by omega) l
    · intro _ _ l; rw [eff l, hc]
    · intro _ _; rw [hc, hn, hp]; omega
  · simp only [epoch, hc, hn, hp]; simp [ep]; omega
  · simp only [mu, hc, hn, hp]; simp [Wf]; omega

theorem g386 (ar : Arith) (s : State) (h : Inv 386 s) : Good ar 386 s := by
  have hp := step_params ar (setp_ne_b32 ⟨14⟩ (.reg ⟨9⟩) (.reg ⟨280⟩)) s
  have hc : cnt (step ar (setp_ne_b32 ⟨14⟩ (.reg ⟨9⟩) (.reg ⟨280⟩)) s) = cnt s :=
    fr32 ar _ ⟨280⟩ rfl s 0
  refine good_next ar k386 rfl (by omega) ⟨?_, ?_, ?_⟩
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

theorem g387 (ar : Arith) (s : State) (h : Inv 387 s) : Good ar 387 s := by
  have hctl := control_guard_bra ⟨14⟩ ⟨3⟩ s.warp _ (h.f13 rfl)
  have h12 := h.f12 (by omega) (by omega)
  have h4 := h.f4 (by omega) (by omega)
  cases hb : (Kv s.params != cnt s) with
  | true =>
    rw [hb] at hctl
    have hne : Kv s.params ≠ cnt s := by simpa using hb
    have hne' : (Kv s.params).toNat ≠ (cnt s).toNat := fun e => hne (BitVec.eq_of_toNat_eq e)
    refine good_jump ar k387 hctl lbl3 (by omega) ⟨?_, ?_, ?_⟩
    · inv_split h
      · intro _ _ l; exact h.f8 (by omega) (by omega) l
      · intro _ _ l; exact h.f10 (by omega) (by omega) l
    · simp [epoch, ep]
    · simp [mu, Wf]; omega
  | false =>
    rw [hb] at hctl
    have heq : Kv s.params = cnt s := by simpa using hb
    have hs : step ar (guard ⟨14⟩ (bra ⟨3⟩)) s = s := rfl
    refine good_next' ar k387 hctl (by omega) ?_
    rw [hs]
    refine ⟨?_, ?_, ?_⟩
    · inv_split h
    · simp [epoch, ep, Nit_of_false h4, heq]
    · simp [mu, Wf]

theorem g198 (ar : Arith) (s : State) (h : Inv 198 s) : Good ar 198 s := by
  have hctl := control_guard_bra ⟨4⟩ ⟨5⟩ s.warp _ (h.f3 (by omega) (by omega))
  cases hb : (X s.params).slt 32 with
  | true =>
    rw [hb] at hctl
    refine good_jump ar k198 hctl lbl5 (by omega) ⟨?_, ?_, ?_⟩
    · inv_split h
    · simp [epoch, ep, Nit_of_true hb]
    · simp [mu, Wf]
  | false =>
    rw [hb] at hctl
    have hs : step ar (guard ⟨4⟩ (bra ⟨5⟩)) s = s := rfl
    refine good_next' ar k198 hctl (by omega) ?_
    rw [hs]
    refine ⟨?_, ?_, ?_⟩
    · inv_split h
      intro _ _ l; exact h.f2 (by omega) (by omega) l
    · simp [epoch, ep]
    · simp [mu, Wf]

theorem gbar (ar : Arith) (a : Nat) (s : State) (h : Inv a s) (hk : moeGemm1[a]? = some (bar_sync 0))
    (ha : a = 143 ∨ a = 286 ∨ a = 323 ∨ a = 349 ∨ a = 426 ∨ a = 468) : Good ar a s := by
  refine good_bar ar hk (by omega) ⟨h.next (by unfold notLo; omega) (by omega), ?_, ?_⟩
  · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [epoch, ep] <;> omega
  · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mu, Wf]

theorem g491 (ar : Arith) (s : State) (h : Inv 491 s) : Good ar 491 s := by
  have e := fpEq_of ar (guard ⟨18⟩ (st_global_v4_b32 ⟨⟨47⟩, 0⟩ #v[⟨210⟩, ⟨211⟩, ⟨212⟩, ⟨213⟩])) s rfl
  have hp1 : P1 s = true := h.g13 (by omega) (by omega)
  refine good_next ar k491 rfl (by omega) ⟨?_, ?_, ?_⟩
  · refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intros; omega)
  · unfold epoch
    rw [e.zf, e.cnt, e.par]
    simp [ep, zf, hp1]
  · simp [mu, Wf]

theorem g493 (ar : Arith) (s : State) : Good ar 493 s :=
  ⟨⟨493, Status.done⟩, s, warpStep_stop k493 (control_ret _), by simp [mu]⟩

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
    · exact g91 ar s h
    · exact g92 ar s h
    · exact gbar ar _ s h k143 (by omega)
    · exact g198 ar s h
    · exact g204 ar s h
    · exact g205 ar s h
    · exact g206 ar s h
    · exact g207 ar s h
    · exact g244 ar s h
    · exact g279 ar s h
    · exact gbar ar _ s h k286 (by omega)
    · exact gbar ar _ s h k323 (by omega)
    · exact gbar ar _ s h k349 (by omega)
    · exact g380 ar s h
    · exact g386 ar s h
    · exact g387 ar s h
    · exact gbar ar _ s h k426 (by omega)
    · exact gbar ar _ s h k468 (by omega)
    · exact g491 ar s h
    · exact g493 ar s
  · have hlt := h.lt
    have hk : moeGemm1[a]? = some moeGemm1[a] :=
      List.getElem?_eq_getElem (by rw [moeGemm1_length]; exact hlt)
    have hc := chkA_get hk
    simp only [chkA, Bool.and_eq_true, Bool.or_eq_true, hsp] at hc
    have hc1 := hc.1.resolve_left (by decide)
    simp [spList] at hsp
    have e := fpEq_of ar _ s hc1.2
    exact good_next ar hk hc1.1 (by omega) ⟨(h.frame e).next (by unfold notLo; omega) (by omega),
      epoch_next e (by unfold notEdge; omega), mu_next e (by unfold notEdge; omega) hlt⟩

theorem bar_of_sync {a : Nat} {w : WarpState} (h : atSync moeGemm1 a w) :
    a = 143 ∨ a = 286 ∨ a = 323 ∨ a = 349 ∨ a = 426 ∨ a = 468 := by
  obtain ⟨i, hk, hc⟩ := h
  have h1 := chkA_get hk
  have h2 := control_sync_isBar i w hc
  simp only [chkA, Bool.and_eq_true, Bool.or_eq_true, h2, Bool.not_true] at h1
  simpa [barList] using h1.2

theorem ep_bar {a : Nat} {s : State} (h : Inv a s)
    (ha : a = 143 ∨ a = 286 ∨ a = 323 ∨ a = 349 ∨ a = 426 ∨ a = 468) :
    (a = 143 ∧ epoch a s = 0) ∨
    (a = 286 ∧ epoch a s = 1 + 3 * (cnt s).toNat ∧ (cnt s).toNat < Nit s.params) ∨
    (a = 323 ∧ epoch a s = 2 + 3 * (cnt s).toNat ∧ (cnt s).toNat < Nit s.params) ∨
    (a = 349 ∧ epoch a s = 3 + 3 * (cnt s).toNat ∧ (cnt s).toNat < Nit s.params) ∨
    (a = 426 ∧ epoch a s = 1 + 3 * Nit s.params) ∨
    (a = 468 ∧ epoch a s = 2 + 3 * Nit s.params) := by
  have hN : 280 ≤ a → a ≤ 380 → (cnt s).toNat < Nit s.params := by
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
    (hp : s.params = s'.params) (hs : atSync moeGemm1 a s.warp)
    (hs' : atSync moeGemm1 a' s'.warp) (he : epoch a s = epoch a' s') : a = a' := by
  have h1 := ep_bar h.1 (bar_of_sync hs)
  have h2 := ep_bar h'.1 (bar_of_sync hs')
  rw [← hp] at h2
  omega

end TA

/-- termination certificate of kernel A -/
def certA (ar : Arith) : TCert ar moeGemm1 where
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

theorem moeGemm1_terminates' : TerminatesA := fun ar _ _ _ _ start hv =>
  (certA ar).gterminates start (fun k w l => by
    show (start.warp k w l).special SpecialReg.ctaidX = (start.warp k w 0).special SpecialReg.ctaidX
    rw [(hv k w l).2.1, (hv k w 0).2.1])
