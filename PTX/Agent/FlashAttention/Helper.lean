import Agent.FlashAttention.Spec
import Agent.FlashAttention.KernelB

--- AGENT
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
      acc.2.write32 (addr.read (before lane).r64)
        (ar.addF16x2 (acc.2.read32 (addr.read (before lane).r64)) (src.read (before lane).r32)))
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
    simp only [stepActive, onActive, stepLdmatrix, stepShflBfly, Instr.wr32, Instr.wr16, Instr.wrP]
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


theorem storeLanes_congr {w : Nat} (act : Fin 32 → Bool) (w1 w2 : WarpState)
    (wr : LaneState → Mem w → Mem w) (mem : Mem w) (h : ∀ l, wr (w1 l) = wr (w2 l)) :
    storeLanes act w1 wr mem = storeLanes act w2 wr mem := by
  unfold storeLanes
  congr 1
  funext m l
  rw [h]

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
  | selp_b32 _ a b _ => a.ok e32 && b.ok e32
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
  | guard _ i | guard_not _ i => i.safe e16 e32
  | _ => true

local macro "pl_tac" h:ident hs:ident : tactic => `(tactic| (
  try simp only [Instr.safe, Bool.and_eq_true] at $hs:ident
  simp only [stepActive]
  refine StEq.onAct $h (fun l => ?_)
  have hl := ($h).lane l
  first
    | exact LaneEq.set32 hl (by simp [Src.rc32 hl, Src.rc16 hl, MovSrc32.rc hl, hl.r64, hl.special, hl.pred, ($h).params, ($h).global, ($h).shared, *])
    | exact LaneEq.set64 hl (by simp [Src.rc32 hl, Src.rc16 hl, MovSrc32.rc hl, hl.r64, hl.special, hl.pred, ($h).params, ($h).global, ($h).shared, *])
    | exact LaneEq.set16 hl (by simp [Src.rc32 hl, Src.rc16 hl, MovSrc32.rc hl, hl.r64, hl.special, hl.pred, ($h).params, ($h).global, ($h).shared, *])
    | exact LaneEq.setPred hl (by simp [Src.rc32 hl, Src.rc16 hl, MovSrc32.rc hl, hl.r64, hl.special, hl.pred, ($h).params, ($h).global, ($h).shared, *])))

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
    rw [ea, h.shared]
    exact LaneEq.set32 (LaneEq.set32 hl rfl) rfl
  | ld_global_v4_b32 dst addr =>
    intro act s t _ h
    simp only [stepActive]
    refine StEq.onAct h (fun l => ?_)
    have hl := h.lane l
    have ea : addr.read (s.warp l).r64 = addr.read (t.warp l).r64 := by
      simp only [Addr.read, hl.r64]
    rw [ea, h.global]
    exact LaneEq.set32 (LaneEq.set32 (LaneEq.set32 (LaneEq.set32 hl rfl) rfl) rfl) rfl
  | st_shared_b32 addr src =>
    intro act s t hs h
    simp only [Instr.safe, Bool.and_eq_true, Bool.not_eq_true'] at hs
    simp only [stepActive]
    refine ⟨h.lane, ?_, h.global, h.async, h.params⟩
    simp only [h.shared]
    exact storeLanes_congr _ _ _ _ _ (fun l => by
      funext m
      simp only [Addr.read, (h.lane l).r32 _ hs.1, Src.rc32 (h.lane l) src hs.2])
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
  simp only [set32_r32, ea, h.global]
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

namespace OPT

/-- index of a `mov` that kernel B does not have, the register that it writes, and the index of
the instruction (`ld.global.v4` or `mma`) that writes this register again -/
def wins : List (Nat × Nat × Nat) := [
  (67, 94, 71), (68, 95, 71), (69, 96, 71), (70, 97, 71), (72, 98, 76), (73, 99, 76),
  (74, 100, 76), (75, 101, 76), (77, 102, 81), (78, 103, 81), (79, 104, 81), (80, 105, 81),
  (82, 106, 86), (83, 107, 86), (84, 108, 86), (85, 109, 86), (87, 110, 91), (88, 111, 91),
  (89, 112, 91), (90, 113, 91), (92, 114, 96), (93, 115, 96), (94, 116, 96), (95, 117, 96),
  (97, 118, 101), (98, 119, 101), (99, 120, 101), (100, 121, 101), (102, 122, 106), (103, 123, 106),
  (104, 124, 106), (105, 125, 106), (700, 376, 704), (701, 377, 704), (702, 378, 704), (703, 379, 704),
  (709, 380, 713), (710, 381, 713), (711, 382, 713), (712, 383, 713), (718, 384, 722), (719, 385, 722),
  (720, 386, 722), (721, 387, 722), (727, 388, 731), (728, 389, 731), (729, 390, 731), (730, 391, 731),
  (736, 392, 740), (737, 393, 740), (738, 394, 740), (739, 395, 740), (745, 396, 749), (746, 397, 749),
  (747, 398, 749), (748, 399, 749), (754, 400, 758), (755, 401, 758), (756, 402, 758), (757, 403, 758),
  (763, 404, 767), (764, 405, 767), (765, 406, 767), (766, 407, 767), (993, 509, 997), (994, 510, 997),
  (995, 511, 997), (996, 512, 997), (998, 519, 1002), (999, 520, 1002), (1000, 521, 1002), (1001, 522, 1002),
  (1003, 525, 1007), (1004, 526, 1007), (1005, 527, 1007), (1006, 528, 1007), (1008, 533, 1012), (1009, 534, 1012),
  (1010, 535, 1012), (1011, 536, 1012), (1013, 537, 1017), (1014, 538, 1017), (1015, 539, 1017), (1016, 540, 1017),
  (1018, 545, 1022), (1019, 546, 1022), (1020, 547, 1022), (1021, 548, 1022), (1023, 549, 1027), (1024, 550, 1027),
  (1025, 551, 1027), (1026, 552, 1027), (1028, 558, 1031), (1029, 559, 1031), (1030, 560, 1031)]

/-- the `mov` of `wins` that are copies of a register: index of the `mov`, the register that it
writes, the register that it reads, and the index of the `mma` that reads the copy as `c` and
writes the register again. In kernel B this `mma` reads the source register directly. -/
def cwins : List (Nat × Nat × Nat × Nat) := [
  (993, 509, 557, 997), (994, 510, 557, 997), (995, 511, 557, 997), (996, 512, 557, 997), (998, 519, 557, 1002),
  (999, 520, 557, 1002), (1000, 521, 557, 1002), (1001, 522, 557, 1002), (1003, 525, 557, 1007), (1004, 526, 557, 1007),
  (1005, 527, 557, 1007), (1006, 528, 557, 1007), (1008, 533, 557, 1012), (1009, 534, 557, 1012), (1010, 535, 557, 1012),
  (1011, 536, 557, 1012), (1013, 537, 557, 1017), (1014, 538, 557, 1017), (1015, 539, 557, 1017), (1016, 540, 557, 1017),
  (1018, 545, 557, 1022), (1019, 546, 557, 1022), (1020, 547, 557, 1022), (1021, 548, 557, 1022), (1023, 549, 557, 1027),
  (1024, 550, 557, 1027), (1025, 551, 557, 1027), (1026, 552, 557, 1027), (1028, 558, 557, 1031), (1029, 559, 557, 1031),
  (1030, 560, 557, 1031)]

/-- the copy is in use at instruction `a` -/
def cAct (w : Nat × Nat × Nat × Nat) (a : Nat) : Bool := decide (w.1 < a) && decide (a ≤ w.2.2.2)

/-- no copy is in use at instruction `a` -/
def noC (a : Nat) : Bool := cwins.all fun w => !cAct w a

/-- the window is open at instruction `a`: the register can be different in A and B -/
def actW (w : Nat × Nat × Nat) (a : Nat) : Bool := decide (w.1 < a) && decide (a ≤ w.2.2)

/-- registers that can be different in A and B before instruction `a` -/
def ig (a : Nat) (r : Reg32) : Bool := wins.any fun w => w.2.1 == r.id && actW w a

inductive Kind where
  | gen
  | dead (d : Nat)
  | copy (d s : Nat)
  | ldg
  | cmma (s : Nat)

/-- the kind of each instruction of kernel A (a table; `chk_all` makes sure that it is correct) -/
def kinds : List Kind := [
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .dead 94, .dead 95, .dead 96, .dead 97, .ldg,
  .dead 98, .dead 99, .dead 100, .dead 101, .ldg, .dead 102, .dead 103, .dead 104, .dead 105, .ldg, .dead 106, .dead 107,
  .dead 108, .dead 109, .ldg, .dead 110, .dead 111, .dead 112, .dead 113, .ldg, .dead 114, .dead 115, .dead 116, .dead 117,
  .ldg, .dead 118, .dead 119, .dead 120, .dead 121, .ldg, .dead 122, .dead 123, .dead 124, .dead 125, .ldg, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .dead 376, .dead 377, .dead 378, .dead 379, .ldg, .gen, .gen, .gen,
  .gen, .dead 380, .dead 381, .dead 382, .dead 383, .ldg, .gen, .gen, .gen, .gen, .dead 384, .dead 385,
  .dead 386, .dead 387, .ldg, .gen, .gen, .gen, .gen, .dead 388, .dead 389, .dead 390, .dead 391, .ldg,
  .gen, .gen, .gen, .gen, .dead 392, .dead 393, .dead 394, .dead 395, .ldg, .gen, .gen, .gen,
  .gen, .dead 396, .dead 397, .dead 398, .dead 399, .ldg, .gen, .gen, .gen, .gen, .dead 400, .dead 401,
  .dead 402, .dead 403, .ldg, .gen, .gen, .gen, .gen, .dead 404, .dead 405, .dead 406, .dead 407, .ldg,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .copy 509 557, .copy 510 557, .copy 511 557,
  .copy 512 557, .cmma 557, .copy 519 557, .copy 520 557, .copy 521 557, .copy 522 557, .cmma 557, .copy 525 557, .copy 526 557, .copy 527 557, .copy 528 557, .cmma 557,
  .copy 533 557, .copy 534 557, .copy 535 557, .copy 536 557, .cmma 557, .copy 537 557, .copy 538 557, .copy 539 557, .copy 540 557, .cmma 557, .copy 545 557, .copy 546 557,
  .copy 547 557, .copy 548 557, .cmma 557, .copy 549 557, .copy 550 557, .copy 551 557, .copy 552 557, .cmma 557, .copy 558 557, .copy 559 557, .copy 560 557, .cmma 557,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen]

def kind (a : Nat) : Kind := (kinds.drop a).headD Kind.gen

def rem (a : Nat) : Bool :=
  match kind a with
  | Kind.dead _ => true
  | Kind.copy _ _ => true
  | _ => false

/-- the 4 `c` registers of the changed `mma` -/
def cvec (s : Nat) : Vector Reg32 4 := #v[⟨s⟩, ⟨s⟩, ⟨s⟩, ⟨s⟩]

theorem cvec_get (s : Nat) (i : Nat) (hi : i < 4) : (cvec s)[i] = ⟨s⟩ := by
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | n + 4, h => exact absurd h (by omega)

def setC (s : Nat) : Instr → Instr
  | mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops =>
      mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 { ops with c := cvec s }
  | i => i

/-- the instruction of kernel B for instruction `a` of kernel A (if B has it) -/
def tr (a : Nat) (i : Instr) : Instr :=
  match kind a with
  | Kind.cmma s => setC s i
  | _ => i

def optK : List Kind → List Instr → List Instr
  | _, [] => []
  | ks, i :: is =>
    match ks.headD Kind.gen with
    | Kind.dead _ => optK ks.tail is
    | Kind.copy _ _ => optK ks.tail is
    | Kind.cmma s => setC s i :: optK ks.tail is
    | _ => i :: optK ks.tail is

def optFrom (a : Nat) (l : List Instr) : List Instr := optK (kinds.drop a) l

theorem optFrom_nil (a : Nat) : optFrom a [] = [] := by
  unfold optFrom optK; rfl

theorem optK_aux (k : Kind) (X : List Instr) (i : Instr) :
    (match k with
      | Kind.dead _ => X
      | Kind.copy _ _ => X
      | Kind.cmma s => setC s i :: X
      | _ => i :: X) =
    if (match k with
        | Kind.dead _ => true
        | Kind.copy _ _ => true
        | _ => false) = true then X
    else (match k with
        | Kind.cmma s => setC s i
        | _ => i) :: X := by
  cases k <;> simp

theorem optFrom_cons (a : Nat) (i : Instr) (is : List Instr) :
    optFrom a (i :: is) = if rem a then optFrom (a + 1) is else tr a i :: optFrom (a + 1) is := by
  simp only [optFrom, optK, rem, tr, kind, List.tail_drop]
  exact optK_aux _ _ _

def fK : List Kind → Nat → Nat
  | _, 0 => 0
  | ks, k + 1 =>
    (match ks.headD Kind.gen with
      | Kind.dead _ => 0
      | Kind.copy _ _ => 0
      | _ => 1) + fK ks.tail k

def fFrom (a k : Nat) : Nat := fK (kinds.drop a) k

theorem fFrom_zero (a : Nat) : fFrom a 0 = 0 := by
  simp only [fFrom, fK]

theorem fK_aux (k : Kind) (n : Nat) :
    (match k with
      | Kind.dead _ => 0
      | Kind.copy _ _ => 0
      | _ => 1) + n =
    (if (match k with
        | Kind.dead _ => true
        | Kind.copy _ _ => true
        | _ => false) = true then 0 else 1) + n := by
  cases k <;> rfl

theorem fFrom_cons (a k : Nat) :
    fFrom a (k + 1) = (if rem a then 0 else 1) + fFrom (a + 1) k := by
  simp only [fFrom, fK, rem, kind, List.tail_drop]
  exact fK_aux _ _

def f (a : Nat) : Nat := fFrom 0 a

theorem B_eq : flashAttentionB = optFrom 0 flashAttention := by rfl

theorem B_length : flashAttentionB.length = 1773 := by decide +kernel

theorem f_len : f 1868 = 1773 := by decide +kernel

theorem fFrom_succ (k : Nat) : ∀ a, fFrom a (k + 1) = fFrom a k + (if rem (a + k) then 0 else 1) := by
  induction k with
  | zero => intro a; simp [fFrom_cons, fFrom_zero]
  | succ k ih =>
    intro a
    have e1 : fFrom a (k + 1 + 1) = (if rem a then 0 else 1) + fFrom (a + 1) (k + 1) :=
      fFrom_cons _ _
    have e2 : fFrom a (k + 1) = (if rem a then 0 else 1) + fFrom (a + 1) k := fFrom_cons _ _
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
    rem (a + k) = false → (optFrom a l)[fFrom a k]? = some (tr (a + k) i) := by
  intro l
  induction l with
  | nil => intro a k i h; simp at h
  | cons x xs ih =>
    intro a k i h hr
    cases k with
    | zero =>
      simp at h; subst h
      simp only [Nat.add_zero] at hr
      simp [optFrom_cons, fFrom_zero, hr]
    | succ k =>
      simp at h
      have hr' : rem (a + 1 + k) = false := by rw [← hr]; congr 1; omega
      have := ih (a + 1) k i h hr'
      rw [show a + 1 + k = a + (k + 1) by omega] at this
      cases hra : rem a with
      | true => simp [optFrom_cons, fFrom_cons, hra, this]
      | false =>
        simp only [optFrom_cons, fFrom_cons, hra, Bool.false_eq_true, ite_false]
        rw [Nat.add_comm 1, List.getElem?_cons_succ]; exact this

theorem B_get {a : Nat} {i : Instr} (h : flashAttention[a]? = some i) (hr : rem a = false) :
    flashAttentionB[f a]? = some (tr a i) := by
  have := optFrom_get flashAttention 0 a i h (by simpa using hr)
  rw [B_eq]
  simpa [f] using this

theorem f_keep {a : Nat} (h : rem a = false) : f (a + 1) = f a + 1 := by
  rw [f_succ, h]; rfl

theorem f_drop {a : Nat} (h : rem a = true) : f (a + 1) = f a := by
  rw [f_succ, h]; rfl

/-! ## the relation between a warp of A and a warp of B -/

/-- relation between the state of a warp of A at instruction `a` and of the same warp of B:
all is equal but the registers that the removed `mov` write, and a copy that is in use has in A
the value that its source register has in B -/
structure Rs (a : Nat) (sA sB : State) : Prop where
  eq : StEq (fun _ => false) (ig a) sA sB
  cp : ∀ w, w ∈ cwins → cAct w a = true →
    ∀ l, (sA.warp l).r32 ⟨w.2.1⟩ = (sB.warp l).r32 ⟨w.2.2.1⟩

theorem ig_true {a : Nat} {r : Reg32} (h : ig a r = true) :
    ∃ w, w ∈ wins ∧ w.2.1 = r.id ∧ actW w a = true := by
  simp only [ig, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨w, hw, h1, h2⟩ := h
  exact ⟨w, hw, h1, h2⟩

theorem ig_of {a : Nat} {r : Reg32} {w : Nat × Nat × Nat} (hw : w ∈ wins) (h1 : w.2.1 = r.id)
    (h2 : actW w a = true) : ig a r = true := by
  simp only [ig, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨w, hw, h1, h2⟩

/-- each window that is open at `a` is open at `a'` -/
def igSub (a a' : Nat) : Bool := wins.all fun w => !actW w a || actW w a'

theorem igSub_imp {a a' : Nat} (h : igSub a a' = true) (r : Reg32) (hr : ig a' r = false) :
    ig a r = false := by
  cases hx : ig a r with
  | false => rfl
  | true =>
    obtain ⟨w, hw, h1, h2⟩ := ig_true hx
    have := List.all_eq_true.1 h w hw
    rw [h2] at this
    rw [ig_of hw h1 (by simpa using this)] at hr
    cases hr

theorem Rs.of_noC {a : Nat} {sA sB : State} (h : StEq (fun _ => false) (ig a) sA sB)
    (hn : noC a = true) : Rs a sA sB :=
  ⟨h, fun w hw hact => by
    have := List.all_eq_true.1 hn w hw
    rw [hact] at this; cases this⟩

theorem Rs.weaken {a a' : Nat} {sA sB : State} (h : Rs a sA sB) (hs : igSub a a' = true)
    (hn : noC a' = true) : Rs a' sA sB := Rs.of_noC (StEq.mono (igSub_imp hs) h.eq) hn

theorem Rs.init (s : State) : Rs 0 s s :=
  ⟨⟨fun l => ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩,
    fun w _ hact => by simp [cAct] at hact⟩

theorem Rs.stable {a : Nat} {sA sB : State} (sh : SharedMem) (gl : GlobalMem) (h : Rs a sA sB) :
    Rs a { sA with shared := sh, global := gl } { sB with shared := sh, global := gl } :=
  ⟨⟨h.eq.lane, rfl, rfl, h.eq.async, h.eq.params⟩, h.cp⟩

/-- step of an instruction that is the same in A and in B -/
theorem gen_step (ar : Arith) {a : Nat} {i : Instr} {sA sB : State} (hR : Rs a sA sB)
    (hsafe : i.safe (fun _ => false) (ig a) = true) (hsub : igSub a (a + 1) = true)
    (hn : noC (a + 1) = true) : Rs (a + 1) (step ar i sA) (step ar i sB) :=
  Rs.of_noC (StEq.mono (igSub_imp hsub) (stepActive_congr ar i _ _ _ hsafe hR.eq)) hn

def jumpOK (a : Nat) (i : Instr) : Bool :=
  match i.core with
  | bra t | bra_uni t =>
    (match findLabel flashAttention t with
     | some a' => (findLabel flashAttentionB t == some (f a')) && igSub a a' && noC a'
     | none => false)
  | _ => true

theorem jumpOK_use {a a' : Nat} {i : Instr} {t : Label} (h : jumpOK a i = true)
    (hc : i.core = bra t ∨ i.core = bra_uni t) (hf : findLabel flashAttention t = some a') :
    (findLabel flashAttentionB t = some (f a') ∧ igSub a a' = true) ∧ noC a' = true := by
  unfold jumpOK at h
  rcases hc with hc | hc <;> rw [hc] at h <;>
    simp only [hf, Bool.and_eq_true, beq_iff_eq] at h <;> exact h

theorem jumpOK_label {a : Nat} {i : Instr} {t : Label} (h : jumpOK a i = true)
    (hc : i.core = bra t ∨ i.core = bra_uni t) : ∃ a', findLabel flashAttention t = some a' := by
  unfold jumpOK at h
  cases hf : findLabel flashAttention t with
  | some a' => exact ⟨a', rfl⟩
  | none => rcases hc with hc | hc <;> rw [hc] at h <;> simp [hf] at h

theorem onActive_true {α : Type} (a b : Fin 32 → α) : onActive (fun _ => true) a b = b := by
  funext l; simp [onActive]

def isMovImm (i : Instr) (d : Nat) : Bool :=
  match i with
  | mov_u32 dst (MovSrc32.src (Src.imm _)) => dst == (⟨d⟩ : Reg32)
  | _ => false

theorem isMovImm_eff (ar : Arith) {i : Instr} {d : Nat} (h : isMovImm i d = true) (s : State) :
    i.plain = true ∧
    ∃ v, step ar i s = { s with warp := fun l => LaneState.set32 (s.warp l) ⟨d⟩ v } := by
  unfold isMovImm at h
  split at h
  · next dst v =>
    simp only [beq_iff_eq] at h
    refine ⟨rfl, v, ?_⟩
    simp only [step, stepActive, MovSrc32.read, Src.read, h, onActive_true]
  · cases h

/-- A writes a register that is not read before the next write: B does no step -/
theorem dead_step (ar : Arith) {a : Nat} {i : Instr} {d : Nat} {sA sB : State}
    (hR : Rs a sA sB) (hi : isMovImm i d = true) (hd : ig (a + 1) ⟨d⟩ = true)
    (hsub : igSub a (a + 1) = true) (hn : noC (a + 1) = true) : Rs (a + 1) (step ar i sA) sB := by
  obtain ⟨_, v, heff⟩ := isMovImm_eff ar hi sA
  have h' := StEq.mono (igSub_imp hsub) hR.eq
  rw [heff]
  exact Rs.of_noC
    ⟨fun l => LaneEq.set32_left (h'.lane l) _ hd, h'.shared, h'.global, h'.async, h'.params⟩ hn

def isCopy (i : Instr) (d s : Nat) : Bool :=
  match i with
  | mov_b32 dst (Src.reg src) => dst == (⟨d⟩ : Reg32) && src == (⟨s⟩ : Reg32)
  | _ => false

theorem isCopy_eff (ar : Arith) {i : Instr} {d s : Nat} (h : isCopy i d s = true) (st : State) :
    i.plain = true ∧ step ar i st =
      { st with warp := fun l => LaneState.set32 (st.warp l) ⟨d⟩ ((st.warp l).r32 ⟨s⟩) } := by
  unfold isCopy at h
  split at h
  · next dst src =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨rfl, ?_⟩
    simp only [step, stepActive, Src.read, h.1, h.2, onActive_true]
  · cases h

/-- the copies that are in use after the `mov` at `a`: this copy, or a copy of a different
register that was in use before -/
def copyOK (a d s : Nat) : Bool :=
  cwins.all fun w => !cAct w (a + 1) || (w.2.1 == d && w.2.2.1 == s) ||
    (cAct w a && w.2.1 != d)

/-- A copies a register: B does no step -/
theorem copy_step (ar : Arith) {a : Nat} {i : Instr} {d s : Nat} {sA sB : State}
    (hR : Rs a sA sB) (hi : isCopy i d s = true) (hd : ig (a + 1) ⟨d⟩ = true)
    (hs : ig a ⟨s⟩ = false) (hsub : igSub a (a + 1) = true) (hok : copyOK a d s = true) :
    Rs (a + 1) (step ar i sA) sB := by
  obtain ⟨_, heff⟩ := isCopy_eff ar hi sA
  have h' := StEq.mono (igSub_imp hsub) hR.eq
  rw [heff]
  refine ⟨⟨fun l => LaneEq.set32_left (h'.lane l) _ hd, h'.shared, h'.global, h'.async,
    h'.params⟩, fun w hw hact l => ?_⟩
  have := List.all_eq_true.1 hok w hw
  simp only [hact, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq] at this
  simp only [set32_r32]
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, ite_eq_left rfl]
    exact (hR.eq.lane l).r32 _ hs
  · rw [ite_eq_right (by intro e; apply h2; exact congrArg Reg.id e)]
    exact hR.cp w hw h1 l

def ldgParts : Instr → Option (Vector Reg32 4 × Addr 64)
  | ld_global_v4_b32 dst addr => some (dst, addr)
  | _ => none

theorem ldgParts_eq {i : Instr} {dst : Vector Reg32 4} {addr : Addr 64}
    (h : ldgParts i = some (dst, addr)) : i = ld_global_v4_b32 dst addr := by
  unfold ldgParts at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1, h.2]
  · cases h

/-- each window that is open at `a` is open at `a + 1` or its register is written by the load -/
def ldgOK (a : Nat) (dst : Vector Reg32 4) : Bool :=
  wins.all fun w => !actW w a || actW w (a + 1) ||
    (dst[0].id == w.2.1 || dst[1].id == w.2.1 || dst[2].id == w.2.1 || dst[3].id == w.2.1)

theorem ldgOK_use {a : Nat} {dst : Vector Reg32 4} (hok : ldgOK a dst = true) (r : Reg32)
    (hr : ig (a + 1) r = false) :
    ig a r = false ∨ (r == dst[0] || r == dst[1] || r == dst[2] || r == dst[3]) = true := by
  cases hx : ig a r with
  | false => exact Or.inl rfl
  | true =>
    right
    obtain ⟨w, hw, h1, h2⟩ := ig_true hx
    have := List.all_eq_true.1 hok w hw
    simp only [h2, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h3 | h3
    · rw [ig_of hw h1 h3] at hr; cases hr
    · have hreg : ∀ k : Reg32, k.id = w.2.1 → r = k := by
        intro k hk; cases r; cases k; simp only at h1 hk; simp only [Reg.mk.injEq]; omega
      simp only [Bool.or_eq_true, beq_iff_eq]
      rcases h3 with ((h3 | h3) | h3) | h3
      · exact Or.inl (Or.inl (Or.inl (hreg _ h3)))
      · exact Or.inl (Or.inl (Or.inr (hreg _ h3)))
      · exact Or.inl (Or.inr (hreg _ h3))
      · exact Or.inr (hreg _ h3)

theorem ldg_step (ar : Arith) {a : Nat} {dst : Vector Reg32 4} {addr : Addr 64} {sA sB : State}
    (hR : Rs a sA sB) (hok : ldgOK a dst = true) (hn : noC (a + 1) = true) :
    Rs (a + 1) (step ar (ld_global_v4_b32 dst addr) sA) (step ar (ld_global_v4_b32 dst addr) sB) := by
  refine Rs.of_noC (StEq.mono (fun r hr => ?_) (ldg_congr ar dst addr hR.eq)) hn
  rcases ldgOK_use hok r hr with h | h
  · simp [h]
  · simp only [h, Bool.not_true, Bool.and_false]

def mmaParts : Instr → Option MmaOperands
  | mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops => some ops
  | _ => none

theorem mmaParts_eq {i : Instr} {ops : MmaOperands} (h : mmaParts i = some ops) :
    i = mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops := by
  unfold mmaParts at h
  split at h
  · simp only [Option.some.injEq] at h
    rw [h]
  · cases h

/-- each `c` register of the `mma` is the register `s`, or a copy of `s` that is in use -/
def cOK (a : Nat) (c : Vector Reg32 4) (s : Nat) : Bool :=
  (List.finRange 4).all fun k => (c[k] == (⟨s⟩ : Reg32) && !ig a ⟨s⟩) ||
    cwins.any fun w => cAct w a && w.2.1 == c[k].id && w.2.2.1 == s

/-- A does `mma` with copies of register `s` as `c`: B does `mma` with `s` as `c` -/
theorem mma_step (ar : Arith) {a s : Nat} {ops : MmaOperands} {sA sB : State}
    (hR : Rs a sA sB) (ha : vok (ig a) ops.a = true) (hb : vok (ig a) ops.b = true)
    (hc : cOK a ops.c s = true) (hok : ldgOK a ops.d = true) (hn : noC (a + 1) = true) :
    Rs (a + 1) (step ar (mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops) sA)
      (step ar (mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 { ops with c := cvec s }) sB) := by
  refine Rs.of_noC (mma_congr ar ops (cvec s) hR.eq ha hb (fun l i hi => ?_) (ldgOK_use hok)) hn
  rw [cvec_get s i hi]
  have := List.all_eq_true.1 hc ⟨i, hi⟩ (List.mem_finRange _)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.any_eq_true] at this
  rcases this with ⟨h1, h2⟩ | ⟨w, hw, ⟨h1, h2⟩, h3⟩
  · have e : ops.c[i] = (⟨s⟩ : Reg32) := h1
    rw [e]
    exact (hR.eq.lane l).r32 _ h2
  · have e : ops.c[i] = (⟨w.2.1⟩ : Reg32) := by
      have h2' : w.2.1 = (ops.c[i]).id := h2
      rw [h2']
    rw [e, ← h3]
    exact hR.cp w hw h1 l

/-! ## the check of all instructions of kernel A -/

def chkK (kd : Kind) (a : Nat) (i : Instr) : Bool :=
  match kd with
  | Kind.gen =>
      i.safe (fun _ => false) (ig a) && igSub a (a + 1) && jumpOK a i && (i.plain || i.noShfl) &&
        noC (a + 1)
  | Kind.dead d => isMovImm i d && ig (a + 1) ⟨d⟩ && igSub a (a + 1) && noC (a + 1)
  | Kind.copy d s =>
      isCopy i d s && ig (a + 1) ⟨d⟩ && !ig a ⟨s⟩ && igSub a (a + 1) && copyOK a d s
  | Kind.ldg =>
      match ldgParts i with
      | some (dst, _) => ldgOK a dst && noC (a + 1)
      | none => false
  | Kind.cmma s =>
      match mmaParts i with
      | some ops => vok (ig a) ops.a && vok (ig a) ops.b && cOK a ops.c s && ldgOK a ops.d &&
          noC (a + 1)
      | none => false

def chk (a : Nat) (i : Instr) : Bool := chkK (kind a) a i

/-- `chkK` for each instruction of a list, with its kind from a list of kinds -/
def allZ : Nat → List Kind → List Instr → Bool
  | _, _, [] => true
  | a, ks, i :: is => chkK (ks.headD Kind.gen) a i && allZ (a + 1) ks.tail is

theorem drop_tail' (ks : List Kind) (k : Nat) : ks.tail.drop k = ks.drop (k + 1) := by
  cases ks <;> simp

theorem allZ_get : ∀ (l : List Instr) (ks : List Kind) (a : Nat), allZ a ks l = true →
    ∀ (k : Nat) (i : Instr), l[k]? = some i →
      chkK ((ks.drop k).headD Kind.gen) (a + k) i = true := by
  intro l
  induction l with
  | nil => intro ks a _ k i hk; simp at hk
  | cons x xs ih =>
    intro ks a h k i hk
    simp only [allZ, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simpa using h.1
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      have := ih ks.tail (a + 1) h.2 k i hk
      rw [drop_tail', show a + 1 + k = a + (k + 1) by omega] at this
      exact this

theorem chk_all : allZ 0 kinds flashAttention = true := by decide +kernel

theorem chk_get {a : Nat} {i : Instr} (h : flashAttention[a]? = some i) : chk a i = true := by
  have := allZ_get flashAttention kinds 0 chk_all a i h
  simpa [chk, kind] using this

/-! ## the simulation of kernel A by kernel B -/

theorem tr_of_gen {a : Nat} (i : Instr) (h : kind a = Kind.gen) : tr a i = i := by
  simp only [tr, h]

theorem tr_of_ldg {a : Nat} (i : Instr) (h : kind a = Kind.ldg) : tr a i = i := by
  simp only [tr, h]

theorem tr_of_cmma {a s : Nat} (ops : MmaOperands) (h : kind a = Kind.cmma s) :
    tr a (mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops) =
      mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 { ops with c := cvec s } := by
  simp only [tr, h, setC]

/-- one step of a warp of A: B does the related step or no step -/
theorem sim_step (ar : Arith) (a : Nat) (sA sB : State) (pA : Pos) (sA' : State)
    (hR : Rs a sA sB) (hw : warpStep ar flashAttention a sA = some (pA, sA')) :
    (pA = ⟨a + 1, Status.running⟩ ∧ f (a + 1) = f a ∧ Rs (a + 1) sA' sB) ∨
    (∃ sB', warpStep ar flashAttentionB (f a) sB = some (⟨f pA.pc, pA.status⟩, sB') ∧
       sA'.shared = sB'.shared ∧ sA'.global = sB'.global ∧
       match pA.status with
       | Status.running => Rs pA.pc sA' sB'
       | Status.waiting => f (a + 1) = f a + 1 ∧ Rs (a + 1) sA' sB'
       | Status.done => True) := by
  obtain ⟨i, hk, hcase⟩ := warpStep_cases hw
  have hc := chk_get hk
  have hpred : ∀ l, (sA.warp l).pred = (sB.warp l).pred := fun l => (hR.eq.lane l).pred
  unfold chk chkK at hc
  cases hkind : kind a with
  | gen =>
    rw [hkind] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨hsafe, hsub⟩, hjump⟩, hpl⟩, hn⟩ := hc
    have hctl : i.control sA.warp = i.control sB.warp := control_congr' i _ _ hpred hpl
    have hrem : rem a = false := by simp only [rem, hkind]
    have hB := B_get hk hrem
    rw [tr_of_gen i hkind] at hB
    right
    rcases hcase with ⟨hctlA, rfl, rfl⟩ | ⟨hctlA, rfl, rfl⟩ | ⟨t, a', hctlA, hf, rfl, rfl⟩ |
      ⟨hctlA, rfl, rfl⟩
    · exact ⟨sB, warpStep_stop hB (hctl ▸ hctlA), hR.eq.shared, hR.eq.global, trivial⟩
    · exact ⟨sB, warpStep_sync hB (hctl ▸ hctlA), hR.eq.shared, hR.eq.global, f_keep hrem,
        hR.weaken hsub hn⟩
    · obtain ⟨⟨hfB, hsub'⟩, hn'⟩ := jumpOK_use hjump (control_jump_core i _ t hctlA) hf
      exact ⟨sB, warpStep_jump hB (hctl ▸ hctlA) hfB, hR.eq.shared, hR.eq.global,
        hR.weaken hsub' hn'⟩
    · have hR' := gen_step ar hR hsafe hsub hn
      refine ⟨step ar i sB, ?_, hR'.eq.shared, hR'.eq.global, hR'⟩
      rw [warpStep_next hB (hctl ▸ hctlA)]
      simp only [f_keep hrem]
  | dead d =>
    rw [hkind] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hmov, hd⟩, hsub⟩, hn⟩ := hc
    have hrem : rem a = true := by simp only [rem, hkind]
    have hpl : i.control sA.warp = some Control.next :=
      control_plain _ _ (isMovImm_eff ar hmov sA).1
    left
    rcases hcase with ⟨hctlA, _⟩ | ⟨hctlA, _⟩ | ⟨t, a', hctlA, _⟩ | ⟨_, rfl, rfl⟩
    · rw [hpl] at hctlA; cases hctlA
    · rw [hpl] at hctlA; cases hctlA
    · rw [hpl] at hctlA; cases hctlA
    · exact ⟨rfl, f_drop hrem, dead_step ar hR hmov hd hsub hn⟩
  | copy d s =>
    rw [hkind] at hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨hmov, hd⟩, hs⟩, hsub⟩, hok⟩ := hc
    have hrem : rem a = true := by simp only [rem, hkind]
    have hpl : i.control sA.warp = some Control.next :=
      control_plain _ _ (isCopy_eff ar hmov sA).1
    left
    rcases hcase with ⟨hctlA, _⟩ | ⟨hctlA, _⟩ | ⟨t, a', hctlA, _⟩ | ⟨_, rfl, rfl⟩
    · rw [hpl] at hctlA; cases hctlA
    · rw [hpl] at hctlA; cases hctlA
    · rw [hpl] at hctlA; cases hctlA
    · exact ⟨rfl, f_drop hrem, copy_step ar hR hmov hd hs hsub hok⟩
  | ldg =>
    rw [hkind] at hc
    have hrem : rem a = false := by simp only [rem, hkind]
    have hB := B_get hk hrem
    rw [tr_of_ldg i hkind] at hB
    cases hparts : ldgParts i with
    | none => rw [hparts] at hc; cases hc
    | some q =>
      obtain ⟨dst, addr⟩ := q
      rw [hparts] at hc
      simp only [Bool.and_eq_true] at hc
      have hi := ldgParts_eq hparts
      subst hi
      have hplA : (ld_global_v4_b32 dst addr).control sA.warp = some Control.next :=
        control_plain _ _ rfl
      have hplB : (ld_global_v4_b32 dst addr).control sB.warp = some Control.next :=
        control_plain _ _ rfl
      right
      rcases hcase with ⟨hctlA, _⟩ | ⟨hctlA, _⟩ | ⟨t, a', hctlA, _⟩ | ⟨_, rfl, rfl⟩
      · rw [hplA] at hctlA; cases hctlA
      · rw [hplA] at hctlA; cases hctlA
      · rw [hplA] at hctlA; cases hctlA
      · have hR' := ldg_step ar (addr := addr) hR hc.1 hc.2
        refine ⟨step ar (ld_global_v4_b32 dst addr) sB, ?_, hR'.eq.shared, hR'.eq.global, hR'⟩
        rw [warpStep_next hB hplB]
        simp only [f_keep hrem]
  | cmma s =>
    rw [hkind] at hc
    have hrem : rem a = false := by simp only [rem, hkind]
    have hB := B_get hk hrem
    cases hparts : mmaParts i with
    | none => rw [hparts] at hc; cases hc
    | some ops =>
      rw [hparts] at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨ha, hb⟩, hcc⟩, hok⟩, hn⟩ := hc
      have hi := mmaParts_eq hparts
      subst hi
      rw [tr_of_cmma ops hkind] at hB
      have hplA : (mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops).control sA.warp =
          some Control.next := control_plain _ _ rfl
      have hplB : (mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32
          { ops with c := cvec s }).control sB.warp = some Control.next := control_plain _ _ rfl
      right
      rcases hcase with ⟨hctlA, _⟩ | ⟨hctlA, _⟩ | ⟨t, a', hctlA, _⟩ | ⟨_, rfl, rfl⟩
      · rw [hplA] at hctlA; cases hctlA
      · rw [hplA] at hctlA; cases hctlA
      · rw [hplA] at hctlA; cases hctlA
      · have hR' := mma_step ar hR ha hb hcc hok hn
        refine ⟨_, ?_, hR'.eq.shared, hR'.eq.global, hR'⟩
        rw [warpStep_next hB hplB]
        simp only [f_keep hrem]

/-- if the step of B is possible, then the step of A is possible -/
theorem prog_step (ar : Arith) (a : Nat) (sA sB : State) (hR : Rs a sA sB)
    (hB : warpStep ar flashAttentionB (f a) sB ≠ none) : warpStep ar flashAttention a sA ≠ none := by
  cases hk : flashAttention[a]? with
  | none =>
    exfalso; apply hB
    have hlen : 1868 ≤ a := by
      have := List.getElem?_eq_none_iff.1 hk
      rw [flashAttention_length] at this; exact this
    have hfa := f_mono 1868 a hlen
    rw [f_len] at hfa
    have hnone : flashAttentionB[f a]? = none := by
      rw [List.getElem?_eq_none_iff, B_length]; exact hfa
    simp [warpStep, hnone]
  | some i =>
    have hc := chk_get hk
    have hpred : ∀ l, (sA.warp l).pred = (sB.warp l).pred := fun l => (hR.eq.lane l).pred
    unfold chk chkK at hc
    cases hkind : kind a with
    | gen =>
      rw [hkind] at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨hsafe, hsub⟩, hjump⟩, hpl⟩, hn⟩ := hc
      have hctl : i.control sA.warp = i.control sB.warp := control_congr' i _ _ hpred hpl
      have hrem : rem a = false := by simp only [rem, hkind]
      have hBg := B_get hk hrem
      rw [tr_of_gen i hkind] at hBg
      cases hcB : i.control sB.warp with
      | none => exfalso; apply hB; simp [warpStep, hBg, hcB]
      | some c =>
        have hcA : i.control sA.warp = some c := by rw [hctl]; exact hcB
        cases c with
        | next => rw [warpStep_next hk hcA]; simp
        | stop => rw [warpStep_stop hk hcA]; simp
        | sync => rw [warpStep_sync hk hcA]; simp
        | jump t =>
          obtain ⟨a', hf⟩ := jumpOK_label hjump (control_jump_core i _ t hcA)
          rw [warpStep_jump hk hcA hf]; simp
    | dead d =>
      rw [hkind] at hc
      simp only [Bool.and_eq_true] at hc
      rw [warpStep_next hk (control_plain _ _ (isMovImm_eff ar hc.1.1.1 sA).1)]; simp
    | copy d s =>
      rw [hkind] at hc
      simp only [Bool.and_eq_true] at hc
      rw [warpStep_next hk (control_plain _ _ (isCopy_eff ar hc.1.1.1.1 sA).1)]; simp
    | ldg =>
      rw [hkind] at hc
      cases hparts : ldgParts i with
      | none => rw [hparts] at hc; cases hc
      | some q =>
        obtain ⟨dst, addr⟩ := q
        have hi := ldgParts_eq hparts
        subst hi
        rw [warpStep_next hk (control_plain _ _ rfl)]; simp
    | cmma s =>
      rw [hkind] at hc
      cases hparts : mmaParts i with
      | none => rw [hparts] at hc; cases hc
      | some ops =>
        have hi := mmaParts_eq hparts
        subst hi
        rw [warpStep_next hk (control_plain _ _ rfl)]; simp

/-- kernel B simulates kernel A -/
def simB (ar : Arith) : FSim ar flashAttention flashAttentionB where
  f := f
  R := Rs
  f_mono := f_mono
  f_zero := rfl
  R_mem := fun _ _ _ h => ⟨h.eq.shared, h.eq.global⟩
  R_stable := fun _ _ _ sh gl h => h.stable sh gl
  init := Rs.init
  step := sim_step ar
  prog := prog_step ar

end OPT

theorem flashAttention_equiv' : Equivalent flashAttentionB :=
  fun _ _ _ _ ar start => (OPT.simB ar).grid_equiv start
--- AGENT
