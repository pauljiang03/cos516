--- AGENT
import Agent.Plain.Helper.Ring
import Agent.Plain.Helper.Termination

/-! Carry the low two bits of the iteration count through the packed program.
The two counters start with different sentinels, so relate their successors
instead of assuming equality at entry. Arithmetic here is modulo 2^32. -/

namespace Ring
open Instr
set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

def phase (a : Nat) :=
  if a ≤ 278 then 0 else if a ≤ 280 then 1 else if a = 281 then 2 else
  if a ≤ 316 then 3 else if a = 317 then 4 else if a = 318 then 5 else
  if a ≤ 338 then 6 else if a = 339 then 7 else if a = 340 then 8 else
  if a ≤ 368 then 9 else if a = 369 then 10 else if a = 370 then 11 else
  if a = 371 then 9 else if a = 372 then 12 else if a ≤ 374 then 13 else
  if a = 375 then 14 else if a ≤ 393 then 9 else if a ≤ 399 then 3 else 0

abbrev Word := BitVec 32

def conditions (k : Nat) (n x y u v w : Word) (p q r : Bool) (base z d f g : Word) : Prop :=
  let i := n &&& 3
  match k with
  | 1 => n = 0
  | 2 => n = 0 ∧ y = 3
  | 3 => inc x = i ∧ inc y = i
  | 4 => inc x = i ∧ inc y = i ∧ u = x + 1
  | 5 => inc x = i ∧ inc y = i ∧ u = x + 1 ∧ p = (3 : Word).slt u
  | 6 => x = i ∧ inc y = i
  | 7 => x = i ∧ inc y = i ∧ v = y + 1
  | 8 => x = i ∧ inc y = i ∧ v = y + 1 ∧ q = (3 : Word).slt v
  | 9 => x = i ∧ y = i
  | 10 => x = i ∧ y = i ∧ w = x + 1
  | 11 => x = i ∧ y = i ∧ w = x + 1 ∧ r = (3 : Word).slt w
  | 12 => x = i ∧ y = i ∧ d = z <<< 11
  | 13 => x = i ∧ y = i ∧ d = z <<< 11 ∧ f = base + d
  | 14 => x = i ∧ y = i ∧ d = z <<< 11 ∧ f = base + d ∧ g = z <<< 12
  | _ => True

def good (k : Nat) (s : LaneState) :=
  conditions k (s.r32 ⟨335⟩) (s.r32 ⟨301⟩) (s.r32 ⟨302⟩)
    (s.r32 ⟨198⟩) (s.r32 ⟨202⟩) (s.r32 ⟨209⟩) (s.pred ⟨19⟩) (s.pred ⟨20⟩) (s.pred ⟨24⟩)
    (s.r32 ⟨131⟩) (s.r32 ⟨210⟩) (s.r32 ⟨211⟩) (s.r32 ⟨212⟩) (s.r32 ⟨213⟩)

def Inv (a : Nat) (s : State) := ∀ l, good (phase a) (s.warp l)

def frameOK (i : Instr) :=
  !i.wr32 ⟨335⟩ && !i.wr32 ⟨301⟩ && !i.wr32 ⟨302⟩ && !i.wr32 ⟨198⟩ &&
  !i.wr32 ⟨202⟩ && !i.wr32 ⟨209⟩ && !i.wrP ⟨19⟩ && !i.wrP ⟨20⟩ && !i.wrP ⟨24⟩ &&
  (!i.wr32 ⟨131⟩ && !i.wr32 ⟨210⟩ && !i.wr32 ⟨211⟩ && !i.wr32 ⟨212⟩ && !i.wr32 ⟨213⟩)

theorem unchanged (ar : Arith) (s : State) (a : Nat) (i : Instr) (h : Inv a s)
    (hf : frameOK i = true) : Inv a (step ar i s) := by
  simp only [frameOK, Bool.and_eq_true, Bool.not_eq_true'] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨n,x⟩,y⟩,u⟩,v⟩,w⟩,p⟩,q⟩,r⟩,⟨⟨⟨⟨base,z⟩,d⟩,f⟩,g⟩⟩ := hf
  intro l
  unfold good
  rw [fr32 ar i _ n, fr32 ar i _ x, fr32 ar i _ y, fr32 ar i _ u, fr32 ar i _ v,
      fr32 ar i _ w, frP ar i _ p, frP ar i _ q, frP ar i _ r,
      fr32 ar i _ base, fr32 ar i _ z, fr32 ar i _ d, fr32 ar i _ f, fr32 ar i _ g]
  exact h l

theorem transfer {a b : Nat} {s : State} (h : Inv a s)
    (e : phase b = 0 ∨ phase b = phase a) : Inv b s := by
  intro l
  rcases e with e|e <;> rw [e]
  · exact True.intro
  · exact h l

/-- Before eliminating the redundant lookahead select. -/
def wideMasked : List Instr :=
  ((plainGemmB.set 347 (selp_b32 ⟨175⟩ (.reg ⟨205⟩) 0 ⟨18⟩)).set 357
    (selp_b32 ⟨178⟩ (.reg ⟨207⟩) 0 ⟨18⟩)).set 363
    (selp_b32 ⟨181⟩ (.reg ⟨208⟩) 0 ⟨18⟩)

/-- Before combining the column address calculations. -/
def masked : List Instr :=
  ((((((wideMasked.set 316 (add_s32 ⟨198⟩ (.reg ⟨301⟩) 1)).set 317 (setp_gt_s32 ⟨19⟩ (.reg ⟨198⟩) 3)).set 334 (add_s64 ⟨46⟩ (.reg ⟨61⟩) (.reg ⟨12⟩))).set 335 (add_s64 ⟨47⟩ (.reg ⟨61⟩) (.reg ⟨11⟩))).set 336 (add_s64 ⟨48⟩ (.reg ⟨61⟩) (.reg ⟨10⟩))).set 337 (add_s64 ⟨49⟩ (.reg ⟨61⟩) (.reg ⟨8⟩)))

/-- The previous packing pass ends here. -/
def packed : List Instr :=
  ((((masked.set 318 (selp_b32 ⟨301⟩ 0 (.reg ⟨198⟩) ⟨19⟩)).set 340
    (selp_b32 ⟨302⟩ 0 (.reg ⟨202⟩) ⟨20⟩)).set 370
    (selp_b32 ⟨210⟩ 0 (.reg ⟨209⟩) ⟨24⟩)).set 375 (add_s32 ⟨299⟩ (.reg ⟨212⟩) (.reg ⟨211⟩)))

def Valid (ar : Arith) (a : Nat) : Prop :=
  ∀ s p t, Inv a s → warpStep ar packed a s = some (p,t) →
    warpStep ar masked a s = some (p,t) ∧
    match p.status with
    | .running => Inv p.pc t
    | .waiting => Inv (a+1) t
    | .done => True

theorem localStep {a : Nat} (ar : Arith) (i j : Instr)
    (hi : packed[a]? = some i) (hj : masked[a]? = some j)
    (pi : i.plain = true) (pj : j.plain = true)
    (eq : ∀ s, Inv a s → step ar i s = step ar j s)
    (ok : ∀ s, Inv a s → Inv (a+1) (step ar i s)) : Valid ar a := by
  intro s p t h hw
  rw [warpStep_next hi (control_plain _ _ pi)] at hw
  cases hw
  exact ⟨by rw [warpStep_next hj (control_plain _ _ pj),eq s h], ok s h⟩

def jumps (a : Nat) (i : Instr) : Bool :=
  match i.core with
  | .bra t | .bra_uni t =>
    match findLabel packed t with
    | none => true
    | some b => (findLabel masked t == some b) &&
        decide (phase b = 0 ∨ phase b = phase a)
  | _ => true

def normal (a : Nat) (i : Instr) :=
  jumps a i && decide (phase (a+1) = 0 ∨ phase (a+1) = phase a) &&
    (decide (phase (a+1) = 0) || frameOK i)

def special : List Nat := [278,280,281,316,317,318,338,339,340,368,369,370,371,372,374,375,393]

theorem checked : allIdx (fun a i => special.contains a || normal a i) 0 packed = true :=
  by decide +kernel

theorem ordinary (ar : Arith) (a : Nat) (ha : a ∉ special) : Valid ar a := by
  intro s p t h hw
  obtain ⟨i,hk,hc⟩ := warpStep_cases hw
  have hi : normal a i = true := by
    have hc := allIdx_get packed 0 checked a i hk
    simpa [List.contains_iff_mem,ha] using hc
  have hb : masked[a]? = some i := by
    simp only [special,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or] at ha
    unfold packed at hk
    rw [List.getElem?_set_ne (by omega),List.getElem?_set_ne (by omega),List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)] at hk
    exact hk
  simp only [normal,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hi
  obtain ⟨⟨hj,hn⟩,hf⟩ := hi
  rcases hc with ⟨hs,rfl,rfl⟩|⟨hs,rfl,rfl⟩|⟨l,b,hj',hl,rfl,rfl⟩|⟨hs,rfl,rfl⟩
  · exact ⟨warpStep_stop hb hs,trivial⟩
  · exact ⟨warpStep_sync hb hs,transfer h hn⟩
  · unfold jumps at hj
    rcases control_jump_core i _ _ hj' with he | he <;>
      simp only [he,hl,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hj
    all_goals exact ⟨warpStep_jump hb hj' hj.1,transfer h hj.2⟩
  · refine ⟨warpStep_next hb hs,?_⟩
    rcases hf with he | he
    · change Inv (a+1) _
      intro l
      rw [he]
      exact True.intro
    · exact transfer (unchanged ar s a i h he) hn
-- Ring transitions

theorem pc278 (ar : Arith) : Valid ar 278 := by
  refine localStep ar (mov_b32 ⟨335⟩ 0) (mov_b32 ⟨335⟩ 0) rfl rfl rfl rfl (fun _ _ => rfl) ?_
  · intro s h l
    have hl : good 0 (s.warp l) := h l
    change good 1 _
    simp only [good,conditions] at hl
    simp only [good,conditions,step,stepActive,onActive,ite_true,Src.read,
      set32_r32,setPred_pred,set32_pred,setPred_r32,reduceCtorEq]
    rfl

theorem pc280 (ar : Arith) : Valid ar 280 := by
  refine localStep ar (mov_b32 ⟨302⟩ 3) (mov_b32 ⟨302⟩ 3) rfl rfl rfl rfl (fun _ _ => rfl) ?_
  · intro s h l
    have hl : good 1 (s.warp l) := h l
    change good 2 _
    simp only [good,conditions] at hl
    simp only [good,conditions,step,stepActive,onActive,ite_true,Src.read,
      set32_r32,setPred_pred,set32_pred,setPred_r32,reduceCtorEq]
    exact ⟨hl,rfl⟩

theorem pc281 (ar : Arith) : Valid ar 281 := by
  refine localStep ar (mov_b32 ⟨301⟩ 4294967295) (mov_b32 ⟨301⟩ 4294967295) rfl rfl rfl rfl (fun _ _ => rfl) ?_
  · intro s h l
    have hl : good 2 (s.warp l) := h l
    change good 3 _
    simp only [good,conditions] at hl
    simp only [good,conditions,step,stepActive,onActive,ite_true,Src.read,
      set32_r32,setPred_pred,set32_pred,setPred_r32,reduceCtorEq]
    rw [hl.1,hl.2]; exact ⟨rfl,rfl⟩

theorem pc316 (ar : Arith) : Valid ar 316 := by
  refine localStep ar (add_s32 ⟨198⟩ (.reg ⟨301⟩) 1) (add_s32 ⟨198⟩ (.reg ⟨301⟩) 1) rfl rfl rfl rfl (fun _ _ => rfl) ?_
  · intro s h l
    have hl : good 3 (s.warp l) := h l
    change good 4 _
    simp only [good,conditions] at hl
    simp only [good,conditions,step,stepActive,onActive,ite_true,Src.read,
      set32_r32,setPred_pred,set32_pred,setPred_r32,reduceCtorEq]
    exact ⟨hl.1,hl.2,rfl⟩

theorem pc317 (ar : Arith) : Valid ar 317 := by
  refine localStep ar (setp_gt_s32 ⟨19⟩ (.reg ⟨198⟩) 3) (setp_gt_s32 ⟨19⟩ (.reg ⟨198⟩) 3) rfl rfl rfl rfl (fun _ _ => rfl) ?_
  · intro s h l
    have hl : good 4 (s.warp l) := h l
    change good 5 _
    simp only [good,conditions] at hl
    simp only [good,conditions,step,stepActive,onActive,ite_true,Src.read,
      set32_r32,setPred_pred,set32_pred,setPred_r32,reduceCtorEq]
    exact ⟨hl.1,hl.2.1,hl.2.2,rfl⟩

theorem pc318 (ar : Arith) : Valid ar 318 := by
  refine localStep ar (selp_b32 ⟨301⟩ 0 (.reg ⟨198⟩) ⟨19⟩) (and_b32 ⟨301⟩ (.reg ⟨335⟩) 3) rfl rfl rfl rfl ?_ ?_
  · intro s h
    suffices ew : (step ar (selp_b32 ⟨301⟩ 0 (.reg ⟨198⟩) ⟨19⟩) s).warp = (step ar (and_b32 ⟨301⟩ (.reg ⟨335⟩) 3) s).warp from
      congrArg (fun w => { s with warp := w }) ew
    funext l
    have hl : good 5 (s.warp l) := h l
    simp only [good,conditions] at hl
    change (s.warp l).set32 ⟨301⟩ (if (s.warp l).pred ⟨19⟩ then 0 else (s.warp l).r32 ⟨198⟩) =
      (s.warp l).set32 ⟨301⟩ ((s.warp l).r32 ⟨335⟩ &&& 3)
    rw [hl.2.2.2,hl.2.2.1]
    congr 1
    exact hl.1
  · intro s h l
    have hl : good 5 (s.warp l) := h l
    change good 6 _
    simp only [good,conditions] at hl
    have hx : (if (s.warp l).pred ⟨19⟩ then (0 : Word) else (s.warp l).r32 ⟨198⟩) =
        (s.warp l).r32 ⟨335⟩ &&& 3 := by
      rw [hl.2.2.2,hl.2.2.1]
      exact hl.1
    simp only [good,conditions,step,stepActive,onActive,ite_true,Src.read,
      set32_r32,setPred_pred,set32_pred,setPred_r32,reduceCtorEq]
    exact ⟨hx,hl.2.1⟩

theorem pc338 (ar : Arith) : Valid ar 338 := by
  refine localStep ar (add_s32 ⟨202⟩ (.reg ⟨302⟩) 1) (add_s32 ⟨202⟩ (.reg ⟨302⟩) 1) rfl rfl rfl rfl (fun _ _ => rfl) ?_
  · intro s h l
    have hl : good 6 (s.warp l) := h l
    change good 7 _
    simp only [good,conditions] at hl
    simp only [good,conditions,step,stepActive,onActive,ite_true,Src.read,
      set32_r32,setPred_pred,set32_pred,setPred_r32,reduceCtorEq]
    exact ⟨hl.1,hl.2,rfl⟩

theorem pc339 (ar : Arith) : Valid ar 339 := by
  refine localStep ar (setp_gt_s32 ⟨20⟩ (.reg ⟨202⟩) 3) (setp_gt_s32 ⟨20⟩ (.reg ⟨202⟩) 3) rfl rfl rfl rfl (fun _ _ => rfl) ?_
  · intro s h l
    have hl : good 7 (s.warp l) := h l
    change good 8 _
    simp only [good,conditions] at hl
    simp only [good,conditions,step,stepActive,onActive,ite_true,Src.read,
      set32_r32,setPred_pred,set32_pred,setPred_r32,reduceCtorEq]
    exact ⟨hl.1,hl.2.1,hl.2.2,rfl⟩

theorem pc340 (ar : Arith) : Valid ar 340 := by
  refine localStep ar (selp_b32 ⟨302⟩ 0 (.reg ⟨202⟩) ⟨20⟩) (mov_b32 ⟨302⟩ (.reg ⟨301⟩)) rfl rfl rfl rfl ?_ ?_
  · intro s h
    suffices ew : (step ar (selp_b32 ⟨302⟩ 0 (.reg ⟨202⟩) ⟨20⟩) s).warp = (step ar (mov_b32 ⟨302⟩ (.reg ⟨301⟩)) s).warp from
      congrArg (fun w => { s with warp := w }) ew
    funext l
    have hl : good 8 (s.warp l) := h l
    simp only [good,conditions] at hl
    change (s.warp l).set32 ⟨302⟩ (if (s.warp l).pred ⟨20⟩ then 0 else (s.warp l).r32 ⟨202⟩) =
      (s.warp l).set32 ⟨302⟩ ((s.warp l).r32 ⟨301⟩)
    rw [hl.2.2.2,hl.2.2.1]
    congr 1
    exact hl.2.1.trans hl.1.symm
  · intro s h l
    have hl : good 8 (s.warp l) := h l
    change good 9 _
    simp only [good,conditions] at hl
    have hx : (if (s.warp l).pred ⟨20⟩ then (0 : Word) else (s.warp l).r32 ⟨202⟩) =
        (s.warp l).r32 ⟨335⟩ &&& 3 := by
      rw [hl.2.2.2,hl.2.2.1]
      exact hl.2.1
    simp only [good,conditions,step,stepActive,onActive,ite_true,Src.read,
      set32_r32,setPred_pred,set32_pred,setPred_r32,reduceCtorEq]
    exact ⟨hl.1,hx⟩

theorem pc368 (ar : Arith) : Valid ar 368 := by
  refine localStep ar (add_s32 ⟨209⟩ (.reg ⟨301⟩) 1) (add_s32 ⟨209⟩ (.reg ⟨301⟩) 1) rfl rfl rfl rfl (fun _ _ => rfl) ?_
  · intro s h l
    have hl : good 9 (s.warp l) := h l
    change good 10 _
    simp only [good,conditions] at hl
    simp only [good,conditions,step,stepActive,onActive,ite_true,Src.read,
      set32_r32,setPred_pred,set32_pred,setPred_r32,reduceCtorEq]
    exact ⟨hl.1,hl.2,rfl⟩

theorem pc369 (ar : Arith) : Valid ar 369 := by
  refine localStep ar (setp_gt_s32 ⟨24⟩ (.reg ⟨209⟩) 3) (setp_gt_s32 ⟨24⟩ (.reg ⟨209⟩) 3) rfl rfl rfl rfl (fun _ _ => rfl) ?_
  · intro s h l
    have hl : good 10 (s.warp l) := h l
    change good 11 _
    simp only [good,conditions] at hl
    simp only [good,conditions,step,stepActive,onActive,ite_true,Src.read,
      set32_r32,setPred_pred,set32_pred,setPred_r32,reduceCtorEq]
    exact ⟨hl.1,hl.2.1,hl.2.2,rfl⟩

theorem pc370 (ar : Arith) : Valid ar 370 := by
  refine localStep ar (selp_b32 ⟨210⟩ 0 (.reg ⟨209⟩) ⟨24⟩) (and_b32 ⟨210⟩ (.reg ⟨209⟩) 3) rfl rfl rfl rfl ?_ ?_
  · intro s h
    suffices ew : (step ar (selp_b32 ⟨210⟩ 0 (.reg ⟨209⟩) ⟨24⟩) s).warp = (step ar (and_b32 ⟨210⟩ (.reg ⟨209⟩) 3) s).warp from
      congrArg (fun w => { s with warp := w }) ew
    funext l
    have hl : good 11 (s.warp l) := h l
    simp only [good,conditions] at hl
    change (s.warp l).set32 ⟨210⟩ (if (s.warp l).pred ⟨24⟩ then 0 else (s.warp l).r32 ⟨209⟩) =
      (s.warp l).set32 ⟨210⟩ ((s.warp l).r32 ⟨209⟩ &&& 3)
    rw [hl.2.2.2,hl.2.2.1]
    congr 1
    rw [hl.1]; exact (maskSucc _).symm
  · intro s h l
    have hl : good 11 (s.warp l) := h l
    change good 9 _
    simp only [good,conditions] at hl
    simp only [good,conditions,step,stepActive,onActive,ite_true,Src.read,
      set32_r32,setPred_pred,set32_pred,setPred_r32,reduceCtorEq]
    exact ⟨hl.1,hl.2.1⟩

theorem pc371 (ar : Arith) : Valid ar 371 := by
  let i := shl_b32 ⟨211⟩ (.reg ⟨210⟩) 11
  refine localStep ar i i rfl rfl rfl rfl (fun _ _ => rfl) ?_
  intro s h l
  have hl : good 9 (s.warp l) := h l
  simp only [good,conditions] at hl
  change good 12 _
  exact ⟨hl.1,hl.2,rfl⟩

theorem pc372 (ar : Arith) : Valid ar 372 := by
  let i := add_s32 ⟨212⟩ (.reg ⟨131⟩) (.reg ⟨211⟩)
  refine localStep ar i i rfl rfl rfl rfl (fun _ _ => rfl) ?_
  intro s h l
  have hl : good 12 (s.warp l) := h l
  simp only [good,conditions] at hl
  change good 13 _
  exact ⟨hl.1,hl.2.1,hl.2.2,rfl⟩

theorem pc374 (ar : Arith) : Valid ar 374 := by
  let i := shl_b32 ⟨213⟩ (.reg ⟨210⟩) 12
  refine localStep ar i i rfl rfl rfl rfl (fun _ _ => rfl) ?_
  intro s h l
  have hl : good 13 (s.warp l) := h l
  simp only [good,conditions] at hl
  change good 14 _
  exact ⟨hl.1,hl.2.1,hl.2.2.1,hl.2.2.2,rfl⟩

theorem pc375 (ar : Arith) : Valid ar 375 := by
  let i := add_s32 ⟨299⟩ (.reg ⟨212⟩) (.reg ⟨211⟩)
  let j := add_s32 ⟨299⟩ (.reg ⟨131⟩) (.reg ⟨213⟩)
  refine localStep ar i j rfl rfl rfl rfl ?_ ?_
  · intro s h
    suffices ew : (step ar i s).warp = (step ar j s).warp from
      congrArg (fun w => { s with warp := w }) ew
    funext l
    have hl : good 14 (s.warp l) := h l
    simp only [good,conditions] at hl
    let v := (s.warp l).r32
    change (s.warp l).set32 ⟨299⟩ (v ⟨212⟩ + v ⟨211⟩) =
      (s.warp l).set32 ⟨299⟩ (v ⟨131⟩ + v ⟨213⟩)
    unfold v
    rw [hl.2.2.2.2,hl.2.2.2.1,hl.2.2.1,scale]
  · intro s h l
    have hl : good 14 (s.warp l) := h l
    simp only [good,conditions] at hl
    change good 9 _
    exact ⟨hl.1,hl.2.1⟩

theorem pc393 (ar : Arith) : Valid ar 393 := by
  refine localStep ar (add_s32 ⟨335⟩ (.reg ⟨335⟩) 1) (add_s32 ⟨335⟩ (.reg ⟨335⟩) 1) rfl rfl rfl rfl (fun _ _ => rfl) ?_
  · intro s h l
    have hl : good 9 (s.warp l) := h l
    change good 3 _
    simp only [good,conditions] at hl
    simp only [good,conditions,step,stepActive,onActive,ite_true,Src.read,
      set32_r32,setPred_pred,set32_pred,setPred_r32,reduceCtorEq]
    rw [hl.1,hl.2]; exact ⟨adv _,adv _⟩

theorem valid (ar : Arith) (a : Nat) : Valid ar a := by
  by_cases ha : a ∈ special
  · simp only [special,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pc278 ar
    · exact pc280 ar
    · exact pc281 ar
    · exact pc316 ar
    · exact pc317 ar
    · exact pc318 ar
    · exact pc338 ar
    · exact pc339 ar
    · exact pc340 ar
    · exact pc368 ar
    · exact pc369 ar
    · exact pc370 ar
    · exact pc371 ar
    · exact pc372 ar
    · exact pc374 ar
    · exact pc375 ar
    · exact pc393 ar

  · exact ordinary ar a ha

def simulation (ar : Arith) : FSim ar packed masked where
  f := id
  R := fun a s t => s = t ∧ Inv a s
  f_mono := fun _ _ h => h
  f_zero := rfl
  R_mem := by rintro a s t ⟨rfl,h⟩; exact ⟨rfl,rfl⟩
  R_stable := by rintro a s t sh gl ⟨rfl,h⟩; exact ⟨rfl,h⟩
  init := fun _ => ⟨rfl,fun _ => True.intro⟩
  step := by
    rintro a s _ p t ⟨rfl,h⟩ hw
    obtain ⟨he,hi⟩ := valid ar a s p t h hw
    right
    refine ⟨t,he,rfl,rfl,?_⟩
    cases p with
    | mk b status =>
      cases status
      · exact ⟨rfl,hi⟩
      · exact ⟨rfl,rfl,hi⟩
      · trivial
end Ring
--- AGENT
