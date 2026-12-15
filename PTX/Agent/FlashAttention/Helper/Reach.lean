import Agent.FlashAttention.Helper.Termination
--- AGENT
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
namespace FA
open Instr TA

structure Ctx where
  p : Params
  x : Nat
  y : Nat
  z : Nat
  w : Fin 4
  ar : Arith

abbrev tid (w : Fin 4) (l : Fin 32) := 32 * w.val + l.val
abbrev b (x : Nat) := BitVec.ofNat 32 x

def Env (c : Ctx) (s : State) : Prop :=
  s.params = c.p ∧ ∀ l,
    (s.warp l).special .tidX = b (tid c.w l) ∧
    (s.warp l).special .ctaidX = b c.x ∧
    (s.warp l).special .ctaidY = b c.y ∧
    (s.warp l).special .ctaidZ = b c.z

def Edges : List (Nat × Nat) := [(270,1864), (656,671), (670,1864), (673,900), (1649,657), (1863,657)]

def branchOK (a : Nat) (i : Instr) : Bool :=
  match i.core with
  | bra t | bra_uni t =>
    match findLabel flashAttention t with
    | some d => Edges.contains (a,d)
    | none => false
  | _ => true

theorem branches : allIdx branchOK 0 flashAttention = true := by decide +kernel

theorem branch {a d : Nat} {i : Instr} {t : Label} {u : WarpState}
    (hi : flashAttention[a]? = some i) (hc : i.control u = some (.jump t))
    (hd : findLabel flashAttention t = some d) : (a,d) ∈ Edges := by
  have h := allIdx_get flashAttention 0 branches a i hi
  rcases control_jump_core i u t hc with hi | hi <;> simpa [branchOK,hi,hd] using h

inductive Reach (c : Ctx) : Nat → State → Prop
 | init {s : State} : Env c s → (∀ l, s.async l = ⟨[],[],0⟩) → Reach c 0 s
 | next {a : Nat} {s : State} {i : Instr} : Reach c a s → flashAttention[a]? = some i →
    (i.control s.warp = some .next ∨ i.control s.warp = some .sync) →
    Inv (a+1) (step c.ar i s) → Reach c (a+1) (step c.ar i s)
 | jump {a d : Nat} {s : State} {i : Instr} {t : Label} : Reach c a s → flashAttention[a]? = some i →
    i.control s.warp = some (.jump t) → findLabel flashAttention t = some d → Inv d s → Reach c d s
 | mem {a : Nat} {s : State} (sh : SharedMem) (gl : GlobalMem) : Reach c a s →
    Reach c a {s with shared := sh, global := gl}

variable {c : Ctx} {a : Nat} {s : State}
theorem Reach.env (r : Reach c a s) : Env c s := by
  induction r with
  | init h _ => exact h
  | next _ _ _ _ ih => exact ⟨(step_params ..).trans ih.1, fun l => by rw [special_step]; exact ih.2 l⟩
  | jump _ _ _ _ _ ih => exact ih
  | mem _ _ _ ih => exact ih

theorem Reach.inv (r : Reach c a s) : Inv a s := by
  induction r with
  | init h _ => exact (certA c.ar).init _ (fun l => (h.2 l).2.2.2.trans (h.2 0).2.2.2.symm)
  | next _ _ _ h _ => exact h
  | jump _ _ _ _ h _ => exact h
  | mem _ _ _ ih => exact (certA c.ar).inv_stable _ _ _ _ ih

def wr64 (r : Reg64) : Instr → Bool
 | add_s64 d _ _ | mul_wide_u32 d _ _ | mad_wide_u32 d _ _ _ | mad_wide_s32 d _ _ _
 | mul_wide_s32 d _ _ | cvt_s64_s32 d _ | cvt_u64_u32 d _ | shl_b64 d _ _ | ld_param_b64 d _ => r == d
 | Instr.guard _ (bra _) | guard_not _ (bra _) => false
 | Instr.guard _ _ | guard_not _ _ | atom_global_gpu_acq_rel_add_noftz_f16x2 _ _ _ => true
 | _ => false

theorem fr64 (ar : Arith) (i : Instr) (r : Reg64) (h : wr64 r i = false) (s : State) (l : Fin 32) :
    ((step ar i s).warp l).r64 r = (s.warp l).r64 r := by
  cases i
  case guard p i => cases i <;> simp [wr64] at h <;> rfl
  case guard_not p i => cases i <;> simp [wr64] at h <;> rfl
  all_goals simp [wr64] at h <;>
    simp [step,stepActive,onActive,stepLdmatrix,stepShflBfly,stepMma,h]

def Quiet (f : Instr → Bool) (lo hi : Nat) : Bool :=
  (Edges.all fun (a,d) => !(lo < d && d ≤ hi) || (lo < a && a ≤ hi)) &&
  ((flashAttention.drop (lo + 1)).take (hi - lo - 1)).all fun i => !f i

theorem keep {lo hi : Nat} (f : Instr → Bool) (P : WarpState → Prop)
    (fr : ∀ i (t : State), f i = false → P t.warp → P (step c.ar i t).warp)
    (hq : Quiet f lo hi = true) (hi' : ∀ t i, Reach c lo t → flashAttention[lo]? = some i →
      P (step c.ar i t).warp) (r : Reach c a s) (h : lo < a ∧ a ≤ hi) : P s.warp := by
  simp only [Quiet,Bool.and_eq_true,List.all_eq_true] at hq
  induction r with
  | init => omega
  | @next j t i rt hk _ _ ih =>
    by_cases hj : j = lo
    · subst j; exact hi' _ _ rt hk
    apply fr i t _ (ih (by omega))
    have hm : ((flashAttention.drop (lo+1)).take (hi-lo-1))[j-(lo+1)]? = some i := by
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le (by omega), hk]
    simpa using hq.2 i (List.mem_of_getElem? hm)
  | @jump j d t i l rt hk hc hd _ ih =>
    have he := hq.1 (j,d) (branch hk hc hd)
    simp [h.1,h.2] at he
    exact ih he
  | mem _ _ _ ih => exact ih h
end FA
--- AGENT
