import Agent.FlashAttention.Helper.Grid
import Agent.FlashAttention.Helper.Rewrite
--- AGENT
namespace FA
open Instr OPT TA
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
variable {c : Ctx} {a gx gy : Nat} {t s : State} {i : Instr}

theorem omit_step (ar : Arith) (hr : Rs a t s) (hk : flashAttention[a]? = some i)
    (he : f (a+1) = f a) : i.control t.warp = some .next ∧ Rs (a+1) (step ar i t) s := by
  have h : rem a = true := by
    cases hx : rem a
    · have := f_keep hx;omega
    · rfl
  have hc := chk_get hk
  unfold chk chkK at hc
  cases hh : kind a <;> simp only [rem,hh,Bool.false_eq_true] at h
  case erase =>
    rw [hh] at hc;simp only [Bool.and_eq_true] at hc
    have he' := inactive ar hr hc
    exact ⟨control_plain _ _ he'.1,he'.2⟩
  case dead d =>
    rw [hh] at hc;simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hm,hd⟩,hs⟩,hn⟩ := hc
    exact ⟨control_plain _ _ (isMovImm_eff ar hm t).1,dead_step ar hr hm hd hs hn⟩
  case copy d x =>
    rw [hh] at hc;simp only [Bool.and_eq_true,Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨hm,hd⟩,hs⟩,hs'⟩,ho⟩ := hc
    exact ⟨control_plain _ _ (isCopy_eff ar hm t).1,copy_step ar hr hm hd hs hs' ho⟩

def transOK (a : Nat) (i : Instr) :=
  noAcc i.core || i.core.safe (fun _ => false) (ig a)

theorem transAll : allIdx transOK 0 flashAttention = true := by decide +kernel

theorem acc {ar : Arith} {m : Reg32 → Bool} (h : StEq (fun _ => false) m t s)
    (hs : i.safe (fun _ => false) m = true) (l : Fin 32) :
    i.accesses ar t l = i.accesses ar s l := by
  cases i <;> first | rfl | simp only [Instr.safe,Bool.and_eq_true,Bool.not_eq_true'] at hs
  case st_shared_v4_b32 addr src =>
    simp only [Instr.accesses,Addr.read,(h.lane l).r32 _ hs.1,flat_regs _ _ h src hs.2]
  case st_global_v4_b32 addr src =>
    simp only [Instr.accesses,Addr.read,(h.lane l).r64,flat_regs _ _ h src hs]
  case ldmatrix_sync_aligned_m8n8_x4_shared_b16 dst addr |
       ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 dst addr =>
    have he : ∀ l, (t.warp l).r32 addr.base = (s.warp l).r32 addr.base :=
      fun l => (h.lane l).r32 _ hs
    simp only [Instr.accesses,ldmatrixAccesses,State.load,State.read,ldmatrixRowAddr,Addr.read,he,h.shared]
  all_goals
    first
    | cases hs;done
    | simp only [Instr.accesses,State.load,State.read,Addr.read,startCopy,copySource,
        (h.lane l).r32,(h.lane l).r64,Src.rc32 (h.lane l),h.async,h.global,h.shared, *]

theorem dyn {m : Reg32 → Bool} (h : StEq (fun _ => false) m t s)
    (hs : i.safe (fun _ => false) m = true) (l : Fin 32) (hd : Dyn i t l) : Dyn i s l := by
  cases i <;> first | trivial | simp only [Instr.safe,Bool.and_eq_true] at hs
  all_goals simp only [Dyn,Src.rc32 (h.lane l), *] at hd ⊢;exact hd

theorem trans_site (r : Reach c a t) (hb : Bound c gx gy) (hr : Rs a t s)
    (hk : flashAttention[a]? = some i) :
    Local c (flashRule.launch gx gy 108 c.p) (epoch a t) s (tr a i).core (redAt a) := by
  have hx := lookup r hb hk
  by_cases hn : noAcc (tr a i).core = true
  · have hd : ∀ j, noAcc j = true →
        Local c (flashRule.launch gx gy 108 c.p) (epoch a t) s j (redAt a) := by
      intro j hh
      have he : ∀ l, j.accesses c.ar s l = [] := by
        intro l;cases j <;> first | rfl | simp [noAcc] at hh
      have hd : ∀ l, Dyn j s l := by
        intro l;cases j <;> first | exact True.intro | simp [noAcc] at hh
      simp [Local,he,hd]
    exact hd _ hn
  have ht : tr a i = i := by
    have hc := chk_get hk
    unfold chk chkK at hc
    cases hh : kind a <;> try rfl
    case adj v =>
      rw [hh] at hc;simp only [Bool.and_eq_true,beq_iff_eq] at hc
      have hev := hc.1.1.1.1;subst v
      have hno : edits.all (fun v => noAcc (replacement v).core) = true := by decide +kernel
      rw [tr,hh] at hn
      exact (hn (List.all_eq_true.mp hno _ (by simpa using hc.1.1.1.2))).elim
    case cmma u =>
      rw [hh] at hc
      cases hs : mmaParts i with
      | none => rw [hs] at hc;cases hc
      | some op =>
        have := mmaParts_eq hs;subst i;rw [tr_of_cmma op hh] at hn;exact (hn rfl).elim
    all_goals simp [tr,hh]
  rw [ht] at hn ⊢
  have h := allIdx_get _ _ transAll _ _ hk
  simp only [transOK,Nat.zero_add,Bool.or_eq_true,hn,Bool.false_eq_true,false_or] at h
  have hh : i.core.safe (fun _ => false) (ig a) = true := h
  have he : ∀ l, i.core.accesses c.ar t l = i.core.accesses c.ar s l := acc hr.eq hh
  have he' : (step c.ar i.core t).async = (step c.ar i.core s).async :=
    (stepActive_congr c.ar i.core _ _ _ hh hr.eq).async
  refine ⟨fun l => ⟨dyn hr.eq hh l (hx.1 l).1,?_⟩,?_⟩
  · simp only [←he,←he',←hr.eq.async]
    exact (hx.1 l).2
  · simp only [←he];exact hx.2

def unchanged (k : Kind) := match k with
  | .gen => true
  | _ => false

theorem afterRed (h : redAt a = true) : prior[f a+1]? = some (.bar_sync 0) := by
  have h1 : rem a = false ∧ rem (a+1) = false := by
    simp [redAt] at h;rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
  have h2 : unchanged (kind (a+1)) = true := by
    simp [redAt] at h;rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
  rw [←f_keep h1.1,B_get (red_bar h) h1.2]
  unfold tr;cases h' : kind (a+1) <;> first | rfl | simp [h',unchanged] at h2

def priorLink : Link prior where
  sim := simB
  basicK := by decide +kernel
  async := fun h => h.1.eq.async
  skip := by
    intro ar a t s i hr hk he
    obtain ⟨hc,h⟩ := omit_step ar hr.1 hk he
    exact ⟨hc,h,hr.2.next hk (.inl hc)⟩
  loc := by
    intro c a t s i gx gy r hb hr hn hk
    have hm : rem a = false := Bool.eq_false_iff.mpr fun h => hn (f_drop h)
    obtain ⟨_,_,hw,_⟩ := good c.ar _ _ r.inv
    obtain ⟨j,hj,_⟩ := warpStep_cases hw
    change prior[f a]? = some i at hk
    rw [B_get hj hm] at hk;cases hk
    exact ⟨trans_site r hb hr.1 hj,afterRed⟩

end FA
--- AGENT
