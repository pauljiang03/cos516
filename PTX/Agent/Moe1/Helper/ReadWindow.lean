--- AGENT
import Agent.Moe1.Helper.Epoch
set_option maxRecDepth 100000
set_option autoImplicit false
open Instr
namespace Merge
variable {ar : Arith} {n : Nat}

def gate (p : Pos) := p.status = .waiting ∧ p.pc = 286
instance (p : Pos) : Decidable (gate p) := by unfold gate; infer_instance
def norm (p : Pos) : Pos := if gate p then ⟨287, .running⟩ else p
def stall (c : Config n) := ∃ v, gate (c.pos v)
def due (p : Pos) := p.status = .running ∧ p.pc = 287
def busy (c : Config n) := stall c ∨ ∃ v, due (c.pos v)
theorem norm_run {p : Pos} (h : p.status = .running) : norm p = p := by simp [norm,gate,h]
theorem norm_gate {p : Pos} (h : gate p) : norm p = ⟨287,.running⟩ := ite_eq_left h
theorem norm_done (p : Pos) : (norm p).status = .done ↔ p.status = .done := by
  unfold norm; split
  · next h => simp [h.1]
  · rfl

theorem findSame (l : Label) (K : List Instr) (a : Nat) (h : K[a]? = some (bar_sync 0)) :
    findLabel (K.set a (cp_async_wait_group 2)) l = findLabel K l := by
  unfold findLabel
  induction K generalizing a with
  | nil => cases h
  | cons i K ih =>
    cases a with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst i
      simp only [List.set_cons_zero,List.findIdx?_cons,Instr.isLabel]; rfl
    | succ a =>
      simp only [List.set_cons_succ,List.findIdx?_cons,ih a h]

def region (a : Nat) := (144 ≤ a ∧ a ≤ 323) ∨ (350 ≤ a ∧ a ≤ 387)
instance (a : Nat) : Decidable (region a) := by unfold region; infer_instance

theorem zone {c : Config n} (hj : (T ar).J c) (h : busy c) {w : Fin n}
    (hr : (c.pos w).status = .running) : region (c.pos w).pc := by
  obtain ⟨⟨E,he⟩,_⟩ := hj
  have hw := he w
  simp only [PCert.WJ,hr] at hw
  have ew : TA.epoch (c.pos w).pc (c.block.view w) = E := hw.2
  obtain ⟨v, hv, hp⟩ : ∃ v, ((c.pos v).status = .waiting ∨ (c.pos v).status = .running) ∧
      ((c.pos v).pc = 286 ∨ (c.pos v).pc = 287) := by
    rcases h with ⟨v,hv,hp⟩|⟨v,hv,hp⟩
    · exact ⟨v,.inl hv,.inl hp⟩
    · exact ⟨v,.inr hv,.inr hp⟩
  have hv' := he v
  have key : TA.Inv (c.pos v).pc (c.block.view v) ∧ TA.epoch (c.pos v).pc (c.block.view v) = E := by
    rcases hv with hv|hv <;> simp only [PCert.WJ,hv] at hv'
    · exact ⟨hv'.1.1,hv'.2.1⟩
    · exact ⟨hv'.1.1,hv'.2⟩
  have lt : (TA.cnt (c.block.view v)).toNat < TA.Nit c.block.params := by
    change _ < TA.Nit (c.block.view v).params
    rw [TA.Nit_of_false (key.1.f4 (by omega) (by omega))]
    exact key.1.f11 (by omega) (by omega)
  have ev := key.2
  unfold TA.epoch at ev ew
  change TA.ep _ _ (TA.Nit c.block.params) _ = E at ev ew
  have z : TA.zf (c.block.view w) = 0 ∨ TA.zf (c.block.view w) = 3 + 3 * TA.Nit c.block.params := by
    unfold TA.zf; split <;> simp_all only [or_true,true_or,Block.view]
  have epv := TA.ep_cases (c.pos v).pc (TA.cnt (c.block.view v)).toNat (TA.Nit c.block.params) (TA.zf (c.block.view v))
  have epw := TA.ep_cases (c.pos w).pc (TA.cnt (c.block.view w)).toNat (TA.Nit c.block.params) (TA.zf (c.block.view w))
  unfold region
  omega

def ro : Instr → Bool
  | add_s32 .. | add_s64 .. | and_b32 .. | cvt_s64_s32 .. | label ..
  | ldmatrix_sync_aligned_m8n8_x4_shared_b16 .. | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 ..
  | mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ..
  | mov_b16 .. | mov_b32 .. | mov_b32_pack .. | mov_b32_unpack ..
  | or_b32 .. | selp_b32 .. | setp_gt_s32 .. | setp_lt_s32 .. | setp_ne_b32 ..
  | shl_b32 .. | shl_b64 .. | shr_s32 .. | shr_u32 .. | xor_b32 .. => true
  | _ => false

def ck (a : Nat) (i : Instr) :=
  !decide (region a) || ro i || (match i with
    | .guard _ (.bra _) | .bar_sync _ => true
    | .cp_async_wait_group 2 => decide (small a)
    | _ => false)

theorem ckAll : allIdx ck 0 moeGemm1 = true := by decide +kernel

def gl (s : State) (g : GlobalMem) := {s with global := g}

theorem ro_eff (ar : Arith) (i : Instr) (s : State) (h : ro i = true) :
    (step ar i s).shared = s.shared ∧ (step ar i s).global = s.global ∧
    ∀ g, step ar i (gl s g) = gl (step ar i s) g := by
  cases i <;> simp only [ro, Bool.false_eq_true] at h <;> first | contradiction | exact ⟨rfl,rfl,fun _ => rfl⟩

theorem read_eff {a : Nat} {s t : State} {p : Pos} (hr : region a) (hb : Bound a s)
    (hw : warpStep ar moeGemm1 a s = some (p,t)) :
    t.shared = s.shared ∧ t.global = s.global ∧
    ∀ g, warpStep ar moeGemm1 a (gl s g) = some (p,gl t g) := by
  obtain ⟨i,hk,hc⟩ := warpStep_cases hw
  rcases hc with ⟨hc,rfl,rfl⟩|⟨hc,rfl,rfl⟩|⟨l,b,hc,hf,rfl,rfl⟩|⟨hc,rfl,rfl⟩
  · exact ⟨rfl,rfl,fun _ => warpStep_stop hk hc⟩
  · exact ⟨rfl,rfl,fun _ => warpStep_sync hk hc⟩
  · exact ⟨rfl,rfl,fun _ => warpStep_jump hk hc hf⟩
  · have ch : ck a i = true := by simpa using allIdx_get moeGemm1 0 ckAll a i hk
    simp only [ck,hr,decide_true,Bool.not_true,Bool.false_or,Bool.or_eq_true] at ch
    have he : (step ar i s).shared = s.shared ∧ (step ar i s).global = s.global ∧
        ∀ g, step ar i (gl s g) = gl (step ar i s) g := by
      rcases ch with h|h
      · exact ro_eff ar i s h
      · split at h
        · exact ⟨rfl,rfl,fun _ => rfl⟩
        · exact ⟨rfl,rfl,fun _ => rfl⟩
        · have hm := hb (of_decide_eq_true h)
          rw [wait_noop ar 2 s hm]
          exact ⟨rfl,rfl,fun g => wait_noop ar 2 (gl s g) hm⟩
        · cases h
    refine ⟨he.1,he.2.1,fun g => ?_⟩
    rw [warpStep_next (s := gl s g) hk hc,he.2.2]

theorem mirror {a : Nat} {s t : State} {p : Pos} (hb : Bound a s)
    (hw : warpStep ar moeGemm1 a s = some (p,t)) :
    warpStep ar merged a s = some (norm p,t) := by
  by_cases h : a = 286
  · subst a
    rw [warpStep_sync TA.k286 (control_bar _ _)] at hw
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hw)
    have hk : merged[286]? = some (cp_async_wait_group 2) := rfl
    rw [warpStep_next hk (control_plain _ _ rfl),wait_noop ar 2 s (hb (by decide))]
    rfl
  · have he : merged[a]? = moeGemm1[a]? := by rw [merged,List.getElem?_set,ite_eq_right (Ne.symm h)]
    have hf : findLabel merged = findLabel moeGemm1 := funext fun l => findSame l _ _ TA.k286
    have hn : ¬ gate p := fun hp => h ((warpStep_waiting hw hp.1).1.symm.trans hp.2)
    rw [norm,ite_eq_right hn,← hw]
    unfold warpStep
    rw [he,hf]
end Merge
--- AGENT
