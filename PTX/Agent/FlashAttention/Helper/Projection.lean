import Agent.FlashAttention.Helper.Packing

--- AGENT
namespace Pack
open Instr
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSimpArgs false

-- Before each original conversion its destination is scratch in the prior program.
def hidden (b : Bool) (a : Nat) (r : Reg32) :=
  !b && 863 ≤ r.id && r.id < 895 &&
  (a ≤ 868 + (r.id-863) + (r.id-863)/4 || 908 ≤ a)
def mask (a : Nat) (r : Reg32) := hidden false a r
def refineOK (a : Nat) (i : Instr) := (List.range 32).all fun k =>
  !mask a (D k) || mask (a+1) (D k) || isPack k i
def check (a : Nat) (i : Instr) :=
  i.safe (fun _ => false) (mask a) && i.core.safe (fun _ => false) (mask a) &&
  (i.plain || i.noShfl) && ((a < 868 || 908 ≤ a) || refineOK a i) &&
  (!cold a || (List.range 32).any fun k => isPack k i && mask (a+1) (D k)) &&
  (!hot a || (List.range 32).any fun k => isPack k i && active a k)
theorem checks : allIdx check 0 V = true := by decide +kernel

variable {a d : Nat} {b : Bool} {i : Instr} {ar : Arith} {s t : State}
theorem check_get (hk : V[a]? = some i) : check a i = true := by
  have h := allIdx_get _ _ checks _ _ hk
  rwa [Nat.zero_add] at h
theorem safe (hk : V[a]? = some i) : i.safe (fun _ => false) (mask a) = true := by
  have h := check_get hk;simp only [check,Bool.and_eq_true] at h;exact h.1.1.1.1.1
theorem safeCore (hk : V[a]? = some i) : i.core.safe (fun _ => false) (mask a) = true := by
  have h := check_get hk;simp only [check,Bool.and_eq_true] at h;exact h.1.1.1.1.2

abbrev EqAt (b : Bool) (a : Nat) := StEq (fun _ => false) (hidden b a)
theorem weaker (h : EqAt b a s t) : EqAt false a s t := by
  apply StEq.mono _ h;intro r hr;cases b
  · exact hr
  · rfl
theorem ctl (h : EqAt b a s t) (hk : V[a]? = some i) : i.control s.warp = i.control t.warp := by
  have hc := check_get hk
  simp only [check,Bool.and_eq_true] at hc
  rcases Bool.or_eq_true_iff.1 hc.1.1.1.2 with hp | hp
  · rw [control_plain i s.warp hp,control_plain i t.warp hp]
  have he : ∀ j : Instr, ∀ act, j.safe (fun _ => false) (mask a) = true →
      j.lanes s.warp act = j.lanes t.warp act := by
    intro j;induction j with
    | guard p j ih | guard_not p j ih =>
      intro act h';simp only [Instr.safe,Bool.and_eq_true] at h'
      simp only [Instr.lanes,fun l => (h.lane l).pred p h'.1];exact ih _ h'.2
    | _ => intro _ _;rfl
  unfold Instr.control;rw [he i _ (safe hk)]
  unfold Instr.noShfl at hp;split <;> first | rfl | simp_all

theorem reveals {r : Reg32} (hk : V[a]? = some i) (hp : hidden b a r = true)
    (hn : hidden b (a+1) r = false) : ∃ k, r = D k ∧ i = pack k := by
  cases b
  case true => cases hp
  have hl : 863 ≤ r.id ∧ r.id < 895 ∧ 868 ≤ a ∧ a < 908 := by
    simp [hidden] at hp hn
    omega
  have h := check_get hk
  simp only [check,Bool.and_eq_true] at h
  have he := h.1.1.2
  simp only [Bool.or_eq_true,decide_eq_true_eq] at he
  have hh := he.resolve_left (by omega)
  have e : D (r.id-863) = r := by unfold D;rw [Nat.add_sub_of_le hl.1]
  have hu := List.all_eq_true.mp hh _ (List.mem_range.mpr (show r.id-863 < 32 by omega))
  simp only [mask,e,hp,hn,Bool.not_true,Bool.false_or] at hu
  exact ⟨_,e.symm,isPack_eq hu⟩

theorem same (ar : Arith) (h : EqAt b a s t) (hk : V[a]? = some i) :
    EqAt b (a+1) (step ar i s) (step ar i t) := by
  have hs : i.safe (fun _ => false) (hidden b a) = true := by
    cases b
    · exact safe hk
    · have hx : allIdx (fun _ j => j.safe (fun _ => false) (fun _ => false)) 0 V = true := by decide +kernel
      exact allIdx_get _ _ hx _ _ hk
  have h' : EqAt b a (step ar i s) (step ar i t) := stepActive_congr ar i _ _ _ hs h
  refine ⟨fun l => ?_,h'.shared,h'.global,h'.async,h'.params⟩
  have he := h'.lane l
  refine ⟨he.r16,?_,he.r64,he.special,he.pred⟩
  intro r hr
  cases hx : hidden b a r
  · exact he.r32 _ hx
  · obtain ⟨k,rfl,rfl⟩ := reveals hk hx hr
    simp only [pack,Instr.safe,Src.ok,Bool.and_eq_true,Bool.not_eq_true'] at hs
    simp [pack,step,stepActive,onActive,Src.read,(h.lane l).r32 _ hs.1,(h.lane l).r32 _ hs.2]

theorem skip (ar : Arith) (h : EqAt b a s t) (hr : Ready ar a s) (hk : V[a]? = some i)
    (hc : cut b a = true) : i.plain = true ∧ EqAt b (a+1) (step ar i s) t := by
  have hh := check_get hk
  simp only [check,Bool.and_eq_true] at hh
  cases b
  · change cold a = true at hc
    have he := hh.1.2
    simp only [hc,Bool.not_true,Bool.false_or,List.any_eq_true,Bool.and_eq_true] at he
    obtain ⟨k,_,hp,hd⟩ := he
    rw [isPack_eq hp]
    refine ⟨rfl,fun l => ?_,h.shared,h.global,h.async,h.params⟩
    have hl := h.lane l
    refine ⟨hl.r16,?_,hl.r64,hl.special,hl.pred⟩
    intro r hr
    have hn : r ≠ D k := by rintro rfl;change mask _ _ = false at hr;rw [hd] at hr;contradiction
    have hm : hidden false a r = false := by
      simp [cold] at hc;simp [hidden] at hr ⊢;omega
    simp [pack,step,stepActive,onActive,hn,hl.r32 r hm]
  · change hot a = true at hc
    have he := hh.2
    simp only [hc,Bool.not_true,Bool.false_or,List.any_eq_true,Bool.and_eq_true] at he
    obtain ⟨k,hl,hp,ha⟩ := he
    rw [isPack_eq hp]
    have ho : cache ar a s := by
      simp [hot] at hc
      rcases hr.2 with h'|⟨h',_⟩|⟨h',_⟩
      · exact h'
      · omega
      · omega
    refine ⟨rfl,fun l => ?_,h.shared,h.global,h.async,h.params⟩
    have hu := h.lane l
    refine ⟨hu.r16,?_,hu.r64,hu.special,hu.pred⟩
    intro r _
    rw [←hu.r32 r rfl]
    simp [pack,step,stepActive,onActive,Src.read,←ho k (List.mem_range.mp hl) ha l]
    rintro rfl;rfl

theorem skip_kind (hk : V[a]? = some i) (hc : cut b a = true) : ∃ k, i = pack k := by
  have h := check_get hk;simp only [check,Bool.and_eq_true] at h
  cases b
  · change cold a = true at hc
    have he := h.1.2
    simp only [hc,Bool.not_true,Bool.false_or,List.any_eq_true,Bool.and_eq_true] at he
    obtain ⟨k,_,hp,_⟩ := he
    exact ⟨k,isPack_eq hp⟩
  · change hot a = true at hc
    have he := h.2
    simp only [hc,Bool.not_true,Bool.false_or,List.any_eq_true,Bool.and_eq_true] at he
    obtain ⟨k,_,hp,_⟩ := he
    exact ⟨k,isPack_eq hp⟩
end Pack
--- AGENT
