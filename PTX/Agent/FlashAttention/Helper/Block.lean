import Agent.FlashAttention.Helper.Witness
--- AGENT
namespace FA
open Instr
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

variable {gx gy e : Nat} {K : List Instr} {ar : Arith} {P : Params} {k : BlockId gx gy 108}
  {c d : Config 4} {w : Fin 4} {lg : List (Event 4)}
abbrev ctx (ar : Arith) (P : Params) (k : BlockId gx gy 108) (w : Fin 4) : Ctx :=
  ⟨P,k.1.val,k.2.1.val,k.2.2.val,w,ar⟩

theorem bound (h : Layout P gx gy) : Bound (ctx ar P k w) gx gy :=
  ⟨h,k.1.isLt,k.2.1.isLt,k.2.2.isLt⟩

def Bar (K : List Instr) (c : Config 4) (w : Fin 4) :=
  K[(c.pos w).pc]? = some (.bar_sync 0)

def LI (ar : Arith) (P : Params) (k : BlockId gx gy 108) (K : List Instr) (e : Nat)
    (c : Config 4) (lg : List (Event 4)) :=
  ∀ f ∈ lg, (f.access.range.isGlobal = true → GOK (ctx ar P k f.warp) f.lane f.access) ∧
    (f.access.range.isGlobal = false → f.access.kind ≠ .copyLoad ∧
      (f.closed = true ∨ ∃ red, Shared (ctx ar P k f.warp) e f.lane f.access red ∧
        (red = true → Bar K c f.warp)))

namespace Witness
variable (C : Witness K)

def WI (ar : Arith) (P : Params) (k : BlockId gx gy 108) (e : Nat) (c : Config 4) :=
  ∀ w, C.Inv (ctx ar P k w) e (c.pos w).pc (c.block.view w) ∧
    ((c.pos w).status = .waiting → Bar K c w) ∧
    ((c.pos w).status = .done → K[(c.pos w).pc]? = some .ret)

def BI (ar : Arith) (P : Params) (k : BlockId gx gy 108) (c : Config 4) (lg : List (Event 4)) :=
  c.atBarrier = false ∧ ∃ e, C.WI ar P k e c ∧ LI ar P k K e c lg

theorem stepWI (hi : C.WI ar P k e c) (hs : stepWarp ar K w c = some d) : C.WI ar P k e d := by
  by_cases hr : (c.pos w).status = .running
  · rw [stepWarp_running c w hr,Option.map_eq_some_iff] at hs
    obtain ⟨⟨p,s⟩,hw,rfl⟩ := hs
    intro v
    by_cases hv : v = w
    · subst v
      have hp := warpStep_params hw
      have he : ((c.setWarp w p s).block.view w) = s := by
        cases s;simp [Config.setWarp,Block.view,Block.update] at hp ⊢;exact hp.symm
      change C.Inv _ _ ((c.setWarp w p s).pos w).pc _ ∧ _
      unfold Bar
      rw [he,show (c.setWarp w p s).pos w = p by simp [Config.setWarp]]
      obtain ⟨i,hk,hh⟩ := warpStep_cases hw
      obtain ⟨h1,h2,_⟩ := basic_control (basic_get C.basicK hk) (c.block.view w).warp
      rcases hh with ⟨hc,rfl,rfl⟩|⟨hc,rfl,rfl⟩|⟨_,_,_,_,rfl,rfl⟩|⟨_,rfl,rfl⟩
      · exact ⟨(hi w).1,by simp,fun _ => hk.trans (congrArg _ (h2.mp hc))⟩
      · exact ⟨(hi w).1,fun _ => hk.trans (congrArg _ (h1.mp hc)),by simp⟩
      · exact ⟨C.run (hi w).1 hw,by simp⟩
      · exact ⟨C.run (hi w).1 hw,by simp⟩
    · unfold Bar
      change C.Inv _ _ ((c.setWarp w p s).pos v).pc _ ∧ _
      rw [show (c.setWarp w p s).pos v = c.pos v by simp [Config.setWarp,hv]]
      exact ⟨C.mem (hi v).1 rfl (by simp [Config.setWarp,Block.view,Block.update,hv])
        (by simp [Config.setWarp,Block.view,Block.update,hv]),(hi v).2⟩
  · rw [stepWarp_not_running c w hr] at hs;cases hs;exact hi

theorem releasable (hi : C.WI ar P k e c) (h : c.atBarrier = true) :
    ∀ v, (c.pos v).status = .waiting := by
  obtain ⟨⟨w,hw⟩,hn,_⟩ := (atBarrier_iff _).mp h
  have hl := C.lt (C.pass (hi w).1 ((hi w).2.1 hw)).1
  intro v
  cases hv : (c.pos v).status with
  | running => exact (hn v hv).elim
  | done => exact (Nat.ne_of_lt hl (C.finish (hi v).1 ((hi v).2.2 hv)).1).elim
  | waiting => rfl

theorem releaseBI (hi : C.WI ar P k e c) (hl : LI ar P k K e c lg) :
    C.BI ar P k c.release (if c.atBarrier then closeLog c lg else lg) := by
  cases hb : c.atBarrier with
  | false => rw [release_of_not _ hb];exact ⟨hb,e,hi,hl⟩
  | true =>
    have hh := C.releasable hi hb
    have hp (v : Fin 4) : c.release.pos v = ⟨(c.pos v).pc+1,.running⟩ := by
      simp [release_pos_of _ hb,hh]
    refine ⟨?_,e+1,?_,?_⟩
    · apply Bool.eq_false_iff.mpr
      intro h;obtain ⟨v,hv⟩ := ((atBarrier_iff _).mp h).1;rw [hp] at hv;cases hv
    · intro v;unfold Bar;rw [hp,release_block]
      exact ⟨(C.pass (hi v).1 ((hi v).2.1 (hh v))).2,by simp⟩
    · change LI _ _ _ _ _ _ (closeLog c lg)
      intro f hf
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      obtain ⟨h1,h2⟩ := hl _ hg
      split
      · exact ⟨h1,fun h => ⟨(h2 h).1,.inl rfl⟩⟩
      · next hn => exact ⟨h1,fun h => (hn ⟨hh _,(h2 h).1⟩).elim⟩

theorem block_safe (hb : Layout P gx gy) (hi : C.BI ar P k c lg) (w : Fin 4) :
    safeStep ar (flashRule.launch gx gy 108 P) K w c := by
  obtain ⟨_,e,h,_⟩ := hi
  unfold safeStep;split
  · next i _ hk =>
    obtain ⟨red,hl,_⟩ := C.site (h w).1 (bound hb) hk
    have hc := basic_get C.basicK hk
    obtain ⟨_,_,hb',hr,_⟩ := basic_control hc (c.block.view w).warp
    refine ⟨?_,fun l _ => ⟨?_,fun a ha => ((hl.1 l).2 a ha).1⟩⟩
    · unfold Config.safeControl;split
      · next b he =>
        have hs := (C.pass (h w).1 (hk.trans (congrArg _ (hb' ⟨b,he⟩)))).1
        intro v;constructor
        · intro hd;exact Nat.ne_of_lt (C.lt hs) (C.finish (h v).1 ((h v).2.2 hd)).1
        · intro hw;exact C.eq (C.pass (h v).1 ((h v).2.1 hw)).1 hs rfl rfl rfl
      · next he =>
        obtain ⟨he',ha⟩ := C.finish (h w).1 (hk.trans (congrArg _ (hr he)))
        exact ⟨fun v hv => Nat.ne_of_lt (C.lt (C.pass (h v).1 ((h v).2.1 hv)).1) he',ha⟩
      · trivial
    · have hd : i.core.distinctDests = true := by unfold basic at hc; simp only [Bool.and_eq_true] at hc;exact hc.1
      have ha := (hl.1 l).1
      generalize i.core = j at hd ha ⊢;cases j <;> exact ⟨hd,ha⟩
  · trivial
end Witness
end FA
--- AGENT
