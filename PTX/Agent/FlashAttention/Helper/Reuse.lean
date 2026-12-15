import Agent.FlashAttention.Helper.PackSim
import Agent.FlashAttention.Helper.Transfer

--- AGENT
namespace Pack
open Instr FA
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option autoImplicit false

theorem prior_eq : K false = OPT.prior := by rfl
def prev : Link (K false) := prior_eq.symm ▸ priorLink

theorem eqv : Equivalent flashAttentionB := by
  rw [←packed]
  have hp : Equivalent (K false) := prior_eq.symm ▸ prior_equiv
  intro gx gy gz n ar s
  have h := hp gx gy gz n ar s
  have u := (sim false ar).grid_equiv s
  have v := (sim true ar).grid_equiv s
  exact ⟨(h.1.trans u.1.symm).trans v.1,fun out => ((h.2 out).trans (u.2 out).symm).trans (v.2 out)⟩

variable {a e pc q gx gy : Nat} {i : Instr} {s t u : State} {c : Ctx}
structure Aligned (c : Ctx) (e a : Nat) (s t : State) : Prop where
  ready : Ready c.ar a s
  eq : EqAt false a s t
  inv : prev.Inv c e (pos false a) t

def Inv (c : Ctx) (e pc : Nat) (s : State) :=
  ∃ a t, Aligned c e a s t ∧ pos true a = pc ∧ cut true a = false
def Sync (c : Ctx) (e pc : Nat) :=
  ∃ a, prev.Sync c e (pos false a) ∧ pos true a = pc ∧ cut false a = false

theorem advance (h : Aligned c e a s t) (hk : V[a]? = some i) (hc : i.control s.warp = some .next) :
    ∃ u, Aligned c e (a+1) (step c.ar i s) u := by
  have hr := ready_step h.ready hk (.inl hc)
  cases hh : cut false a with
  | true =>
    refine ⟨t,hr,(skip c.ar h.eq h.ready hk hh).2,?_⟩
    rw [flat hh];exact h.inv
  | false =>
    refine ⟨step c.ar i t,hr,same _ h.eq hk,?_⟩
    rw [up hh]
    exact prev.witness.run h.inv (warpStep_next (look hk hh) ((ctl h.eq hk).symm.trans hc))

theorem hot_same (h : Ready c.ar a s) (hk : V[a]? = some i) (hh : cut true a = true) :
    step c.ar i s = s := by
  have idh : EqAt true a s s := ⟨fun _ => ⟨fun _ _ => rfl,fun _ _ => rfl,rfl,rfl,fun _ _ => rfl⟩,rfl,rfl,rfl,rfl⟩
  have he := (skip c.ar idh h hk hh).2
  obtain ⟨k,rfl⟩ := skip_kind hk hh
  have hw : (step c.ar (pack k) s).warp = s.warp := by
    funext l
    apply LaneState.ext
    · rfl
    · funext r;exact (he.lane l).r32 r rfl
    · rfl
    · rfl
    · rfl
  change {s with warp := (step c.ar (pack k) s).warp} = s
  rw [hw]

theorem normalize {a : Nat} {s t : State} (h : Aligned c e a s t) : Inv c e (pos true a) s := by
  cases hh : cut true a with
  | false => exact ⟨_,_,h,rfl,hh⟩
  | true =>
    have hl : a < V.length := by rw [vl];simp [cut,hot] at hh;omega
    have hk := List.getElem?_eq_getElem hl
    obtain ⟨k,he⟩ := skip_kind hk hh
    obtain ⟨u,hu⟩ := advance h hk (by rw [he];rfl)
    have hr := normalize hu
    rwa [hot_same h.ready hk hh,flat hh] at hr
termination_by V.length-a
decreasing_by omega

theorem run (h : Inv c e pc s) (hw : warpStep c.ar (K true) pc s = some (⟨q,.running⟩,u)) :
    Inv c e q u := by
  obtain ⟨a,t,ha,rfl,hn⟩ := h
  obtain ⟨i,hk,hc⟩ := warpStep_cases hw
  have hv := back hn hk
  rcases hc with ⟨_,hh,_⟩|⟨_,hh,_⟩|⟨l,d,hc,hf,hq,rfl⟩|⟨hc,hq,rfl⟩
  · cases hh
  · cases hh
  · cases hq
    obtain ⟨x,he⟩ := edge hv (control_jump_core _ _ _ hc)
    have hl := (labels _ he).2
    rw [hl true] at hf;cases hf
    have ho : cut false a = false := by
      cases hh : cut false a
      · rfl
      · obtain ⟨k,rfl⟩ := skip_kind hv hh
        rw [control_plain _ _ (show (pack k).plain = true from rfl)] at hc;cases hc
    exact normalize (t := t) ⟨ready_jump ha.ready hv hc he,eq_jump ha.eq he,
      prev.witness.run ha.inv (warpStep_jump (look hv ho) ((ctl ha.eq hv).symm.trans hc) (hl false))⟩
  · cases hq
    obtain ⟨v,hv'⟩ := advance ha hv hc
    rw [←up hn];exact normalize hv'

theorem inject (ha : cut false a = false) (hb : cut false q = false)
    (he : pos false a = pos false q) : a = q := by
  rcases Nat.lt_trichotomy a q with h|h|h
  · have := pm false (a+1) q h;rw [up ha] at this;omega
  · exact h
  · have := pm false (q+1) a h;rw [up hb] at this;omega

theorem pass (h : Inv c e pc s) (hk : (K true)[pc]? = some (.bar_sync 0)) :
    Sync c e pc ∧ Inv c (e+1) (pc+1) s := by
  obtain ⟨a,t,ha,rfl,hn⟩ := h
  have hv := back hn hk
  have ho : cut false a = false := by
    cases hh : cut false a
    · rfl
    · obtain ⟨k,hk'⟩ := skip_kind hv hh;cases hk'
  obtain ⟨hs,hi⟩ := prev.pass ha.inv (look hv ho)
  rw [←up ho] at hi
  refine ⟨⟨_,hs,rfl,ho⟩,?_⟩
  rw [←up hn]
  exact normalize (t:=t) ⟨ready_step ha.ready hv (.inr (control_bar ..)),same c.ar ha.eq hv,hi⟩

theorem after (ho : cut false a = false) (hn : cut true a = false)
    (h : (K false)[pos false a+1]? = some (.bar_sync 0)) :
    (K true)[pos true a+1]? = some (.bar_sync 0) := by
  have hh : cut false (a+1) = false := by
    apply Bool.eq_false_iff.mpr;intro he
    have : a = 819 := by simp [cut,cold] at ho he;omega
    subst a
    rw [show (K false)[pos false 819+1]? = some (.label ⟨4⟩) from rfl] at h;cases h
  rw [←up ho] at h
  have hb := back hh h
  rw [←up hn]
  apply look hb
  cases he : cut true (a+1)
  · rfl
  · obtain ⟨k,hk⟩ := skip_kind hb he;cases hk

theorem site (hi : Inv c e pc s) (hb : Bound c gx gy) (hk : (K true)[pc]? = some i) :
    ∃ red, Local c (flashRule.launch gx gy 108 c.p) e s i.core red ∧
      (red = true → (K true)[pc+1]? = some (.bar_sync 0)) := by
  obtain ⟨a,t,ha,rfl,hn⟩ := hi
  have hv := back hn hk
  cases ho : cut false a with
  | true =>
    obtain ⟨k,rfl⟩ := skip_kind hv ho
    exact ⟨false,by simp [pack,Local,core,Dyn,Instr.accesses],by simp⟩
  | false =>
    obtain ⟨red,hx,hr⟩ := prev.site ha.inv hb (look hv ho)
    have ht : EqAt false a t s :=
      ⟨fun l => ⟨fun r h => ((ha.eq.lane l).r16 r h).symm,fun r h => ((ha.eq.lane l).r32 r h).symm,
        (ha.eq.lane l).r64.symm,(ha.eq.lane l).special.symm,fun p h => ((ha.eq.lane l).pred p h).symm⟩,
       ha.eq.shared.symm,ha.eq.global.symm,ha.eq.async.symm,ha.eq.params.symm⟩
    have hh := safeCore hv
    have he : ∀ l, i.core.accesses c.ar t l = i.core.accesses c.ar s l := FA.acc ht hh
    have he' : (step c.ar i.core t).async = (step c.ar i.core s).async :=
      (stepActive_congr c.ar i.core _ _ _ hh ht).async
    refine ⟨red,⟨fun l => ⟨FA.dyn ht hh l (hx.1 l).1,?_⟩,?_⟩,fun h => after ho hn (hr h)⟩
    · simp only [←he,←he',←ht.async]
      exact (hx.1 l).2
    · simp only [←he];exact hx.2

def witness : Witness (K true) where
  Inv := Inv
  Sync := Sync
  basicK := by rw [packed];decide +kernel
  init := by
    intro c s hs ho
    exact normalize (a:=0) (t:=s) ⟨cache_init c.ar s,(sim false c.ar |>.init s).1,prev.init hs ho⟩
  mem := by
    rintro c e pc s u ⟨a,t,h,rfl,hn⟩ hp hw hx
    have he : {s with shared:=u.shared,global:=u.global} = u := by
      cases s;cases u;simp_all only
    refine ⟨a,{t with shared:=u.shared,global:=u.global},?_,rfl,hn⟩
    have hh : Aligned c e a {s with shared:=u.shared,global:=u.global} {t with shared:=u.shared,global:=u.global} :=
      ⟨h.ready,⟨h.eq.lane,rfl,rfl,h.eq.async,h.eq.params⟩,prev.mem h.inv rfl rfl rfl⟩
    rwa [he] at hh
  site := site
  openInv := by
    rintro c e pc s ⟨a,t,h,rfl,hn⟩ l x hx
    rw [h.eq.async] at hx
    exact prev.openInv h.inv l hx
  lt := by rintro c e pc ⟨_,hs,_,_⟩; exact hs.lt
  eq := by
    rintro c d e pc q ⟨a,hs,rfl,ha⟩ ⟨b,ht,rfl,hb⟩ hp hz hr
    exact congrArg (pos true) (inject ha hb (hs.eq ht hp hz hr))
  run := run
  pass := pass
  finish := by
    rintro c e pc s ⟨a,t,h,rfl,hn⟩ hk
    have hv := back hn hk
    have ho : cut false a = false := by
      cases hh : cut false a
      · rfl
      · obtain ⟨k,hk'⟩ := skip_kind hv hh;cases hk'
    rw [h.eq.async]
    exact prev.finish h.inv (look hv ho)
end Pack

def FA.linkB : FA.Witness flashAttentionB := Pack.packed ▸ Pack.witness
theorem flashAttention_equiv' : Equivalent flashAttentionB := Pack.eqv
--- AGENT
