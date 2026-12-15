import Agent.FlashAttention.Helper.Dispatch
--- AGENT
namespace FA
open Instr TA
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def basic (i : Instr) := i.core.distinctDests &&
  match i with
  | Instr.guard _ (bra _) | guard_not _ (bra _) | bra_uni _ | ret => true
  | bar_sync k => k == 0
  | _ => i.unguarded && i.plain

def isEnd (a : Nat) (i : Instr) := match i with
  | ret => a == 1867
  | _ => true

theorem endCheck : allIdx isEnd 0 flashAttention = true := by decide +kernel
theorem aCheck : flashAttention.all basic = true := by decide +kernel

variable {K : List Instr} {c d : Ctx} {a e pc gx gy : Nat} {s t : State} {i : Instr}

theorem basic_get (h : K.all basic = true) (hk : K[a]? = some i) : basic i = true :=
  List.all_eq_true.mp h _ (List.mem_of_getElem? hk)

theorem basic_control (h : basic i = true) (w : WarpState) :
    (i.control w = some .sync ↔ i = .bar_sync 0) ∧
    (i.control w = some .stop ↔ i = .ret) ∧
    ((∃ k, i.core = .bar_sync k) → i = .bar_sync 0) ∧
    (i.core = .ret → i = .ret) ∧
    (noAcc i.core = true ∨ (i.core = i ∧ i.control w = some .next)) := by
  cases i
  case guard p j | guard_not p j =>
    cases j <;> simp [basic,unguarded] at h
    all_goals simp [Instr.control,Instr.core,noAcc] <;> split <;> simp_all
  case bar_sync k =>
    have : k = 0 := by simpa [basic,distinctDests,core] using h
    subst k;simp [core,control_bar,noAcc]
  case ret => simp [core,control_ret,noAcc]
  case bra_uni t => simp [core,control_bra_uni,noAcc]
  all_goals
    simp only [basic,Bool.and_eq_true] at h
    have hh := control_plain _ w h.2.2
    simp [hh,core]

def lastE (c : Ctx) := Ef (Mv c.p) (Nit c.p (b c.z)) + 1

structure Link (K : List Instr) where
  sim : ∀ ar, FSim ar flashAttention K
  basicK : K.all basic = true
  async : ∀ {ar a t s}, (sim ar).R a t s → t.async = s.async
  skip : ∀ {ar a t s i}, (sim ar).R a t s → flashAttention[a]? = some i →
    (sim ar).f (a+1) = (sim ar).f a → i.control t.warp = some .next ∧ (sim ar).R (a+1) (step ar i t) s
  loc : ∀ {c : Ctx} {a t s i gx gy}, Reach c a t → Bound c gx gy →
    (sim c.ar).R a t s → (sim c.ar).f (a+1) ≠ (sim c.ar).f a →
    K[(sim c.ar).f a]? = some i →
    Local c (flashRule.launch gx gy 108 c.p) (epoch a t) s i.core (redAt a) ∧
    (redAt a = true → K[(sim c.ar).f a+1]? = some (.bar_sync 0))

namespace Link
variable (C : Link K)

def Inv (c : Ctx) (e pc : Nat) (s : State) :=
  ∃ a t, Reach c a t ∧ epoch a t = e ∧ (C.sim c.ar).R a t s ∧
    (C.sim c.ar).f a = pc ∧ (C.sim c.ar).f (a+1) ≠ (C.sim c.ar).f a

theorem normalize {a : Nat} {t : State} (r : Reach c a t) (h : (C.sim c.ar).R a t s) :
    C.Inv c (epoch a t) ((C.sim c.ar).f a) s := by
  by_cases he : (C.sim c.ar).f (a+1) = (C.sim c.ar).f a
  · obtain ⟨p,u,hw,hg⟩ := good c.ar _ _ r.inv
    obtain ⟨i,hk,_⟩ := warpStep_cases hw
    obtain ⟨hc,hr⟩ := C.skip h hk he
    rw [warpStep_next hk hc] at hw
    cases hw
    change TA.Inv (a+1) (step c.ar i t) ∧ epoch (a+1) (step c.ar i t) = epoch a t ∧ _ at hg
    have hh := normalize (.next r hk (.inl hc) hg.1) hr
    rwa [hg.2.1, he] at hh
  · exact ⟨a,t,r,rfl,h,rfl,he⟩
termination_by mu a t
decreasing_by exact hg.2.2

theorem init (hs : Env c s) (h : ∀ l, s.async l = ⟨[],[],0⟩) : C.Inv c 0 0 s := by
  have hh := C.normalize (.init hs h) ((C.sim c.ar).init s)
  rw [(C.sim c.ar).f_zero] at hh
  exact hh

theorem mem (hi : C.Inv c e pc s) (hp : s.params = t.params) (hw : s.warp = t.warp)
    (ha : s.async = t.async) : C.Inv c e pc t := by
  obtain ⟨a,u,r,he,hr,hf,hn⟩ := hi
  have h := (C.sim c.ar).R_stable _ _ _ t.shared t.global hr
  rw [show {s with shared:=t.shared,global:=t.global} = t by cases s;cases t;simp_all only [State.mk.injEq,and_self]] at h
  exact ⟨_,_,.mem t.shared t.global r,he,h,hf,hn⟩

theorem site (hi : C.Inv c e pc s) (hb : Bound c gx gy) (hk : K[pc]? = some i) :
    ∃ red, Local c (flashRule.launch gx gy 108 c.p) e s i.core red ∧
      (red = true → K[pc+1]? = some (.bar_sync 0)) := by
  obtain ⟨a,u,r,rfl,hr,rfl,hn⟩ := hi
  exact ⟨_,C.loc r hb hr hn hk⟩

theorem openInv (hi : C.Inv c e pc s) (l : Fin 32) {x : BitVec 32} (h : x ∈ (aq (s.async l)).all) :
    Open c e l x := by
  obtain ⟨a,u,r,rfl,hr,rfl,hn⟩ := hi
  rw [← C.async hr] at h
  exact opened r _ h

def Sync (c : Ctx) (e pc : Nat) := ∃ a t, Reach c a t ∧ epoch a t = e ∧
  atSync flashAttention a t.warp ∧ (C.sim c.ar).f a = pc

theorem Sync.lt {C : Link K} (h : C.Sync c e pc) : e < lastE c := by
  obtain ⟨a,t,r,rfl,hs,_⟩ := h
  unfold lastE
  rw [←r.env.1,←show zOf t = b c.z from (r.env.2 0).2.2.2]
  rcases ep_bar r.inv (bar_of_sync hs) with ⟨_,he⟩|⟨hn,j,he,hl,_⟩
  · omega
  · have hh := Ef_mono (Mv t.params) ((cnt t).toNat+1) (Nit t.params (zOf t)) hn; omega

theorem Sync.eq {C : Link K} {q : Nat} (h : C.Sync c e pc) (h' : C.Sync d e q)
    (hp : c.p = d.p) (hz : c.z = d.z) (ha : c.ar = d.ar) : pc = q := by
  obtain ⟨a,t,r,rfl,hs,rfl⟩ := h
  obtain ⟨a',u,r',he',hs',rfl⟩ := h'
  have he := TA.align _ _ _ _ r.inv r'.inv (r.env.1.trans (hp.trans r'.env.1.symm))
    ((r.env.2 0).2.2.2.trans ((congrArg b hz).trans (r'.env.2 0).2.2.2.symm)) hs hs' he'.symm
  rw [he,ha]

def Result (c : Ctx) (e pc : Nat) (s : State) (p : Pos) (u : State) : Prop :=
  match p.status with
  | .running => C.Inv c e p.pc u
  | .waiting => C.Sync c e pc ∧ C.Inv c (e+1) (pc+1) s
  | .done => e = lastE c ∧ ∀ l, (s.async l).open = []

theorem advance (hi : C.Inv c e pc s) :
    ∃ p u, warpStep c.ar K pc s = some (p,u) ∧ C.Result c e pc s p u := by
  obtain ⟨a,t,r,rfl,hr,rfl,hn⟩ := hi
  obtain ⟨p,u,hw,hg⟩ := good c.ar _ _ r.inv
  rcases (C.sim c.ar).step _ _ _ _ _ hr hw with ⟨_,hh,_⟩ | ⟨v,hv,_,_,hr'⟩
  · exact (hn hh).elim
  refine ⟨_,_,hv,?_⟩
  obtain ⟨i,hk,h⟩ := warpStep_cases hw
  obtain ⟨h1,h2,_⟩ := basic_control (basic_get aCheck hk) t.warp
  rcases h with ⟨hc,rfl,rfl⟩|⟨hc,rfl,rfl⟩|⟨z,q,hc,hq,rfl,rfl⟩|⟨hc,rfl,rfl⟩
  · have := h2.mp hc;subst i
    have h := allIdx_get _ _ endCheck _ _ hk
    have he : a = 1867 := by simpa [isEnd] using h
    subst a
    refine ⟨?_,fun l => ?_⟩
    · unfold lastE; rw [←r.env.1,←show zOf u = b c.z from (r.env.2 0).2.2.2];rfl
    · rw [←C.async hr];exact closed r l
  · obtain ⟨_,rfl,_⟩ := warpStep_waiting hv rfl
    have := h1.mp hc;subst i
    obtain ⟨he,hr''⟩ := hr'
    refine ⟨⟨_,_,r,rfl,⟨_,hk,hc⟩,rfl⟩,?_⟩
    have rr : Reach c (a+1) u := .next r hk (.inr hc) hg.1
    have hh := C.normalize rr hr''
    rwa [he,hg.2.1] at hh
  · have hh := C.normalize (.jump r hk hc hq hg.1) hr'
    rwa [hg.2.1] at hh
  · have hh := C.normalize (.next r hk (.inl hc) hg.1) hr'
    rwa [hg.2.1] at hh

theorem result (hi : C.Inv c e pc s) {p : Pos} (hw : warpStep c.ar K pc s = some (p,t)) :
    C.Result c e pc s p t := by
  obtain ⟨_,_,hh,hr⟩ := C.advance hi
  rw [hw] at hh;cases hh;exact hr

theorem pass (hi : C.Inv c e pc s) (hk : K[pc]? = some (.bar_sync 0)) :
    C.Sync c e pc ∧ C.Inv c (e+1) (pc+1) s :=
  C.result hi (warpStep_sync hk (control_bar ..))

theorem finish (hi : C.Inv c e pc s) (hk : K[pc]? = some .ret) :
    e = lastE c ∧ ∀ l, (s.async l).open = [] :=
  C.result hi (warpStep_stop hk (control_ret ..))

end Link
end FA
--- AGENT
