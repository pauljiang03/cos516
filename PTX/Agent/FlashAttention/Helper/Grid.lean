import Agent.FlashAttention.Helper.Events
--- AGENT
namespace FA
open Instr
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

variable {gx gy : Nat} {K : List Instr} {ar : Arith} {P : Params} {k : BlockId gx gy 108}
  {c d : Config 4} {w : Fin 4} {lg : List (Event 4)}
namespace Witness
variable (C : Witness K)

def GI (ar : Arith) (P : Params) (g : GridConfig gx gy 108 4) (log : BlockId gx gy 108 → List (Event 4)) :=
  ∀ k, C.BI ar P k (g.view k) (log k)

theorem refresh (hi : C.BI ar P k c lg) (gl : GlobalMem) : C.BI ar P k (cfgGlobal c gl) lg := by
  obtain ⟨h,e,hw,hl⟩ := hi
  exact ⟨h,e,fun w => ⟨C.mem (hw w).1 rfl rfl rfl,(hw w).2⟩,hl⟩

theorem trace (hb : Layout P gx gy) (sched : List (BlockId gx gy 108 × Fin 4))
    (g : GridConfig gx gy 108 4) (log : BlockId gx gy 108 → List (Event 4))
    {g' : GridConfig gx gy 108 4} {log' : BlockId gx gy 108 → List (Event 4)}
    (hi : C.GI ar P g log) (ht : traceGrid ar K sched g log = some (g',log')) :
    C.GI ar P g' log' := by
  induction sched generalizing g log with
  | nil => simp only [traceGrid] at ht;cases ht;exact hi
  | cons kw rest ih =>
    obtain ⟨k,w⟩ := kw
    simp only [traceGrid] at ht
    cases hs : stepWarp ar K w (g.view k) with
    | none => simp [hs] at ht
    | some b =>
      simp only [hs,Option.bind_some] at ht
      refine ih _ _ ?_ ht
      intro j
      by_cases hj : j = k
      · subst j
        rw [view_setBlock_self g k b.release (by rw [release_block,stepWarp_params hs];rfl)]
        simp only [↓reduceIte]
        obtain ⟨_,e,hw,hl⟩ := hi k
        exact C.releaseBI (C.stepWI hw hs) (C.append hw hb hl hs)
      · simp only [hj,↓reduceIte,view_setBlock_ne _ _ _ _ hj]
        exact C.refresh (hi j) _
variable {gz n : Nat}
theorem trace_run (ar : Arith) : ∀ (sched : List (BlockId gx gy gz × Fin n))
    (c : GridConfig gx gy gz n) (log : BlockId gx gy gz → List (Event n)) (c' : GridConfig gx gy gz n),
    runGrid ar K sched c = some c' → ∃ log', traceGrid ar K sched c log = some (c', log') := by
  intro sched
  induction sched with
  | nil =>
    intro c log c' h
    simp only [runGrid, Option.some.injEq] at h
    exact ⟨log, by simp [traceGrid, h]⟩
  | cons kw rest ih =>
    intro c log c' h
    obtain ⟨k, w⟩ := kw
    simp only [runGrid] at h
    cases hs : stepWarp ar K w (c.view k) with
    | none => simp [hs] at h
    | some b =>
      simp only [hs, Option.bind_some] at h
      obtain ⟨log', hl⟩ := ih _ (fun j =>
        if j = k then
          (if b.atBarrier then closeLog b (log k ++ warpEvents ar K w (c.view k))
           else log k ++ warpEvents ar K w (c.view k))
        else log j) _ h
      exact ⟨log', by simp only [traceGrid, hs, Option.bind_some]; exact hl⟩

theorem both (C : Witness K) (ar : Arith) (start : Grid gx gy gz n) (hv : start.validLaunch flashRule) :
    gridRaceFree ar K start ∧ gridSafe ar (flashRule.launch gx gy gz start.params) K start := by
  obtain ⟨hv,_,_,_,_,hq,hn,hg,hp,_,hl⟩ := hv
  change n = 4 at hn
  have hz : gz = 108 := hg.1
  subst n;subst gz
  have hb := layout hg hp hl
  have h0 : C.GI ar start.params (GridConfig.start start) (fun _ => []) := by
    intro k
    refine ⟨?_,0,?_,by simp [LI]⟩
    · apply Bool.eq_false_iff.mpr
      intro h;obtain ⟨v,hh⟩ := ((atBarrier_iff _).mp h).1;cases hh
    · exact fun w => ⟨C.init ⟨rfl,hv k w⟩ (hq k w),by simp [GridConfig.start,GridConfig.view]⟩
  constructor
  · intro sched g log ht k w b hs
    have hi := C.trace hb sched _ _ h0 ht
    obtain ⟨_,e,hw,hh⟩ := hi k
    refine ⟨C.norace hw hb hh hs,?_⟩
    rintro ⟨j,x,y,hj,hx,hy,hg',ho,hw'⟩
    obtain ⟨_,_,_,hlog⟩ := hi j
    obtain ⟨_,_,_,ha,_⟩ := C.event hw hb hy
    have he := overlap_isGlobal ho
    rcases ha with ⟨_,ha⟩|⟨h,_⟩
    · obtain ⟨h1,h2,h3,_⟩ := g_conflict (c:=ctx ar start.params j x.warp) (d:=ctx ar start.params k w)
        (bound hb) (bound hb) rfl ((hlog _ hx).1 hg') ha ho hw'
      exact hj (Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3)))
    · simp [hg',h] at he
  · intro sched g hr k w
    obtain ⟨log,ht⟩ := trace_run ar sched _ (fun _ => []) _ hr
    exact C.block_safe hb (C.trace hb sched _ _ h0 ht k) w

theorem race (C : Witness K) : raceFreeFor flashRule K := fun ar _ _ _ _ start h => (C.both ar start h).1
theorem safe (C : Witness K) : safeFor flashRule K := fun ar _ _ _ _ start h => (C.both ar start h).2
end Witness

theorem Link.race (C : Link K) : raceFreeFor flashRule K := C.witness.race
theorem Link.safe (C : Link K) : safeFor flashRule K := C.witness.safe

def selfSim (ar : Arith) : FSim ar flashAttention flashAttention where
  f := id
  R := fun _ => Eq
  f_mono := fun _ _ h => h
  f_zero := rfl
  R_mem := by intro _ _ _ h;subst_vars;exact ⟨rfl,rfl⟩
  R_stable := by intro _ _ _ _ _ h;subst_vars;rfl
  init := fun _ => rfl
  step := by
    intro a t s p u h hw;subst s
    refine .inr ⟨u,hw,rfl,rfl,?_⟩
    cases p.status <;> simp
  prog := by intro _ _ _ h;subst_vars;exact id

theorem red_bar {a : Nat} (h : redAt a = true) : flashAttention[a+1]? = some (.bar_sync 0) := by
  simp [redAt] at h;rcases h with rfl|rfl|rfl|rfl <;> rfl

def linkA : Link flashAttention where
  sim := selfSim
  basicK := aCheck
  async := fun h => congrArg State.async h
  skip := by intro _ _ _ _ _ _ _ h;exact (Nat.succ_ne_self _ h).elim
  loc := by
    intro c a t s i gx gy r hb hh _ hk
    change t = s at hh;subst s
    exact ⟨lookup r hb hk,red_bar⟩
end FA
--- AGENT
