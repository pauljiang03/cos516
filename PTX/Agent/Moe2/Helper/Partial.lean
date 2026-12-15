import Agent.Moe2.Helper.Termination
set_option autoImplicit false
set_option maxRecDepth 100000
open Instr
variable {n gx gy gz : Nat} {ar : Arith} {K : List Instr}
-- Partial progress for arbitrary starts. Only the initial guarded branch can diverge.
structure PCert (ar : Arith) (K : List Instr) where
  inv : Nat → State → Prop
  epoch : Nat → State → Nat
  mu : Nat → State → Nat
  inv_stable : ∀ a s sh gl, inv a s → inv a { s with shared := sh, global := gl }
  epoch_stable : ∀ a s sh gl, epoch a { s with shared := sh, global := gl } = epoch a s
  mu_stable : ∀ a s sh gl, mu a { s with shared := sh, global := gl } = mu a s
  init : ∀ s, inv 0 s
  epoch_init : ∀ s, epoch 0 s = 0
  step : ∀ a s, inv a s → (a = 13 ∧ warpStep ar K a s = none) ∨ ∃ p s', warpStep ar K a s = some (p, s') ∧
      match p.status with
      | Status.running => inv p.pc s' ∧ epoch p.pc s' = epoch a s ∧ mu p.pc s' < mu a s
      | Status.waiting => inv (a + 1) s ∧ epoch (a + 1) s = epoch a s + 1 ∧ mu (a + 1) s < mu a s
      | Status.done => 0 < mu a s
  align : ∀ a s a' s', inv a s → inv a' s' → s.params = s'.params →
      atSync K a s.warp → atSync K a' s'.warp → epoch a s = epoch a' s' → a = a'

namespace PCert
variable (T : PCert ar K)

def WJ (E : Nat) (p : Pos) (s : State) : Prop :=
  match p.status with
  | Status.running => T.inv p.pc s ∧ T.epoch p.pc s = E
  | Status.waiting => T.inv p.pc s ∧ T.epoch p.pc s = E ∧ atSync K p.pc s.warp
  | Status.done => True

def wm (p : Pos) (s : State) : Nat :=
  match p.status with
  | Status.running => T.mu p.pc s
  | Status.waiting => T.mu (p.pc + 1) s
  | Status.done => 0

def M (c : Config n) : Nat :=
  ((List.finRange n).map fun w => T.wm (c.pos w) (c.block.view w)).sum

def J (c : Config n) : Prop :=
  (∃ E, ∀ w, T.WJ E (c.pos w) (c.block.view w)) ∧
  ((∃ w, (c.pos w).status = Status.running) ∨ ∀ w, (c.pos w).status = Status.done)

theorem WJ_stable (E : Nat) (p : Pos) (s : State) (sh : SharedMem) (gl : GlobalMem)
    (h : T.WJ E p s) : T.WJ E p { s with shared := sh, global := gl } := by
  unfold WJ at *
  cases hst : p.status with
  | running =>
    simp only [hst] at h ⊢
    exact ⟨T.inv_stable _ _ _ _ h.1, by rw [T.epoch_stable]; exact h.2⟩
  | waiting =>
    simp only [hst] at h ⊢
    exact ⟨T.inv_stable _ _ _ _ h.1, by rw [T.epoch_stable]; exact h.2.1, h.2.2⟩
  | done => trivial

theorem wm_stable (p : Pos) (s : State) (sh : SharedMem) (gl : GlobalMem) :
    T.wm p { s with shared := sh, global := gl } = T.wm p s := by
  unfold wm
  cases p.status <;> simp only [T.mu_stable]

theorem release_J (c : Config n) (h : ∃ E, ∀ w, T.WJ E (c.pos w) (c.block.view w)) :
    T.J c.release ∧ T.M c.release = T.M c := by
  obtain ⟨E, hE⟩ := h
  by_cases hb : c.atBarrier = true
  · obtain ⟨⟨w0, hw0⟩, hnr, _⟩ := (atBarrier_iff c).1 hb
    have hpos := release_pos_of c hb
    have hblk := release_block c
    have key : ∀ w, T.WJ (E + 1) (c.release.pos w) (c.block.view w) ∧
        T.wm (c.release.pos w) (c.block.view w) = T.wm (c.pos w) (c.block.view w) := by
      intro w
      rw [hpos w]
      cases hst : (c.pos w).status with
      | running => exact absurd hst (hnr w)
      | waiting =>
        have h := hE w
        simp only [WJ, hst] at h
        obtain ⟨hinv, hep, i, hk, hc⟩ := h
        rcases T.step _ _ hinv with ⟨_,hn⟩|⟨p,s',hstep,hm⟩
        · rw [warpStep_sync hk hc] at hn; cases hn
        rw [warpStep_sync hk hc] at hstep
        injection hstep with hstep
        injection hstep with hp hs
        subst hp
        simp only at hm
        refine ⟨?_, ?_⟩
        · simp only [WJ, ite_true]
          exact ⟨hm.1, by rw [hm.2.1, hep]⟩
        · simp only [wm, ite_true, hst]
      | done => simp [WJ, wm, hst]
    refine ⟨⟨⟨E + 1, fun w => by rw [hblk]; exact (key w).1⟩,
      Or.inl ⟨w0, by rw [hpos w0]; simp [hw0]⟩⟩, ?_⟩
    unfold M; rw [hblk]; congr 1
    apply List.map_congr_left; intro w _; exact (key w).2
  · have hb' : c.atBarrier = false := by simpa using hb
    rw [release_of_not c hb']
    refine ⟨⟨⟨E, hE⟩, ?_⟩, rfl⟩
    by_cases hr : ∃ w, (c.pos w).status = Status.running
    · exact Or.inl hr
    · by_cases hw : ∃ w, (c.pos w).status = Status.waiting
      · exfalso
        have hbt : c.atBarrier = true := by
          refine (atBarrier_iff c).2 ⟨hw, fun w h => hr ⟨w, h⟩, ?_⟩
          intro v w hv hw'
          have h1 := hE v; have h2 := hE w
          simp only [WJ, hv] at h1; simp only [WJ, hw'] at h2
          exact T.align _ _ _ _ h1.1 h2.1 rfl h1.2.2 h2.2.2 (h1.2.1.trans h2.2.1.symm)
        rw [hbt] at hb'; cases hb'
      · right; intro w
        cases hst : (c.pos w).status with
        | running => exact absurd ⟨w, hst⟩ hr
        | waiting => exact absurd ⟨w, hst⟩ hw
        | done => rfl

theorem step_J (c : Config n) (hJ : T.J c) (w : Fin n) :
    ((c.pos w).status = .running ∧ (c.pos w).pc = 13 ∧ stepWarp ar K w c = none) ∨
    ∃ c', stepWarp ar K w c = some c' ∧ T.J c'.release ∧ T.M c'.release ≤ T.M c ∧
      ((c.pos w).status = Status.running → T.M c'.release < T.M c) := by
  obtain ⟨⟨E, hE⟩, _⟩ := hJ
  by_cases hr : (c.pos w).status = Status.running
  · have hw := hE w
    simp only [WJ, hr] at hw
    rcases T.step _ _ hw.1 with ⟨ha,hn⟩|⟨p,s',hstep,hm⟩
    · exact .inl ⟨hr,ha,by rw [stepWarp_running _ _ hr,hn];rfl⟩
    right
    have hpar : s'.params = c.block.params := warpStep_params hstep
    refine ⟨c.setWarp w p s', by rw [stepWarp_running c w hr, hstep]; rfl, ?_⟩
    have hself : T.WJ E p s' ∧ T.wm p s' < T.wm (c.pos w) (c.block.view w) := by
      have e0 : T.wm (c.pos w) (c.block.view w) = T.mu (c.pos w).pc (c.block.view w) := by
        simp only [wm, hr]
      rw [e0]
      cases hst : p.status with
      | running =>
        simp only [hst] at hm
        simp only [WJ, wm, hst]
        exact ⟨⟨hm.1, hm.2.1.trans hw.2⟩, hm.2.2⟩
      | waiting =>
        simp only [hst] at hm
        obtain ⟨hpc, hs, hsy⟩ := warpStep_waiting hstep hst
        subst hs
        simp only [WJ, wm, hst, hpc]
        exact ⟨⟨hw.1, hw.2, hsy⟩, hm.2.2⟩
      | done =>
        simp only [hst] at hm
        simp only [WJ, wm, hst]
        exact ⟨trivial, hm⟩
    have hall : ∀ v, T.WJ E ((c.setWarp w p s').pos v) ((c.setWarp w p s').block.view v) ∧
        T.wm ((c.setWarp w p s').pos v) ((c.setWarp w p s').block.view v) ≤
          T.wm (c.pos v) (c.block.view v) := by
      intro v
      by_cases hv : v = w
      · subst hv
        rw [pos_setWarp_self, view_setWarp_self c v p s' hpar]
        exact ⟨hself.1, Nat.le_of_lt hself.2⟩
      · rw [pos_setWarp_ne c w v p s' hv, view_setWarp_ne c w v p s' hv]
        exact ⟨T.WJ_stable _ _ _ _ _ (hE v), Nat.le_of_eq (T.wm_stable _ _ _ _)⟩
    obtain ⟨hJ', hM⟩ := T.release_J (c.setWarp w p s') ⟨E, fun v => (hall v).1⟩
    have hlt : T.M (c.setWarp w p s') < T.M c := by
      unfold M
      apply sum_map_lt _ _ _ (fun v _ => (hall v).2) w (List.mem_finRange w)
      rw [pos_setWarp_self, view_setWarp_self c w p s' hpar]
      exact hself.2
    exact ⟨hJ', by rw [hM]; exact Nat.le_of_lt hlt, fun _ => by rw [hM]; exact hlt⟩
  · obtain ⟨hJ', hM⟩ := T.release_J c ⟨E, hE⟩
    right
    exact ⟨c, stepWarp_not_running c w hr, hJ', Nat.le_of_eq hM, fun h => absurd h hr⟩

theorem start_J (b : Block n) : T.J (Config.start b) := by
  refine ⟨⟨0, fun w => ?_⟩, ?_⟩
  · simp only [WJ, Config.start]
    exact ⟨T.init _, T.epoch_init _⟩
  · by_cases h : ∃ w : Fin n, ((Config.start b).pos w).status = Status.running
    · exact Or.inl h
    · right; intro w; exact absurd ⟨w, rfl⟩ h



theorem J_global (c : Config n) (gl : GlobalMem) (h : T.J c) : T.J (c.withGlobal gl) := by
  obtain ⟨⟨E, hE⟩, h2⟩ := h
  exact ⟨⟨E, fun w => T.WJ_stable E (c.pos w) (c.block.view w) c.block.shared gl (hE w)⟩, h2⟩

theorem M_global (c : Config n) (gl : GlobalMem) : T.M (c.withGlobal gl) = T.M c := by
  unfold M
  congr 1
  apply List.map_congr_left
  intro w _
  exact T.wm_stable (c.pos w) (c.block.view w) c.block.shared gl

def GJ (c : GridConfig gx gy gz n) : Prop := ∀ k, T.J (c.view k)

theorem gstep (c : GridConfig gx gy gz n) (h : T.GJ c) (k : BlockId gx gy gz) (w : Fin n) :
    (((c.view k).pos w).status = .running ∧ ((c.view k).pos w).pc = 13 ∧ stepWarp ar K w (c.view k) = none) ∨
    ∃ b, stepWarp ar K w (c.view k) = some b ∧ T.GJ (c.setBlock k b.release) ∧
      T.M ((c.setBlock k b.release).view k) ≤ T.M (c.view k) ∧
      ((c.pos k w).status = Status.running →
        T.M ((c.setBlock k b.release).view k) < T.M (c.view k)) := by
  rcases T.step_J (c.view k) (h k) w with hn|⟨b,hb,hJ,hle,hlt⟩
  · exact .inl hn
  right
  have hv := view_setBlock_self c k b.release (step_release_params hb)
  refine ⟨b, hb, fun j => ?_, by rw [hv]; exact hle, fun hr => by rw [hv]; exact hlt hr⟩
  by_cases hj : j = k
  · subst hj; rw [hv]; exact hJ
  · rw [view_setBlock_ne c k j _ hj]; exact T.J_global _ _ (h j)

end PCert
