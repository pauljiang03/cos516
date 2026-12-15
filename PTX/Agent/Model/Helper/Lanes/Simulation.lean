import Agent.Model.Helper.Lanes.Barriers
import Agent.Model.Helper.Graph.Async

/-!
The simulation between the lane model and the warp model: the relation `Tgt` between a lane
configuration and a warp configuration, the lane steps of one warp step (`ext0`), the lanes that
arrive at `ret` or `bar.sync` before their warp (`ahead_*`), and the warp to lane direction
(`simw`).
-/

namespace Model

variable {gx gy gz n : Nat} {arith : Arith} {kernel : List Instr}

theorem pos_ext {p q : Pos} (h1 : p.pc = q.pc) (h2 : p.status = q.status) : p = q := by
  cases p; cases q; simp_all

/-- new position for one warp -/
def setPosG (pos : BlockId gx gy gz → Fin n → Pos) (k : BlockId gx gy gz) (w : Fin n) (p : Pos) :
    BlockId gx gy gz → Fin n → Pos :=
  fun k' w' => if k' = k ∧ w' = w then p else pos k' w'

/-- relation between the positions `tp` of the lanes of a warp and the position `wp` of the warp:
all lanes are at the position of the warp, or the warp is at a `ret` or `bar.sync` that all lanes
execute, and some lanes (not all) have already done this step -/
def TgtW (kernel : List Instr) (tp : Fin 32 → Pos) (wp : Pos) (warp : WarpState) : Prop :=
  (∀ l, tp l = wp) ∨
  (wp.status = Status.running ∧ ∃ instr st,
    kernel[wp.pc]? = some instr ∧
    ((instr.control warp = some Control.stop ∧ st = Status.done) ∨
     (instr.control warp = some Control.sync ∧ st = Status.waiting)) ∧
    (∀ l, tp l = wp ∨ tp l = { pc := wp.pc, status := st }) ∧
    ∃ l, tp l = wp)

/-- the lane configuration `t` is the image of the warp configuration `wc` -/
def Tgt (kernel : List Instr) (t : GLC gx gy gz n) (wc : GridConfig gx gy gz n) : Prop :=
  t.grid = wc.grid ∧ ∀ k w, TgtW kernel (t.pos k w) (wc.pos k w) (wc.grid.warp k w)

theorem TgtW.some_lane {tp : Fin 32 → Pos} {wp : Pos} {warp : WarpState}
    (h : TgtW kernel tp wp warp) : ∃ l, tp l = wp := by
  rcases h with h | ⟨_, _, _, _, _, _, h⟩
  · exact ⟨0, h 0⟩
  · exact h

theorem TgtW.running_lane {tp : Fin 32 → Pos} {wp : Pos} {warp : WarpState}
    (h : TgtW kernel tp wp warp) {l : Fin 32} (hl : (tp l).status = Status.running) :
    tp l = wp := by
  rcases h with h | ⟨_, _, st, _, hc, h, _⟩
  · exact h l
  · rcases h l with h1 | h1
    · exact h1
    · rw [h1] at hl
      rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hl

theorem TgtW.not_running {tp : Fin 32 → Pos} {wp : Pos} {warp : WarpState}
    (h : TgtW kernel tp wp warp) (hw : wp.status ≠ Status.running) (l : Fin 32) : tp l = wp := by
  rcases h with h | ⟨h, _⟩
  · exact h l
  · exact absurd h hw

/-! ### Steps of the warp model -/

theorem stepWarp_cases {c b : Config n} {w : Fin n} (hrun : (c.pos w).status = Status.running)
    (h : stepWarp arith kernel w c = some b) :
    ∃ instr ctl p, kernel[(c.pos w).pc]? = some instr ∧
      instr.control (c.block.warp w) = some ctl ∧ ctlPos kernel (c.pos w).pc ctl = some p ∧
      b = c.setWarp w p (step arith instr (c.block.view w)) := by
  rw [stepWarp_running _ _ _ _ hrun] at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨instr, ctl, hk, hc, hp, h2⟩ := warpStep_some hr
  exact ⟨instr, ctl, r.1, hk, hc, hp, by rw [h2]⟩

theorem setBlock_setWarp (wc : GridConfig gx gy gz n) (k : BlockId gx gy gz) (w : Fin n) (p : Pos)
    (s : State) :
    wc.setBlock k ((wc.view k).setWarp w p s) =
      { grid := gput wc.grid k w s, pos := setPosG wc.pos k w p } := by
  apply gc_ext
  · rfl
  · funext k' w'
    simp only [GridConfig.setBlock, Config.setWarp, GridConfig.view, setPosG]
    by_cases hk : k' = k
    · subst hk; simp
    · simp [hk]

/-- the status of the position of a warp after a control -/
theorem ctlPos_end {pc : Nat} {ctl : Control} {p : Pos} (hp : ctlPos kernel pc ctl = some p)
    (hpn : p.status ≠ Status.running) :
    ∃ st, ((ctl = Control.stop ∧ st = Status.done) ∨ (ctl = Control.sync ∧ st = Status.waiting)) ∧
      p = { pc := pc, status := st } := by
  cases ctl with
  | next => simp only [ctlPos, Option.some.injEq] at hp; subst hp; exact absurd rfl hpn
  | jump t =>
    simp only [ctlPos] at hp
    obtain ⟨pc', _, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact absurd rfl hpn
  | stop =>
    simp only [ctlPos, Option.some.injEq] at hp; subst hp
    exact ⟨Status.done, Or.inl ⟨rfl, rfl⟩, rfl⟩
  | sync =>
    simp only [ctlPos, Option.some.injEq] at hp; subst hp
    exact ⟨Status.waiting, Or.inr ⟨rfl, rfl⟩, rfl⟩

/-! ### The lane steps of one warp step that goes on -/

theorem tgt_after {t : GLC gx gy gz n} {wc : GridConfig gx gy gz n} (hT : Tgt kernel t wc)
    (k : BlockId gx gy gz) (w : Fin n) (p : Pos) (S : State) :
    Tgt kernel { grid := gput t.grid k w S, pos := setPosW t.pos k w p }
      { grid := gput wc.grid k w S, pos := setPosG wc.pos k w p } := by
  refine ⟨by rw [hT.1], fun k' w' => ?_⟩
  by_cases hkw : k' = k ∧ w' = w
  · left
    intro l
    simp [setPosW, setPosG, hkw]
  · have e1 : setPosW t.pos k w p k' w' = t.pos k' w' := by
      funext l; simp [setPosW, hkw]
    have e2 : setPosG wc.pos k w p k' w' = wc.pos k' w' := by simp [setPosG, hkw]
    have e3 : (gput wc.grid k w S).warp k' w' = wc.grid.warp k' w' := by
      rw [gput_warp]; simp [hkw]
    show TgtW kernel (setPosW t.pos k w p k' w') (setPosG wc.pos k w p k' w')
      ((gput wc.grid k w S).warp k' w')
    rw [e1, e2, e3]
    exact hT.2 k' w'

/-- the configuration after the lanes of `act` have done the step of the warp -/
def chainState (arith : Arith) (t : GLC gx gy gz n) (k : BlockId gx gy gz) (w : Fin n)
    (instr : Instr) (p : Pos) (act : Fin 32 → Bool) : GLC gx gy gz n where
  grid := gput t.grid k w (stepActive arith act instr (gget t.grid k w))
  pos := fun k' w' l' => if k' = k ∧ w' = w ∧ act l' = true then p else t.pos k' w' l'

/-- the step of lane `x` in the warp step of `instr` from `t`, with its data -/
def wstep (arith : Arith) (t : GLC gx gy gz n) (k : BlockId gx gy gz) (w : Fin n) (instr : Instr)
    (coll : Bool) (x : Fin 32) : PStep gx gy gz n where
  k := k
  w := w
  l := x
  coll := coll
  ev := fun x => evAt arith instr t.grid k w x
  asB := fun x => t.grid.async k w x
  asA := fun x => (step arith instr (gget t.grid k w)).async x
  wS := fun a => coll = false ∧ goL instr (t.grid.warp k w x) = true ∧
    WrS arith instr.core (gget t.grid k w) x a
  vS := (S1 arith x instr
    (stepActive arith (fun y => decide (y < x)) instr (gget t.grid k w))).shared
  wG := fun a => coll = false ∧ goL instr (t.grid.warp k w x) = true ∧
    WrG arith instr.core (gget t.grid k w) x a
  vG := (S1 arith x instr
    (stepActive arith (fun y => decide (y < x)) instr (gget t.grid k w))).global

/-- the async state of a lane after its step is its async state after the step of the warp -/
theorem async_chain (arith : Arith) (instr : Instr) (hnc : instr.core.collective = false)
    (act : Fin 32 → Bool) (j : Fin 32) (hj : ∀ y, act y = true → y < j) (s : State) :
    (S1 arith j instr (stepActive arith act instr s)).async j = (step arith instr s).async j := by
  rw [← step_split arith instr hnc act j hj]
  unfold step
  rw [async_step, async_step, lanes_eq, lanes_eq]
  simp

def Race2 (arith : Arith) (kernel : List Instr) {n : Nat} (w : Fin n) (c : Config n) : Prop :=
  ∀ f g, f ∈ warpEvents arith kernel w c → g ∈ warpEvents arith kernel w c →
    f.lane ≠ g.lane → f.conflict g → f.sameValWrite g

theorem race2_of_step {c b : Config n} {w : Fin n} {log : List (Event n)}
    (h : ¬ raceStep arith kernel w c b log) : Race2 arith kernel w c :=
  fun f g hf hg hne hcf => Classical.byContradiction fun hno =>
    h (Or.inr (Or.inl ⟨f, g, hf, hg, hne, hcf, hno⟩))

theorem active_accesses (arith : Arith) (instr : Instr) (hnc : instr.core.collective = false)
    (s : State) (act : Fin 32 → Bool) (j : Fin 32) (hj : act j = false)
    (hr : ∀ x y a b, x ≠ y → goL instr (s.warp x) = true → goL instr (s.warp y) = true →
      a ∈ instr.core.accesses arith s x → b ∈ instr.core.accesses arith s y →
      a.write = false → b.kind = .store → ¬ a.range.overlap b.range)
    (hgo : goL instr (s.warp j) = true) :
    instr.core.accesses arith (stepActive arith act instr s) j = instr.core.accesses arith s j := by
  have hi := stepActive_inactive arith instr act s j hj
  obtain ⟨_, hs, hg⟩ := core_step arith (instr.lanes s.warp act) instr.core (core_plain instr)
    s s (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) rfl (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  symm
  apply accesses_congr _ _ _ _ _ hi.1.symm hi.2.symm (by simp [hnc])
  · rintro a ⟨u, hu, hru, hU⟩
    rw [stepActive_unguard]
    apply Eq.symm
    refine ((hs a).2 ?_).1
    rintro ⟨x, hx, v, hv, hwv, hV⟩
    rw [lanes_eq, Bool.and_eq_true] at hx
    exact hr j x u v (by intro e; subst x; simp [hj] at hx) hgo hx.2 hu hv hru hwv (Or.inl ⟨a, hU, hV⟩)
  · rintro a ⟨u, hu, hru, hU⟩
    rw [stepActive_unguard]
    apply Eq.symm
    refine ((hg a).2 ?_).1
    rintro ⟨x, hx, v, hv, hwv, hV⟩
    rw [lanes_eq, Bool.and_eq_true] at hx
    exact hr j x u v (by intro e; subst x; simp [hj] at hx) hgo hx.2 hu hv hru hwv (Or.inr ⟨a, hU, hV⟩)

/-- the lanes of a warp do the step of the warp one after the other, in the order of the lanes -/
theorem chain (log : BlockId gx gy gz → List (Event n)) (t : GLC gx gy gz n)
    (k : BlockId gx gy gz) (w : Fin n) (instr : Instr) (p : Pos) (pc : Nat)
    (hnc : instr.core.collective = false)
    (hpos : ∀ x, (t.pos k w x).status = Status.running ∧ (t.pos k w x).pc = pc)
    (hins : kernel[pc]? = some instr)
    (hnp : ∀ j, npos kernel instr.core pc (goL instr (t.grid.warp k w j)) = some p)
    (hpr : p.status = Status.running)
    (hr : ∀ x y a b, x ≠ y → goL instr (t.grid.warp k w x) = true → goL instr (t.grid.warp k w y) = true →
      a ∈ instr.core.accesses arith (gget t.grid k w) x → b ∈ instr.core.accesses arith (gget t.grid k w) y →
      a.write = false → b.kind = .store → ¬ a.range.overlap b.range)
    (hlog : ∀ j acc, goL instr (t.grid.warp k w j) = true →
      acc ∈ instr.core.accesses arith (gget t.grid k w) j →
      ({ warp := w, lane := j, access := acc, closed := false } : Event n) ∈ log k) :
    ∀ (ls : List (Fin 32)) (act : Fin 32 → Bool), ls.Pairwise (fun a b => a < b) →
      (∀ y, act y = true → ∀ x, x ∈ ls → y < x) → (∀ y, act y = true ∨ y ∈ ls) →
      Catch arith kernel log (ls.map fun x => wstep arith t k w instr false x)
        (chainState arith t k w instr p act)
        (chainState arith t k w instr p (fun y => act y || decide (y ∈ ls))) := by
  intro ls
  induction ls with
  | nil =>
    intro act _ _ _
    have : (fun y => act y || decide (y ∈ ([] : List (Fin 32)))) = act := by funext y; simp
    rw [this]
    exact Catch.nil _
  | cons j ls ih =>
    intro act hpw hact hcov
    obtain ⟨hjl, hpw'⟩ := List.pairwise_cons.1 hpw
    have hj : ∀ y, act y = true → y < j := fun y hy => hact y hy j (by simp)
    have hactj : act j = false := act_j_false hj
    have hae : act = fun y => decide (y < j) := by
      funext y
      cases hay : act y
      · rcases hcov y with h | h
        · rw [hay] at h; cases h
        · symm
          apply decide_eq_false
          rcases List.mem_cons.1 h with h | h
          · rw [h]; exact Nat.lt_irrefl _
          · exact fun h' => Nat.lt_asymm h' (hjl y h)
      · symm
        exact decide_eq_true (hj y hay)
    have hsAp : (stepActive arith act instr (gget t.grid k w)).params = t.grid.params :=
      stepActive_params arith instr act _
    have hgg : gget (gput t.grid k w (stepActive arith act instr (gget t.grid k w))) k w =
        stepActive arith act instr (gget t.grid k w) := gget_gput _ _ _ _ hsAp
    have hin := stepActive_inactive arith instr act (gget t.grid k w) j hactj
    have hwj : (chainState arith t k w instr p act).grid.warp k w j = t.grid.warp k w j := by
      show (gput _ _ _ _).warp k w j = _
      rw [gput_warp]
      simp only [and_self, ↓reduceIte]
      exact hin.1
    have hpj : (chainState arith t k w instr p act).pos k w j = t.pos k w j := by
      simp [chainState, hactj]
    have heq : goL instr (t.grid.warp k w j) = true →
        instr.core.accesses arith (gget (chainState arith t k w instr p act).grid k w) j =
        instr.core.accesses arith (gget t.grid k w) j := by
      show _ → instr.core.accesses arith (gget (gput _ _ _ _) k w) j = _
      rw [hgg]
      exact active_accesses arith instr hnc (gget t.grid k w) act j hactj hr
    have hok := stepOK_single (arith := arith) (kernel := kernel) (log := log)
      (chainState arith t k w instr p act) k w j instr p
      (by rw [hpj]; exact (hpos j).1) (by rw [hpj, (hpos j).2]; exact hins) hnc
      (by rw [hpj, (hpos j).2, hwj]; exact hnp j) hpr
      (by
        intro hgo acc hacc
        rw [hwj] at hgo
        rw [heq hgo] at hacc
        exact hlog j acc hgo hacc)
      (fun x => evAt arith instr t.grid k w x) (fun x => t.grid.async k w x)
      (fun x => (step arith instr (gget t.grid k w)).async x)
      (by
        show evAt arith instr t.grid k w j = evAt arith instr (chainState arith t k w instr p act).grid k w j
        unfold evAt
        rw [hwj]
        split
        · next hgo => exact (heq hgo).symm
        · rfl)
      (by
        show t.grid.async k w j = (gput _ _ _ _).async k w j
        rw [gput_async]
        simp only [and_self, ↓reduceIte]
        exact hin.2.symm)
      (by
        show (step arith instr (gget t.grid k w)).async j =
          (S1 arith j instr (gget (chainState arith t k w instr p act).grid k w)).async j
        have : gget (chainState arith t k w instr p act).grid k w =
            stepActive arith act instr (gget t.grid k w) := hgg
        rw [this]
        exact (async_chain arith instr hnc act j hj _).symm)
      (wstep arith t k w instr false j).wS (wstep arith t k w instr false j).vS
      (wstep arith t k w instr false j).wG (wstep arith t k w instr false j).vG
      (by
        intro a
        rw [hwj]
        by_cases hg : goL instr (t.grid.warp k w j) = true
        · unfold WrS
          rw [heq hg]
          exact ⟨fun hh => ⟨rfl, hh⟩, fun hh => hh.2⟩
        · simp [wstep, hg])
      (by
        have e : gget (chainState arith t k w instr p act).grid k w =
            stepActive arith act instr (gget t.grid k w) := hgg
        rw [e, hae]
        rfl)
      (by
        intro a
        rw [hwj]
        by_cases hg : goL instr (t.grid.warp k w j) = true
        · unfold WrG
          rw [heq hg]
          exact ⟨fun hh => ⟨rfl, hh⟩, fun hh => hh.2⟩
        · simp [wstep, hg])
      (by
        have e : gget (chainState arith t k w instr p act).grid k w =
            stepActive arith act instr (gget t.grid k w) := hgg
        rw [e, hae]
        rfl)
    have hnext : (GridLaneConfig.mk (gput (chainState arith t k w instr p act).grid k w
          (S1 arith j instr (gget (chainState arith t k w instr p act).grid k w)))
          (setPos1 (chainState arith t k w instr p act).pos k w j p) : GLC gx gy gz n) =
        chainState arith t k w instr p (fun y => act y || decide (y = j)) := by
      apply glc_ext
      · show gput (gput t.grid k w (stepActive arith act instr (gget t.grid k w))) k w
            (S1 arith j instr
              (gget (gput t.grid k w (stepActive arith act instr (gget t.grid k w))) k w)) =
          gput t.grid k w
            (stepActive arith (fun y => act y || decide (y = j)) instr (gget t.grid k w))
        rw [hgg, gput_gput, step_split arith instr hnc act j hj]
      · funext k' w' l'
        simp only [setPos1, chainState]
        by_cases hk : k' = k <;> by_cases hw : w' = w <;> by_cases hl : l' = j <;>
          by_cases hal : act l' = true <;> simp [hk, hw, hl, hal]
    rw [hnext] at hok
    have ih' := ih (fun y => act y || decide (y = j)) hpw' (by
      intro y hy x hx
      rcases Bool.or_eq_true_iff.1 hy with h1 | h1
      · exact hact y h1 x (by simp [hx])
      · have : y = j := by simpa using h1
        rw [this]; exact hjl x hx) (by
      intro y
      rcases hcov y with h | h
      · exact Or.inl (by simp [h])
      · rcases List.mem_cons.1 h with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr h)
    have e : (fun y => (act y || decide (y = j)) || decide (y ∈ ls)) =
        (fun y => act y || decide (y ∈ j :: ls)) := by
      funext y; simp [Bool.or_assoc]
    rw [e] at ih'
    exact Catch.cons hok ih'

/-- the lane steps of one warp step, when the warp runs after the step -/
theorem ext0 (log : BlockId gx gy gz → List (Event n)) {t : GLC gx gy gz n}
    {wc : GridConfig gx gy gz n} (hT : Tgt kernel t wc) (k : BlockId gx gy gz) (w : Fin n)
    (instr : Instr) (ctl : Control) (p : Pos)
    (hrw : (wc.pos k w).status = Status.running)
    (hins : kernel[(wc.pos k w).pc]? = some instr)
    (hctl : instr.control (wc.grid.warp k w) = some ctl)
    (hp : ctlPos kernel (wc.pos k w).pc ctl = some p) (hpr : p.status = Status.running)
    (hr2 : Race2 arith kernel w (wc.view k))
    (hev : ∀ e, e ∈ warpEvents arith kernel w (wc.view k) → e ∈ log k) :
    ∃ steps t', Catch arith kernel log steps t t' ∧
      Tgt kernel t' { grid := gput wc.grid k w (step arith instr (gget wc.grid k w)),
                      pos := setPosG wc.pos k w p } ∧
      (∀ l, ∃ y, y ∈ steps ∧ y.dom k w l) ∧ (∀ y, y ∈ steps → y.k = k) ∧
      (∀ y, y ∈ steps → ∃ x, y = wstep arith t k w instr instr.core.collective x) ∧
      steps.Pairwise (fun y1 y2 => ∀ x, ¬ (y1.dom k w x ∧ y2.dom k w x)) := by
  have hall : ∀ x, t.pos k w x = wc.pos k w := by
    intro x
    rcases hT.2 k w with h | ⟨_, instr', st, hi', hcs, _, _⟩
    · exact h x
    · rw [hins] at hi'
      cases hi'
      exfalso
      rcases hcs with ⟨hc', _⟩ | ⟨hc', _⟩
      · rw [hctl] at hc'; cases hc'
        simp only [ctlPos, Option.some.injEq] at hp; subst hp; cases hpr
      · rw [hctl] at hc'; cases hc'
        simp only [ctlPos, Option.some.injEq] at hp; subst hp; cases hpr
  have hgrid : t.grid = wc.grid := hT.1
  have hmem : ∀ j acc, goL instr (t.grid.warp k w j) = true →
      acc ∈ instr.core.accesses arith (gget t.grid k w) j →
      (⟨w, j, acc, false⟩ : Event n) ∈ warpEvents arith kernel w (wc.view k) := by
    intro j acc hgo hacc
    rw [hgrid] at hgo hacc
    exact (mem_warpEvents _ _ _ _ _).2 ⟨hrw, instr, hins, j, (lanes_all _ _ _).trans hgo, acc, hacc, rfl⟩
  have hlogE : ∀ j acc, goL instr (t.grid.warp k w j) = true →
      acc ∈ instr.core.accesses arith (gget t.grid k w) j →
      ({ warp := w, lane := j, access := acc, closed := false } : Event n) ∈ log k := by
    exact fun j a hg ha => hev _ (hmem j a hg ha)
  have hTa := tgt_after hT k w p (step arith instr (gget t.grid k w))
  rw [show gput wc.grid k w (step arith instr (gget t.grid k w)) =
    gput wc.grid k w (step arith instr (gget wc.grid k w)) by rw [hgrid]] at hTa
  cases hcl : instr.core.collective
  · -- 32 lane steps
    have hnp : ∀ j, npos kernel instr.core (wc.pos k w).pc (goL instr (t.grid.warp k w j)) =
        some p := by
      intro j
      rw [hgrid, npos_of_control kernel instr hcl (wc.grid.warp k w) _ ctl hctl j]
      exact hp
    have hch := chain (arith := arith) (kernel := kernel) log t k w instr p (wc.pos k w).pc hcl
      (fun x => by rw [hall x]; exact ⟨hrw, rfl⟩) hins hnp hpr (by
        intro x y a b hxy hx hy ha hb hra hwb hov
        have hw := store_write (acc := a) (hr2 _ _ (hmem x a hx ha) (hmem y b hy hb) hxy
          ⟨hov, Or.inr (store_write hwb)⟩).1
        exact Bool.noConfusion (hra.symm.trans hw)) hlogE (List.finRange 32)
      (fun _ => false) (List.pairwise_lt_finRange 32) (by intro y hy; cases hy)
      (fun y => Or.inr (List.mem_finRange y))
    have e0 : chainState arith t k w instr p (fun _ => false) = t := by
      apply glc_ext
      · show gput t.grid k w (stepActive arith (fun _ => false) instr (gget t.grid k w)) = t.grid
        rw [stepActive_none, gput_gget]
      · funext k' w' l'
        simp [chainState]
    have e1 : chainState arith t k w instr p
          (fun y => false || decide (y ∈ List.finRange 32)) =
        { grid := gput t.grid k w (step arith instr (gget t.grid k w)),
          pos := setPosW t.pos k w p } := by
      have ea : (fun y : Fin 32 => false || decide (y ∈ List.finRange 32)) = fun _ => true := by
        funext y; simp [List.mem_finRange]
      rw [ea]
      apply glc_ext
      · rfl
      · funext k' w' l'
        simp [chainState, setPosW]
    rw [e0, e1] at hch
    refine ⟨_, _, hch, hTa, fun l => ?_, fun y hy => ?_, fun y hy => ?_, ?_⟩
    · exact ⟨wstep arith t k w instr false l,
        List.mem_map.2 ⟨l, List.mem_finRange l, rfl⟩, ⟨rfl, rfl, Or.inl rfl⟩⟩
    · obtain ⟨x, _, rfl⟩ := List.mem_map.1 hy
      rfl
    · obtain ⟨x, _, rfl⟩ := List.mem_map.1 hy
      exact ⟨x, rfl⟩
    · rw [List.pairwise_map]
      refine (List.nodup_finRange 32).imp ?_
      intro a b hab x hh
      obtain ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩ := hh
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · exact hab (h1.symm.trans h2)
        · cases h2
      · cases h1
  · -- one step of all lanes
    have hctl' : instr.control (t.grid.warp k w) = some ctl := by rw [hgrid]; exact hctl
    have hnext := control_coll instr _ ctl hctl hcl
    subst hnext
    simp only [ctlPos, Option.some.injEq] at hp
    have hok := stepOK_coll (arith := arith) (kernel := kernel) (log := log) t k w 0 instr
      Control.next (by rw [hall 0]; exact hrw) (by rw [hall 0]; exact hins) hcl
      (fun x => by rw [hall x, hall 0]) hctl' hlogE
      (fun x => evAt arith instr t.grid k w x) (fun x => t.grid.async k w x)
      (fun x => (step arith instr (gget t.grid k w)).async x)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (wstep arith t k w instr true 0).wS (wstep arith t k w instr true 0).vS
      (wstep arith t k w instr true 0).wG (wstep arith t k w instr true 0).vG
      (fun a hh => by cases hh.1) (fun a hh => by cases hh.1)
    rw [hall 0, hp] at hok
    refine ⟨[wstep arith t k w instr true 0], _, Catch.cons hok (Catch.nil _), hTa,
      fun l => ?_, fun y hy => ?_, fun y hy => ?_, List.pairwise_singleton _ _⟩
    · exact ⟨wstep arith t k w instr true 0, by simp, ⟨rfl, rfl, Or.inr rfl⟩⟩
    · simp only [List.mem_singleton] at hy
      rw [hy]
      rfl
    · simp only [List.mem_singleton] at hy
      exact ⟨0, hy⟩

/-! ### A lane arrives at `ret` or `bar.sync` -/

/-- the step of a lane at a `ret` or `bar.sync` that the warp executes -/
theorem ahead_raw {wc : GridConfig gx gy gz n} (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32)
    (instr : Instr) (ctl : Control) (p : Pos)
    (hrw : (wc.pos k w).status = Status.running)
    (hins : kernel[(wc.pos k w).pc]? = some instr)
    (hctl : instr.control (wc.grid.warp k w) = some ctl)
    (hp : ctlPos kernel (wc.pos k w).pc ctl = some p) (hpn : p.status ≠ Status.running)
    (h : GLC gx gy gz n) (hpos : h.pos k w l = wc.pos k w)
    (hwarp : h.grid.warp k w l = wc.grid.warp k w l) :
    isCtl instr.core = true ∧
    rawStep arith kernel k w l h = some { grid := h.grid, pos := setPos1 h.pos k w l p } := by
  have hct : isCtl instr.core = true := by
    rcases control_ctl instr _ ctl hctl with h1 | h1
    · subst h1
      simp only [ctlPos, Option.some.injEq] at hp; subst hp
      exact absurd rfl hpn
    · exact h1
  refine ⟨hct, ?_⟩
  have hnc := ctl_not_coll hct
  rw [rawStep_single arith kernel h k w l instr (by rw [hpos]; exact hrw)
    (by rw [hpos]; exact hins) hnc, hpos, hwarp,
    npos_of_control kernel instr hnc (wc.grid.warp k w) _ ctl hctl l, hp]
  simp only [Option.map_some, Option.some.injEq]
  apply glc_ext
  · show gput h.grid k w (S1 arith l instr (gget h.grid k w)) = h.grid
    rw [show S1 arith l instr (gget h.grid k w) = gget h.grid k w from step_ctl arith instr hct _ _,
      gput_gget]
  · rfl

/-- the positions of the lanes of a warp at a `ret` or `bar.sync` -/
theorem tgt_posw {t : GLC gx gy gz n} {wc : GridConfig gx gy gz n} (hT : Tgt kernel t wc)
    (k : BlockId gx gy gz) (w : Fin n) (instr : Instr) (ctl : Control) (st : Status)
    (hins : kernel[(wc.pos k w).pc]? = some instr)
    (hctl : instr.control (wc.grid.warp k w) = some ctl)
    (hst : (ctl = Control.stop ∧ st = Status.done) ∨ (ctl = Control.sync ∧ st = Status.waiting))
    (x : Fin 32) :
    t.pos k w x = wc.pos k w ∨ t.pos k w x = { pc := (wc.pos k w).pc, status := st } := by
  rcases hT.2 k w with h | ⟨_, instr', st', hi', hcs, h, _⟩
  · exact Or.inl (h x)
  · rw [hins] at hi'
    cases hi'
    have : st' = st := by
      rcases hcs with ⟨hc', rfl⟩ | ⟨hc', rfl⟩ <;> rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | rfl | (rw [hctl] at hc'; cases hc')
    subst this
    exact h x

/-- a lane arrives, and another lane of the warp has not arrived: the warp configuration does not
change -/
theorem ahead_more {t : GLC gx gy gz n} {wc : GridConfig gx gy gz n} (hT : Tgt kernel t wc)
    (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32) (instr : Instr) (ctl : Control) (p : Pos)
    (hrw : (wc.pos k w).status = Status.running)
    (hins : kernel[(wc.pos k w).pc]? = some instr)
    (hctl : instr.control (wc.grid.warp k w) = some ctl)
    (hp : ctlPos kernel (wc.pos k w).pc ctl = some p) (hpn : p.status ≠ Status.running)
    (hex : ∃ l', l' ≠ l ∧ t.pos k w l' = wc.pos k w) :
    Tgt kernel { grid := t.grid, pos := setPos1 t.pos k w l p } wc := by
  obtain ⟨st, hst, hpe⟩ := ctlPos_end hp hpn
  refine ⟨hT.1, fun k' w' => ?_⟩
  show TgtW kernel (setPos1 t.pos k w l p k' w') (wc.pos k' w') (wc.grid.warp k' w')
  by_cases hkw : k' = k ∧ w' = w
  · obtain ⟨rfl, rfl⟩ := hkw
    right
    refine ⟨hrw, instr, st, hins, ?_, fun x => ?_, ?_⟩
    · rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hctl, rfl⟩
      · exact Or.inr ⟨hctl, rfl⟩
    · by_cases hx : x = l
      · right; simp [setPos1, hx, hpe]
      · have : setPos1 t.pos k' w' l p k' w' x = t.pos k' w' x := by simp [setPos1, hx]
        rw [this]
        exact tgt_posw hT k' w' instr ctl st hins hctl hst x
    · obtain ⟨l', hne, hl'⟩ := hex
      exact ⟨l', by simp [setPos1, hne, hl']⟩
  · have e1 : setPos1 t.pos k w l p k' w' = t.pos k' w' := by
      funext x
      have : ¬ (k' = k ∧ w' = w ∧ x = l) := fun hh => hkw ⟨hh.1, hh.2.1⟩
      simp [setPos1, this]
    rw [e1]
    exact hT.2 k' w'

/-- the last lane of the warp arrives: the warp does its step, and the barrier of the lane model
opens if and only if the barrier of the warp model opens -/
theorem ahead_last {t : GLC gx gy gz n} {wc : GridConfig gx gy gz n} (hT : Tgt kernel t wc)
    (k : BlockId gx gy gz) (w : Fin n) (l : Fin 32) (instr : Instr) (ctl : Control) (p : Pos)
    (hins : kernel[(wc.pos k w).pc]? = some instr)
    (hctl : instr.control (wc.grid.warp k w) = some ctl)
    (hp : ctlPos kernel (wc.pos k w).pc ctl = some p) (hpn : p.status ≠ Status.running)
    (hct : isCtl instr.core = true)
    (hlast : ∀ l', l' ≠ l → t.pos k w l' ≠ wc.pos k w) :
    ((({ grid := t.grid, pos := setPos1 t.pos k w l p } : GLC gx gy gz n).view k).atBarrier =
      ((wc.view k).setWarp w p (step arith instr (gget wc.grid k w))).atBarrier) ∧
    Tgt kernel (relK k { grid := t.grid, pos := setPos1 t.pos k w l p })
      (wc.setBlock k ((wc.view k).setWarp w p (step arith instr (gget wc.grid k w))).release) := by
  obtain ⟨st, hst, hpe⟩ := ctlPos_end hp hpn
  have hstep : step arith instr (gget wc.grid k w) = gget wc.grid k w := step_ctl arith instr hct _ _
  rw [hstep]
  generalize hb : (wc.view k).setWarp w p (gget wc.grid k w) = b
  generalize ht1 : ({ grid := t.grid, pos := setPos1 t.pos k w l p } : GLC gx gy gz n) = t1
  have hbpos : ∀ v, b.pos v = if v = w then p else wc.pos k v := by
    intro v; rw [← hb]; rfl
  have hbblock : b.block = (wc.view k).block.update w (gget wc.grid k w) := by rw [← hb]; rfl
  have ht1g : t1.grid = t.grid := by rw [← ht1]
  have ht1p : ∀ k' w' x, t1.pos k' w' x = setPos1 t.pos k w l p k' w' x := by
    intro k' w' x; rw [← ht1]
  have hallw : ∀ x, t1.pos k w x = p := by
    intro x
    rw [ht1p]
    by_cases hx : x = l
    · simp [setPos1, hx]
    · have : setPos1 t.pos k w l p k w x = t.pos k w x := by simp [setPos1, hx]
      rw [this]
      rcases tgt_posw hT k w instr ctl st hins hctl hst x with h1 | h1
      · exact absurd h1 (hlast x hx)
      · rw [h1, hpe]
  have hother : ∀ k' w' x, ¬ (k' = k ∧ w' = w) → t1.pos k' w' x = t.pos k' w' x := by
    intro k' w' x hkw
    rw [ht1p]
    have : ¬ (k' = k ∧ w' = w ∧ x = l) := fun hh => hkw ⟨hh.1, hh.2.1⟩
    simp [setPos1, this]
  have hgridR : ∀ b' : Config n, b'.block = b.block → (wc.setBlock k b').grid = wc.grid := by
    intro b' hb'
    show wc.grid.update k b'.block = wc.grid
    rw [hb', hbblock]
    exact gput_gget wc.grid k w
  have hposR : ∀ (b' : Config n) k' w', (wc.setBlock k b').pos k' w' =
      if k' = k then b'.pos w' else wc.pos k' w' := by
    intro b' k' w'
    simp only [GridConfig.setBlock]
    by_cases hk : k' = k <;> simp [hk]
  -- warps of other blocks
  have hblockne : ∀ (t' : GLC gx gy gz n) (b' : Config n), t'.grid = t.grid →
      b'.block = b.block → ∀ k' w', k' ≠ k → t'.pos k' w' = t.pos k' w' →
      TgtW kernel (t'.pos k' w') ((wc.setBlock k b').pos k' w')
        ((wc.setBlock k b').grid.warp k' w') := by
    intro t' b' _ hb' k' w' hk hpos
    rw [hposR, hgridR b' hb', hpos]
    simp only [hk, ↓reduceIte]
    exact hT.2 k' w'
  by_cases hex : ∃ w', (b.pos w').status = Status.running
  · obtain ⟨w', hw'⟩ := hex
    have hne : w' ≠ w := by
      intro e
      rw [e, hbpos] at hw'
      simp only [↓reduceIte] at hw'
      exact hpn hw'
    have hbw' : b.pos w' = wc.pos k w' := by rw [hbpos]; simp [hne]
    have hbf : b.atBarrier = false := atBarrier_running hw'
    obtain ⟨x, hx⟩ := TgtW.some_lane (hT.2 k w')
    have ht1f : (t1.view k).atBarrier = false := by
      apply latBarrier_running (w := w') (l := x)
      show (t1.pos k w' x).status = _
      rw [hother k w' x (fun hh => hne hh.2), hx, ← hbw']
      exact hw'
    refine ⟨ht1f.trans hbf.symm, ?_⟩
    rw [relK_not ht1f, release_not hbf]
    refine ⟨by rw [ht1g, hgridR b rfl, hT.1], fun k' w'' => ?_⟩
    by_cases hk : k' = k
    · subst hk
      by_cases hw : w'' = w
      · subst hw
        left
        intro x
        rw [hallw, hposR, hbpos]
        simp
      · have e1 : t1.pos k' w'' = t.pos k' w'' := by
          funext x; exact hother k' w'' x (fun hh => hw hh.2)
        rw [hposR, hgridR b rfl, e1, hbpos]
        simp only [hw, ↓reduceIte]
        exact hT.2 k' w''
    · exact hblockne t1 b ht1g rfl k' w'' hk (by
        funext x; exact hother k' w'' x (fun hh => hk hh.1))
  · have hnr : ∀ w', (b.pos w').status ≠ Status.running := fun w' hw' => hex ⟨w', hw'⟩
    have himg : ∀ w' x, (t1.view k).pos w' x = b.pos w' := by
      intro w' x
      show t1.pos k w' x = b.pos w'
      by_cases hw : w' = w
      · subst hw
        rw [hallw, hbpos]; simp
      · rw [hother k w' x (fun hh => hw hh.2), hbpos]
        simp only [hw, ↓reduceIte]
        have := hnr w'
        rw [hbpos] at this
        simp only [hw, ↓reduceIte] at this
        exact TgtW.not_running (hT.2 k w') this x
    refine ⟨atBarrier_image (t1.view k) b himg, ?_⟩
    refine ⟨by rw [relK_grid, ht1g, hgridR _ (release_block b), hT.1], fun k' w'' => ?_⟩
    by_cases hk : k' = k
    · subst hk
      left
      intro x
      rw [relK_pos, hposR]
      simp only [↓reduceIte]
      exact release_image (t1.view k') b himg w'' x
    · have hp' : (relK k t1).pos k' w'' = t.pos k' w'' := by
        rw [relK_pos]
        simp only [hk, ↓reduceIte]
        funext x; exact hother k' w'' x (fun hh => hk hh.1)
      exact hblockne (relK k t1) b.release (by rw [relK_grid, ht1g]) (release_block b) k' w'' hk hp'

end Model
