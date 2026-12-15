import Agent.Model.Helper.Lanes.Simulation
import Agent.Model.Helper.Common.Values

/-!
Lanes of one warp step that write the same bytes with the same values (`Event.sameValWrite`):
the lane steps of the warp step write the same values to common bytes (`wstep_valC`), and the
steps of a catch-up run keep this property when the trace does one more warp step (`valOK_ext`).
-/

namespace Model

variable {gx gy gz n : Nat} {arith : Arith} {kernel : List Instr}

/-- the steps of two lanes of one warp step without race write the same values to common bytes -/
theorem wstep_valC {t : GLC gx gy gz n} {wc : GridConfig gx gy gz n} (hg : t.grid = wc.grid)
    (k : BlockId gx gy gz) (w : Fin n) (instr : Instr)
    (hrun : (wc.pos k w).status = Status.running)
    (hins : kernel[(wc.pos k w).pc]? = some instr)
    (hr2 : ∀ f g, f ∈ warpEvents arith kernel w (wc.view k) → g ∈ warpEvents arith kernel w (wc.view k) →
      f.lane ≠ g.lane → f.conflict g → f.sameValWrite g)
    (c1 c2 : Bool) (x y : Fin 32) (hxy : x ≠ y) :
    ValC (wstep arith t k w instr c1 x) (wstep arith t k w instr c2 y) := by
  have hm : ∀ x a, goL instr (t.grid.warp k w x) = true →
      a ∈ instr.core.accesses arith (gget t.grid k w) x →
      (⟨w, x, a, false⟩ : Event n) ∈ warpEvents arith kernel w (wc.view k) := by
    intro l a hg' ha
    rw [hg] at hg' ha
    exact (mem_warpEvents _ _ _ _ _).2 ⟨hrun, instr, hins, l, (lanes_all _ _ _).trans hg',a, ha, rfl⟩
  cases hc : instr.core.collective
  case true =>
    constructor
    · rintro _ a ⟨_, _, u, hu, hw, _⟩
      exact Bool.noConfusion ((coll_access hc hu).1.symm.trans (store_write hw))
    · rintro a ⟨_, _, u, hu, hw, _⟩
      exact Bool.noConfusion ((coll_access hc hu).1.symm.trans (store_write hw))

  have heq : ∀ l, goL instr (t.grid.warp k w l) = true →
      instr.core.accesses arith (stepActive arith (fun y => decide (y < l)) instr (gget t.grid k w)) l =
      instr.core.accesses arith (gget t.grid k w) l := by
    intro l hl
    refine active_accesses arith instr hc (gget t.grid k w) _ l (by simp) ?_ hl
    intro u v a b hne hu hv ha hb hwa hwb hov
    exact Bool.noConfusion (hwa.symm.trans (store_write (acc := a)
      (hr2 _ _ (hm u a hu ha) (hm v b hv hb) hne ⟨hov, Or.inr (store_write hwb)⟩).1))
  have hgo : ∀ l, goL instr (t.grid.warp k w l) = true →
      goL instr ((stepActive arith (fun y => decide (y < l)) instr (gget t.grid k w)).warp l) = true := by
    intro l hl
    rw [(stepActive_inactive _ _ _ _ l (by simp)).1]
    exact hl
  constructor
  · rintro _ a ⟨_, gx, wx⟩ ⟨_, gy, wy⟩
    obtain ⟨i, u, hu⟩ := last_exists (P := fun v => StoresS v a) wx
    obtain ⟨j, v, hv⟩ := last_exists (P := fun v => StoresS v a) wy
    have h := hr2 _ _ (hm x u gx (List.mem_of_getElem? hu.1)) (hm y v gy (List.mem_of_getElem? hv.1)) hxy
      ⟨Or.inl ⟨a, hu.2.1.2, hv.2.1.2⟩, Or.inl (store_write hu.2.1.1)⟩
    have hx := single_shared (arith := arith) (i := i) (u := u) (a := a) (hgo x gx) (by rw [heq x gx]; exact hu)
    have hy := single_shared (arith := arith) (i := j) (u := v) (a := a) (hgo y gy) (by rw [heq y gy]; exact hv)
    have er : u.range = v.range := h.2.2.1
    have ed : u.data = v.data := h.2.2.2
    rw [er, ed] at hx
    exact hx.trans hy.symm
  · rintro a ⟨_, gx, wx⟩ ⟨_, gy, wy⟩
    obtain ⟨i, u, hu⟩ := last_exists (P := fun v => StoresG v a) wx
    obtain ⟨j, v, hv⟩ := last_exists (P := fun v => StoresG v a) wy
    have h := hr2 _ _ (hm x u gx (List.mem_of_getElem? hu.1)) (hm y v gy (List.mem_of_getElem? hv.1)) hxy
      ⟨Or.inr ⟨a, hu.2.1.2, hv.2.1.2⟩, Or.inl (store_write hu.2.1.1)⟩
    have hx := single_global (arith := arith) (i := i) (u := u) (a := a) (hgo x gx) (by rw [heq x gx]; exact hu)
    have hy := single_global (arith := arith) (i := j) (u := v) (a := a) (hgo y gy) (by rw [heq y gy]; exact hv)
    have er : u.range = v.range := h.2.2.1
    have ed : u.data = v.data := h.2.2.2
    rw [er, ed] at hx
    exact hx.trans hy.symm

theorem Catch.wjust {log : BlockId gx gy gz → List (Event n)} {cs : List (PStep gx gy gz n)}
    {h t : GLC gx gy gz n} (hc : Catch arith kernel log cs h t) {b : PStep gx gy gz n}
    (hb : b ∈ cs) :
    (∀ a, b.wS a → ∃ e, e ∈ log b.k ∧ e.closed = false ∧ b.dom b.k e.warp e.lane ∧
      e.access.write = true ∧ e.access.range.hasShared a) ∧
    (∀ a, b.wG a → ∃ e, e ∈ log b.k ∧ e.closed = false ∧ b.dom b.k e.warp e.lane ∧
      e.access.write = true ∧ e.access.range.hasGlobal a) := by
  induction hc with
  | nil h => cases hb
  | @cons y cs h h1 t hok _ ih =>
    rcases List.mem_cons.1 hb with e | hb'
    · subst e
      obtain ⟨F, _, hj, _, _, _, _, _, hv⟩ := hok
      exact ⟨fun a ha => (hj.2.2.1 b.k a ((hv.1 a).2 ha)).2,
        fun a ha => hj.2.2.2.2 a ((hv.2.2.1 a).2 ha)⟩
    · exact ih hb'

theorem ValOK.sub {cs cs' : List (PStep gx gy gz n)} (h : ValOK cs)
    (hs : ∀ y, y ∈ cs' → y ∈ cs) : ValOK cs' :=
  fun b hb y hy hd => h b (hs b hb) y (hs y hy) hd

theorem valOK_nil : ValOK ([] : List (PStep gx gy gz n)) := fun b hb => by cases hb

/-- the catch-up run with the lane steps of one more warp step of a trace without race -/
theorem valOK_ext {log : BlockId gx gy gz → List (Event n)} {cs steps : List (PStep gx gy gz n)}
    {lc t : GLC gx gy gz n} {wc : GridConfig gx gy gz n} (hval : ValOK cs)
    (hc : Catch arith kernel log cs lc t) (hg : t.grid = wc.grid) (k : BlockId gx gy gz)
    (w : Fin n) (instr : Instr) (hrun : (wc.pos k w).status = Status.running)
    (hins : kernel[(wc.pos k w).pc]? = some instr)
    (hsteps : ∀ y, y ∈ steps → ∃ c x, y = wstep arith t k w instr c x)
    (hr1 : ∀ e f, e ∈ log k → f ∈ warpEvents arith kernel w (wc.view k) → e.conflict f → e.ordered f)
    (hr2 : ∀ f g, f ∈ warpEvents arith kernel w (wc.view k) → g ∈ warpEvents arith kernel w (wc.view k) →
      f.lane ≠ g.lane → f.conflict g → f.sameValWrite g)
    (hr3 : ∀ j e f, j ≠ k → e ∈ log j → f ∈ warpEvents arith kernel w (wc.view k) →
      e.access.range.isGlobal = true → ¬ e.conflict f) :
    ValOK (cs ++ steps) := by
  have es : (wc.view k).block.view w = gget t.grid k w := by rw [hg]; rfl
  -- a written byte of a new step is in a write event of the warp step
  have hnew : ∀ c x, (∀ a, (wstep arith t k w instr c x).wS a →
        ∃ f, f ∈ warpEvents arith kernel w (wc.view k) ∧ f.warp = w ∧ f.lane = x ∧
          f.access.write = true ∧ f.access.range.hasShared a) ∧
      (∀ a, (wstep arith t k w instr c x).wG a →
        ∃ f, f ∈ warpEvents arith kernel w (wc.view k) ∧ f.warp = w ∧ f.lane = x ∧
          f.access.write = true ∧ f.access.range.hasGlobal a) := by
    intro c x
    constructor
    · rintro a ⟨_, hgo, acc, hacc, hw, ha⟩
      refine ⟨⟨w, x, acc, false⟩, (mem_warpEvents _ _ _ _ _).2
        ⟨hrun, instr, hins, x, (lanes_all _ _ _).trans ?_, acc, ?_, rfl⟩, rfl, rfl, store_write hw, ha⟩
      · show goL instr (wc.grid.warp k w x) = true
        rw [← hg]; exact hgo
      · rw [es]; exact hacc
    · rintro a ⟨_, hgo, acc, hacc, hw, ha⟩
      refine ⟨⟨w, x, acc, false⟩, (mem_warpEvents _ _ _ _ _).2
        ⟨hrun, instr, hins, x, (lanes_all _ _ _).trans ?_, acc, ?_, rfl⟩, rfl, rfl, store_write hw, ha⟩
      · show goL instr (wc.grid.warp k w x) = true
        rw [← hg]; exact hgo
      · rw [es]; exact hacc
  -- an old step and a new step with no common lane write no common byte
  have hon : ∀ b, b ∈ cs → ∀ c x, DomDisj b (wstep arith t k w instr c x) →
      ValC b (wstep arith t k w instr c x) := by
    intro b hb c x hd
    obtain ⟨j1, j2⟩ := hc.wjust hb
    obtain ⟨n1, n2⟩ := hnew c x
    have hsame : ∀ (e f : Event n), b.k = k → e ∈ log b.k → e.closed = false →
        b.dom b.k e.warp e.lane → f ∈ warpEvents arith kernel w (wc.view k) → f.warp = w → f.lane = x →
        e.conflict f → False := by
      intro e f hbk he hec hed hf hfw hfl hcf
      rw [hbk] at he hed
      rcases hr1 e f he hf hcf with ⟨h1, h2, _⟩ | h1
      · apply hd k w x
        refine ⟨?_, rfl, rfl, Or.inl rfl⟩
        rw [← hfw, ← hfl, ← h1, ← h2]
        obtain ⟨d1, d2, d3⟩ := hed
        exact ⟨hbk.symm ▸ d1 ▸ rfl, d2, d3⟩
      · rw [hec] at h1; cases h1
    refine ⟨fun hk a h1 h2 => ?_, fun a h1 h2 => ?_⟩
    · obtain ⟨e, he, hec, hed, hew, hea⟩ := j1 a h1
      obtain ⟨f, hf, hfw, hfl, _, hfa⟩ := n1 a h2
      exact (hsame e f hk he hec hed hf hfw hfl ⟨Or.inl ⟨a, hea, hfa⟩, Or.inl hew⟩).elim
    · obtain ⟨e, he, hec, hed, hew, hea⟩ := j2 a h1
      obtain ⟨f, hf, hfw, hfl, _, hfa⟩ := n2 a h2
      have hcf : e.conflict f := ⟨Or.inr ⟨a, hea, hfa⟩, Or.inl hew⟩
      by_cases hk : b.k = k
      · exact (hsame e f hk he hec hed hf hfw hfl hcf).elim
      · exact (hr3 b.k e f hk he hf (isGlobal_of_hasGlobal hea) hcf).elim
  intro b hb y hy hd
  rcases List.mem_append.1 hb with hb | hb
  · rcases List.mem_append.1 hy with hy | hy
    · exact hval b hb y hy hd
    · obtain ⟨c, x, rfl⟩ := hsteps y hy
      exact hon b hb c x hd
  · obtain ⟨c1, x1, rfl⟩ := hsteps b hb
    rcases List.mem_append.1 hy with hy | hy
    · exact (hon y hy c1 x1 hd.symm).symm
    · obtain ⟨c2, x2, rfl⟩ := hsteps y hy
      have hne : x1 ≠ x2 := by
        intro h
        exact hd k w x1 ⟨⟨rfl, rfl, Or.inl rfl⟩, ⟨rfl, rfl, Or.inl h⟩⟩
      exact wstep_valC hg k w instr hrun hins hr2 c1 c2 x1 x2 hne

end Model
