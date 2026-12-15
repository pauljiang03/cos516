import Agent.Model.Helper.Graph.Pairs

namespace Model

variable {gx gy gz n : Nat} {arith : Arith} {kernel : List Instr} {start : Grid gx gy gz n}
  {R : List (Record gx gy gz n)}
  {rf : Loc gx gy gz → Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop}
  {co : Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop}

/-! ### One step -/

section

variable {I : GLC gx gy gz n → Hist gx gy gz n → Prop}
  {p : Nat} {vc lc : GLC gx gy gz n} {bars : BlockId gx gy gz → Nat} {H : Hist gx gy gz n}
  {s : LaneStep gx gy gz n} {b b' : LaneConfig n}

private theorem step_reads (hx : Ctx arith kernel start R rf co)
    (hinv : GInv arith kernel start R rf co I p vc bars lc H)
    (hb : stepLane arith kernel s.warp s.lane (vc.see s) = some b)
    (hrec : R[p]? = some ⟨s, vc.see s, b, bars s.block⟩)
    (hb' : stepLane arith kernel s.warp s.lane (lc.view s.block) = some b')
    (hRF : LaneRF lc H s.block s.warp (laneEv arith kernel (lc.view s.block) s.warp s.lane) b') :
    (∀ x acc, acc ∈ laneEv arith kernel (vc.see s) s.warp s.lane x → acc.write = false →
      ∀ a, acc.range.hasShared a →
        (lc.view s.block).block.shared a = (vc.see s).block.shared a) ∧
    (∀ x acc, acc ∈ laneEv arith kernel (vc.see s) s.warp s.lane x → acc.write = false →
      ∀ a, acc.range.hasGlobal a →
        (lc.view s.block).block.global a = (vc.see s).block.global a) := by
  have hposv : (lc.view s.block).pos = (vc.see s).pos := congrFun hinv.ctl.1 s.block
  have hwarpv : (lc.view s.block).block.warp = (vc.see s).block.warp :=
    congrFun hinv.ctl.2.1 s.block
  -- a write before `p` is causally before a read of step `p` at the same location
  have hprA : ∀ r, r ∈ graphEvents arith kernel R → r.index = p → r.access.write = false →
      ∀ b0, r.touches b0 → ∀ L, L ∈ graphEvents arith kernel R → L.index < p →
      L.access.write = true → L.touches b0 →
      (graph arith kernel start R rf co).causal (some L) (some r) := by
    intro r hr hrp hrw b0 ht L hL hLp hLw hLt
    have hreal := hRF.read (s := s) hposv hwarpv (evAt_laneEv (ev_rec hr hrp hrec).2) hrw
    rcases pair_new hx hinv hb hrec hb' hreal hL hr hLp hrp ⟨b0, hLt, ht, Or.inl hLw⟩
      (by simp [readEvent]) (by simp [readEvent, cpyOf, GEvent.async]) with h | h
    · exact h
    · have := h.2.2.2.1
      rw [hrw] at this
      cases this
  -- the reads of the step see the real memory
  constructor
  · intro x acc hacc hwf a ha
    obtain ⟨r, hr, hri, hrr, _, hra, _⟩ := laneEv_event hrec hacc
    have hrw' : r.access.write = false := by rw [hra]; exact hwf
    have ht' : r.touches (Loc.shared s.block a) := ⟨by rw [hrr], by rw [hra]; exact ha⟩
    have h1 := read_real hx hinv hb hrec hr hri hrw' ht' (hprA r hr hri hrw' _ ht')
    rw [GraphRuns.read_value hr hrw' ht'] at h1
    have h2 : r.record.before.block.shared a = lc.grid.shared s.block a := h1
    rw [hrr] at h2
    exact h2.symm
  · intro x acc hacc hwf a ha
    obtain ⟨r, hr, hri, hrr, _, hra, _⟩ := laneEv_event hrec hacc
    have hrw' : r.access.write = false := by rw [hra]; exact hwf
    have ht' : r.touches (Loc.global a) := by
      show r.access.range.hasGlobal a
      rw [hra]
      exact ha
    have h1 := read_real hx hinv hb hrec hr hri hrw' ht' (hprA r hr hri hrw' _ ht')
    rw [GraphRuns.read_value hr hrw' ht'] at h1
    have h2 : r.record.before.block.global a = lc.grid.global a := h1
    rw [hrr] at h2
    exact h2.symm

-- each event before `p + 1` is before `p` or an event of the new record
private theorem new_record
    (hrec : R[p]? = some ⟨s, vc.see s, b, bars s.block⟩) :
    ∀ e, e ∈ graphEvents arith kernel R → e.index < p + 1 → ¬ e.index < p →
      e.index = p ∧ e.record = ⟨s, vc.see s, b, bars s.block⟩ ∧
        EvAt arith kernel ⟨s, vc.see s, b, bars s.block⟩ e := by
    intro e he h1 h2
    have hi : e.index = p := by omega
    exact ⟨hi, ev_rec he hi hrec⟩

private theorem GInv.mem_next
    (hinv : GInv arith kernel start R rf co I p vc bars lc H)
    (hb : stepLane arith kernel s.warp s.lane (vc.see s) = some b)
    (hrec : R[p]? = some ⟨s, vc.see s, b, bars s.block⟩)
    (hb' : stepLane arith kernel s.warp s.lane (lc.view s.block) = some b')
    (hev : laneEv arith kernel (lc.view s.block) s.warp s.lane =
      laneEv arith kernel (vc.see s) s.warp s.lane)
    (hS : ∀ a, laneWr arith kernel (vc.see s) s.warp s.lane (fun r => r.hasShared a) →
      b'.block.shared a = b.block.shared a)
    (hG : ∀ a, laneWr arith kernel (vc.see s) s.warp s.lane (fun r => r.hasGlobal a) →
      b'.block.global a = b.block.global a) :
    ∀ b0, MemOK arith kernel R start (p + 1) (lc.setBlock s.block b'.release) b0 := by
  have hposv : (lc.view s.block).pos = (vc.see s).pos := congrFun hinv.ctl.1 s.block
  obtain ⟨_, _, _, _, hS0, hG0⟩ :=
    step_fp (c := lc.view s.block) (d := lc.view s.block) rfl rfl rfl rfl
      (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) hb' hb'
  have hlw : ∀ P, laneWr arith kernel (lc.view s.block) s.warp s.lane P →
      laneWr arith kernel (vc.see s) s.warp s.lane P := by
    intro P h
    unfold laneWr at h ⊢
    rw [laneInstr_congr hposv, hev] at h
    exact h
  -- the values that the write events of the step write
  have hnewval : ∀ L, L ∈ graphEvents arith kernel R → L.index = p → L.async = false →
      L.access.write = true → ∀ b0, L.touches b0 → (∀ f, f ∈ graphEvents arith kernel R →
        f.index = p → f.async = false → f.access.write = true → f.touches b0 → L.slot < f.slot → False) →
      (lc.setBlock s.block b'.release).grid.value b0 = L.value b0 := by
    intro L hL hLp hLa hLw b0 hLt hmax
    obtain ⟨hLr, hLe⟩ := ev_rec hL hLp hrec
    have hv := GraphRuns.last_value hL (by rw [hLr]; exact hb) hLa hLw hLt
      (fun f hf hi => hmax f hf (hi.trans hLp))
    rw [hLr] at hv
    have hLacc : L.access ∈ laneEv arith kernel (vc.see s) s.warp s.lane L.lane := evAt_laneEv hLe
    obtain ⟨_, instr, hli, _, _, _, hic⟩ := hLe
    have hli' : laneInstr kernel (vc.see s) s.warp s.lane = some instr := hli
    have hnc : (issuesCopy instr.core) = false := by rw [← hic]; exact hLa
    rw [← hv]
    cases b0 with
    | shared j a =>
      obtain ⟨hj, ha⟩ := hLt
      have hlw' : laneWr arith kernel (vc.see s) s.warp s.lane (fun r => r.hasShared a) :=
        ⟨instr, hli', hnc, L.lane, L.access, hLacc, hLw, ha⟩
      have hjk : j = s.block := by rw [← hj, hLr]
      show (if j = s.block then b'.release.block.shared else lc.grid.shared j) a = b.block.shared a
      rw [ite_eq_left hjk, lrelease_block]
      exact hS a hlw'
    | global a =>
      have hlw' : laneWr arith kernel (vc.see s) s.warp s.lane (fun r => r.hasGlobal a) :=
        ⟨instr, hli', hnc, L.lane, L.access, hLacc, hLw, hLt⟩
      show b'.release.block.global a = b.block.global a
      rw [lrelease_block]
      exact hG a hlw'
  intro b0
  by_cases hnew : ∃ L, L ∈ graphEvents arith kernel R ∧ L.index = p ∧ L.async = false ∧
      L.access.write = true ∧ L.touches b0
  · obtain ⟨L, hL, ⟨hLp, hLa, hLw, hLt⟩, hmax⟩ :=
      GraphRuns.exists_maximal GraphRuns.lex GraphRuns.lex_trans GraphRuns.lex_irrefl
        (fun L => L.index = p ∧ L.async = false ∧ L.access.write = true ∧ L.touches b0) _ hnew
    refine Or.inr ⟨L, hL, by omega, hLa, hLw, hLt, ?_, fun f hf hi ha hw ht =>
      ⟨by omega, fun eq => Nat.le_of_not_gt (fun gt =>
        hmax f hf ⟨eq.trans hLp, ha, hw, ht⟩ (Or.inr ⟨eq.symm, gt⟩))⟩⟩
    exact hnewval L hL hLp hLa hLw b0 hLt fun f hf hi ha hw ht gt =>
      hmax f hf ⟨hi, ha, hw, ht⟩ (Or.inr ⟨hLp.trans hi.symm, gt⟩)
  · have hsame : (lc.setBlock s.block b'.release).grid.value b0 = lc.grid.value b0 := by
      cases b0 with
      | shared j a =>
        show (if j = s.block then b'.release.block.shared else lc.grid.shared j) a =
          lc.grid.shared j a
        by_cases hj : j = s.block
        · simp only [hj, ↓reduceIte]
          rw [lrelease_block]
          refine (hS0 a).2 fun hlw0 => hnew ?_
          obtain ⟨instr, hli, hnc, x, acc, hacc, haw, har⟩ := hlw _ hlw0
          obtain ⟨e, he, hei, her, _, hea, i2, hi2, hasy⟩ := laneEv_event hrec hacc
          have hi2' : laneInstr kernel (vc.see s) s.warp s.lane = some i2 := hi2
          rw [hli] at hi2'
          cases hi2'
          refine ⟨e, he, hei, by rw [hasy]; exact hnc, by rw [hea]; exact haw, ?_⟩
          show e.record.step.block = j ∧ e.access.range.hasShared a
          exact ⟨by rw [her, hj], by rw [hea]; exact har⟩
        · simp only [hj, ↓reduceIte]
      | global a =>
        show b'.release.block.global a = lc.grid.global a
        rw [lrelease_block]
        refine (hG0 a).2 fun hlw0 => hnew ?_
        obtain ⟨instr, hli, hnc, x, acc, hacc, haw, har⟩ := hlw _ hlw0
        obtain ⟨e, he, hei, her, _, hea, i2, hi2, hasy⟩ := laneEv_event hrec hacc
        have hi2' : laneInstr kernel (vc.see s) s.warp s.lane = some i2 := hi2
        rw [hli] at hi2'
        cases hi2'
        refine ⟨e, he, hei, by rw [hasy]; exact hnc, by rw [hea]; exact haw, ?_⟩
        show e.access.range.hasGlobal a
        rw [hea]
        exact har
    have hnone : ∀ L, L ∈ graphEvents arith kernel R → L.index < p + 1 → L.async = false →
        L.access.write = true → L.touches b0 → L.index < p := by
      intro L hL hLp ha hw' ht
      by_cases h : L.index < p
      · exact h
      · exact (hnew ⟨L, hL, by omega, ha, hw', ht⟩).elim
    rcases hinv.mem b0 with ⟨hm, hno⟩ | ⟨L, hL, hLp, hLa, hLw, hLt, hm, hmax⟩
    · exact Or.inl ⟨hsame.trans hm, fun L hL hLp ha hw' ht =>
        hno L hL (hnone L hL hLp ha hw' ht) ha hw' ht⟩
    · exact Or.inr ⟨L, hL, by omega, hLa, hLw, hLt, hsame.trans hm, fun L' hL' hLp' ha hw' ht =>
        hmax L' hL' (hnone L' hL' hLp' ha hw' ht) ha hw' ht⟩

private theorem GInv.copies_next
    (hinv : GInv arith kernel start R rf co I p vc bars lc H)
    (hb : stepLane arith kernel s.warp s.lane (vc.see s) = some b)
    (hrec : R[p]? = some ⟨s, vc.see s, b, bars s.block⟩) :
    CopiesOK arith kernel R (p + 1) (vc.setBlock s.block b.release) := by
  intro e he hep has c hcopy hinit
  by_cases h : e.index < p
  · rcases hinv.cop e he h has c hcopy hinit with ⟨ho, hbet⟩ | ⟨g, hg, hgp, hrest⟩
    · by_cases hblk : e.record.step.block = s.block
      · by_cases hob : AOpen (b.block.async e.record.step.warp e.lane) c
        · refine Or.inl ⟨?_, ?_⟩
          · show AOpen ((if e.record.step.block = s.block then b.release.block.async
              else vc.grid.async e.record.step.block) e.record.step.warp e.lane) c
            simp only [hblk, ↓reduceIte]
            rw [lrelease_block]
            exact hob
          · intro g hg hst hlt hgp
            by_cases hgp' : g.index < p
            · exact hbet g hg hst hlt hgp'
            · obtain ⟨hgr, _⟩ := ev_rec hg (show g.index = p by omega) hrec
              obtain ⟨_, hs2, hs3⟩ := hst
              have hs2' : e.record.step.warp = s.warp := by rw [hs2, hgr]
              rw [hgr]
              show AOpen (b.block.async s.warp g.lane) c
              rw [← hs2', ← hs3]
              exact hob
        · right
          have ho' : AOpen ((vc.see s).block.async e.record.step.warp e.lane) c := by
            rw [hblk] at ho
            exact ho
          obtain ⟨hv, hl, instr, m, hli, hgo, hcore, hdone, hcompleted⟩ := stepLane_close hb ho' hob
          have hnc : instr.core.collective = false := by rw [hcore]; rfl
          have hacc : c.1.complete ∈
              laneEv arith kernel (vc.see s) s.warp s.lane s.lane :=
            mem_laneEv.2 ⟨instr, hli, hgo, by simp [hnc], by
              rw [hcore, Instr.accesses]
              exact List.mem_map.2 ⟨c.1, hdone, rfl⟩⟩
          obtain ⟨g, hg, hgi, hgr, hgl, hga, i2, hi2, hgas⟩ := laneEv_event hrec hacc
          have hi2' : laneInstr kernel (vc.see s) s.warp s.lane = some i2 := hi2
          rw [hli] at hi2'
          cases hi2'
          refine ⟨g, hg, by omega, by omega, ⟨by rw [hblk, hgr], by rw [hv, hgr],
            by rw [hl, hgl]⟩, by rw [hgas, hcore]; rfl, hga, ?_⟩
          rw [hgr, hgl]
          exact hcompleted
      · refine Or.inl ⟨?_, ?_⟩
        · show AOpen ((if e.record.step.block = s.block then b.release.block.async
            else vc.grid.async e.record.step.block) e.record.step.warp e.lane) c
          simp only [hblk, ↓reduceIte]
          exact ho
        · intro g hg hst hlt hgp
          by_cases hgp' : g.index < p
          · exact hbet g hg hst hlt hgp'
          · obtain ⟨hgr, _⟩ := ev_rec hg (show g.index = p by omega) hrec
            exact (hblk (by rw [hst.1, hgr])).elim
    · exact Or.inr ⟨g, hg, by omega, hrest⟩
  · obtain ⟨hi, her, hee⟩ := new_record hrec e he hep h

    refine Or.inl ⟨?_, fun g _ _ hlt hgp => by omega⟩
    show AOpen ((if e.record.step.block = s.block then b.release.block.async
      else vc.grid.async e.record.step.block) e.record.step.warp e.lane) c
    rw [her] at hinit ⊢
    simp only [↓reduceIte]
    rw [lrelease_block]
    exact hinit

private theorem GInv.dest_next
    (hinv : GInv arith kernel start R rf co I p vc bars lc H)
    (hb : stepLane arith kernel s.warp s.lane (vc.see s) = some b)
    (hrec : R[p]? = some ⟨s, vc.see s, b, bars s.block⟩)
    (hasy' : b'.block.async = b.block.async)
    (hRF : LaneRF lc H s.block s.warp (laneEv arith kernel (vc.see s) s.warp s.lane) b') :
    DestOK arith kernel R (p + 1) (vc.setBlock s.block b.release)
      (H.next s.block s.warp (laneEv arith kernel (vc.see s) s.warp s.lane) b') := by
  have hasyv : (lc.view s.block).block.async = (vc.see s).block.async :=
    congrFun hinv.ctl.2.2.1 s.block
  -- the copies that are open after the step, and the copies that the lanes made
  have hF2 : ∀ v x c, AOpen (b.block.async v x) c →
      AOpen ((vc.see s).block.async v x) c ∨
      (v = s.warp ∧ x = s.lane ∧
        c.1.issue ∈ laneEv arith kernel (vc.see s) s.warp s.lane s.lane ∧
        cpyOf (laneEv arith kernel (vc.see s) s.warp s.lane s.lane) = true) := by
    intro v x c ho
    by_cases hb4 : AOpen ((vc.see s).block.async v x) c
    · exact Or.inl hb4
    · exact Or.inr (stepLane_new hb hb4 ho)
  have hF1 : ∀ v x d, MadeD arith kernel R (p + 1) s.block v x d →
      MadeD arith kernel R p s.block v x d ∨
      (∃ cp : AsyncCopy, cp.dst = d ∧ v = s.warp ∧ x = s.lane ∧
        cp.issue ∈ laneEv arith kernel (vc.see s) s.warp s.lane s.lane ∧
        cpyOf (laneEv arith kernel (vc.see s) s.warp s.lane s.lane) = true) := by
    rintro v x d ⟨e, he, hep, hk, hv, hxl, has, cp, hcd, hacc⟩
    by_cases h : e.index < p
    · exact Or.inl ⟨e, he, h, hk, hv, hxl, has, cp, hcd, hacc⟩
    · obtain ⟨hi, her, hee⟩ := new_record hrec e he hep h
      obtain ⟨hel, _⟩ := async_event (r := ⟨s, vc.see s, b, bars s.block⟩) hb hee has
      have hel' : e.lane = s.lane := hel
      have hmem : e.access ∈ laneEv arith kernel (vc.see s) s.warp s.lane e.lane := evAt_laneEv hee
      have hcp : cpyOf (laneEv arith kernel (vc.see s) s.warp s.lane e.lane) = e.async := evAt_cpy hee
      rw [hel', hacc] at hmem
      rw [hel', has] at hcp
      exact Or.inr ⟨cp, hcd, by rw [← hv, her], by rw [← hxl, hel'], hmem, hcp⟩
  have hFk : ∀ k, k ≠ s.block → ∀ v x d, MadeD arith kernel R (p + 1) k v x d →
      MadeD arith kernel R p k v x d := by
    rintro k hk v x d ⟨e, he, hep, hk', rest⟩
    by_cases h : e.index < p
    · exact ⟨e, he, h, hk', rest⟩
    · obtain ⟨_, her, _⟩ := new_record hrec e he hep h
      exact (hk (by rw [← hk', her])).elim
  -- the store of a `cp.async` of the step does not overlap a copy that stays open
  have hK1 : ∀ d : AsyncCopy, d.issue ∈
        laneEv arith kernel (vc.see s) s.warp s.lane s.lane →
      ∀ v x c2, AOpen ((vc.see s).block.async v x) c2 → AOpen (b.block.async v x) c2 →
      ¬ (Range.shared d.dst 16).overlap (Range.shared c2.1.dst 16) := by
    intro d hmem v x c2 h1 h2 hov
    have h1' : (lc.view s.block).block.copyOpen v x c2.2 c2.1 := by
      show AOpen ((lc.view s.block).block.async v x) c2
      rw [hasyv]; exact h1
    have h2' : b'.block.copyOpen v x c2.2 c2.1 := by
      show AOpen (b'.block.async v x) c2
      rw [hasy']; exact h2
    have h3 : (16 : Nat) = 1 := (hRF.open_ s.lane _ hmem v x c2 h1' h2' hov).2.1
    exact absurd h3 (by decide)
  -- the store of a `cp.async` of the step does not overlap an open access of a different lane
  have hK2 : ∀ d : AsyncCopy, d.issue ∈
        laneEv arith kernel (vc.see s) s.warp s.lane s.lane →
      cpyOf (laneEv arith kernel (vc.see s) s.warp s.lane s.lane) = true →
      ∀ v x a0 c0, H.cur s.block v x a0 c0 → ¬ (v = s.warp ∧ x = s.lane) →
      ¬ a0.range.overlap (Range.shared d.dst 16) := by
    intro d hmem hcp v x a0 c0 hcur hne hov
    have h3 := (hRF.epoch s.lane _ hmem v x a0 c0 hcur hne hov (Or.inr rfl)).2.2.2.2.1
    rw [hcp] at h3
    cases h3
  have hasyN : ∀ k v x, (vc.setBlock s.block b.release).grid.async k v x =
      if k = s.block then b.block.async v x else vc.grid.async k v x := by
    intro k v x
    show (if k = s.block then b.release.block.async else vc.grid.async k) v x = _
    by_cases hk : k = s.block
    · simp only [hk, ↓reduceIte]
      rw [lrelease_block]
    · simp only [hk, ↓reduceIte]
  constructor
  · -- jg
    intro k v x d hmade c hc hcd v2 x2 c2 hne hc2 hov
    rw [hasyN] at hc hc2
    by_cases hk : k = s.block
    · subst hk
      simp only [↓reduceIte] at hc hc2
      rcases hF2 v2 x2 c2 hc2 with h2 | ⟨rfl, rfl, hmem2, hcp2⟩
      · rcases hF1 v x d hmade with hm | ⟨cp', hcpd, rfl, rfl, hmem, hcp⟩
        · rcases hF2 v x c hc with h1 | ⟨rfl, rfl, hmem, hcp⟩
          · exact hinv.dest.jg s.block v x d hm c h1 hcd v2 x2 c2 hne h2 hov
          · exact hK1 c.1 hmem v2 x2 c2 h2 hc2 (by rw [hcd]; exact hov)
        · exact hK1 cp' hmem v2 x2 c2 h2 hc2 (by rw [hcpd]; exact hov)
      · have h1 : AOpen ((vc.see s).block.async v x) c := by
          rcases hF2 v x c hc with h1 | ⟨rfl, rfl, _⟩
          · exact h1
          · exact (hne ⟨rfl, rfl⟩).elim
        exact hK1 c2.1 hmem2 v x c h1 hc (by rw [hcd]; exact ovl_symm hov)
    · simp only [hk, ↓reduceIte] at hc hc2
      exact hinv.dest.jg k v x d (hFk k hk v x d hmade) c hc hcd v2 x2 c2 hne hc2 hov
  · -- wg
    intro k v x d hmade cp hdst hcur v2 x2 c2 hne hc2 hov
    rw [hasyN] at hc2
    by_cases hk : k = s.block
    · subst hk
      simp only [↓reduceIte] at hc2
      rcases hcur with ⟨hkk, _⟩ | ⟨_, _, hold | ⟨hvw, hmem, hfl⟩⟩
      · exact (hkk rfl).elim
      · rcases hF2 v2 x2 c2 hc2 with h2 | ⟨rfl, rfl, hmem2, hcp2⟩
        · rcases hF1 v x d hmade with hm | ⟨cp', hcpd, rfl, rfl, hmem, hcp⟩
          · exact hinv.dest.wg s.block v x d hm cp hdst hold v2 x2 c2 hne h2 hov
          · exact hK1 cp' hmem v2 x2 c2 h2 hc2 (by rw [hcpd]; exact hov)
        · exact hK2 c2.1 hmem2 hcp2 v x _ _ hold (fun h => hne ⟨h.1.symm, h.2.symm⟩) (by change (Range.shared cp.dst 16).overlap _; rw [hdst]; exact hov)
      · -- the new entry: the step is a `cp.async.wait_group` of the lane
        obtain ⟨hxl, c', hc'eq, hc'o⟩ := wait_acc hmem rfl rfl
        subst hvw
        subst hxl
        have hd : c'.1.dst = d := by
          have h1 := congrArg Access.range hc'eq
          exact (Range.shared.inj h1).1.symm.trans hdst
        have hm : MadeD arith kernel R p s.block s.warp s.lane d := by
          rcases hF1 _ _ d hmade with hm | ⟨_, _, _, _, _, hcp⟩
          · exact hm
          · rw [hcp] at hfl; cases hfl
        have h2 : AOpen ((vc.see s).block.async v2 x2) c2 := by
          rcases hF2 v2 x2 c2 hc2 with h | ⟨_, _, _, hcp⟩
          · exact h
          · rw [hcp] at hfl; cases hfl
        exact hinv.dest.jg s.block s.warp s.lane d hm c' hc'o hd v2 x2 c2 hne h2 hov
    · simp only [hk, ↓reduceIte] at hc2
      rcases hcur with ⟨_, hold⟩ | ⟨hkk, _⟩
      · exact hinv.dest.wg k v x d (hFk k hk v x d hmade) cp hdst hold v2 x2 c2 hne hc2 hov
      · exact (hk hkk).elim

end

theorem ginv_step (hx : Ctx arith kernel start R rf co)
    {I : GLC gx gy gz n → Hist gx gy gz n → Prop}
    (hIstep : ∀ lc H, I lc H → ∀ k w l, ∃ b, stepLane arith kernel w l (lc.view k) = some b ∧
      I (lc.setBlock k b.release) (H.next k w (laneEv arith kernel (lc.view k) w l) b) ∧
      LaneRF lc H k w (laneEv arith kernel (lc.view k) w l) b)
    {p : Nat} {vc lc : GLC gx gy gz n} {bars : BlockId gx gy gz → Nat} {H : Hist gx gy gz n}
    (hinv : GInv arith kernel start R rf co I p vc bars lc H)
    {s : LaneStep gx gy gz n} {b : LaneConfig n}
    (hb : stepLane arith kernel s.warp s.lane (vc.see s) = some b)
    (hrec : R[p]? = some ⟨s, vc.see s, b, bars s.block⟩) :
    ∃ lc' H', GInv arith kernel start R rf co I (p + 1) (vc.setBlock s.block b.release)
      (fun j => if j = s.block ∧ b.atBarrier = true then bars j + 1 else bars j) lc' H' := by
  have hposv : (lc.view s.block).pos = (vc.see s).pos := congrFun hinv.ctl.1 s.block
  have hwarpv : (lc.view s.block).block.warp = (vc.see s).block.warp :=
    congrFun hinv.ctl.2.1 s.block
  have hasyv : (lc.view s.block).block.async = (vc.see s).block.async :=
    congrFun hinv.ctl.2.2.1 s.block
  have hparv : (lc.view s.block).block.params = (vc.see s).block.params := hinv.ctl.2.2.2
  obtain ⟨b', hb', hI', hRF⟩ := hIstep lc H hinv.inv s.block s.warp s.lane

  obtain ⟨hrd_s, hrd_g⟩ := step_reads hx hinv hb hrec hb' hRF
  have hev : laneEv arith kernel (lc.view s.block) s.warp s.lane =
      laneEv arith kernel (vc.see s) s.warp s.lane :=
    funext fun x => laneEv_congr hposv hwarpv hasyv _ _ _ hrd_s hrd_g
  rw [hev] at hI' hRF
  obtain ⟨hpos', hwarp', hasy', _, hS, hG⟩ :=
    step_fp hposv hwarpv hasyv hparv hrd_s hrd_g hb' hb
  have hbar : b'.atBarrier = b.atBarrier := latBarrier_congr hpos'
  have hp1 := pairs_next hx hinv hb hrec hb' hRF
  refine ⟨lc.setBlock s.block b'.release,
    H.next s.block s.warp (laneEv arith kernel (vc.see s) s.warp s.lane) b', ?_⟩
  refine ⟨?_, hI', ?_, ?_, ?_, ?_, ?_, ?_, hp1,
    hinv.mem_next hb hrec hb' hev (fun a => (hS a).1) (fun a => (hG a).1),
    hinv.copies_next hb hrec, hinv.dest_next hb hrec hasy' hRF⟩
  · -- ctl
    refine ⟨?_, ?_, ?_, hinv.ctl.2.2.2⟩
    · funext j
      show (if j = s.block then b'.release.pos else lc.pos j) =
        (if j = s.block then b.release.pos else vc.pos j)
      rw [lrelease_pos_congr hpos', hinv.ctl.1]
    · funext j
      show (if j = s.block then b'.release.block.warp else lc.grid.warp j) =
        (if j = s.block then b.release.block.warp else vc.grid.warp j)
      rw [lrelease_block, lrelease_block, hwarp', hinv.ctl.2.1]
    · funext j
      show (if j = s.block then b'.release.block.async else lc.grid.async j) =
        (if j = s.block then b.release.block.async else vc.grid.async j)
      rw [lrelease_block, lrelease_block, hasy', hinv.ctl.2.2.1]
  · -- reach
    obtain ⟨sched, hs⟩ := hinv.reach
    refine ⟨sched ++ [(s.block, s.warp, s.lane)], ?_⟩
    rw [runGridLanes_append, hs]
    show (stepLane arith kernel s.warp s.lane (lc.view s.block)).bind _ = _
    rw [hb']
    rfl
  · -- hall
    intro e he hep
    by_cases h : e.index < p
    · exact Or.inl (hinv.hall e he h)
    · obtain ⟨_, hr, hee⟩ := new_record hrec e he hep h
      exact Or.inr ⟨by rw [hr], by rw [hr], evAt_laneEv hee⟩
  · -- hopen
    intro e he hep
    by_cases h : e.index < p
    · rcases hinv.hopen e he h with ⟨i, r, hr, hip, rest⟩ | hcur
      · exact Or.inl ⟨i, r, hr, by omega, rest⟩
      · by_cases hcl : e.record.step.block = s.block ∧ b'.atBarrier = true ∧
            (b'.pos e.record.step.warp e.lane).status = Status.waiting
        · left
          refine ⟨p, _, hrec, by omega, hcl.1.symm, by rw [← hbar]; exact hcl.2.1, ?_, ?_⟩
          · have := hinv.hbars e he h
            rw [hcl.1] at this
            exact this
          · show (b.pos e.record.step.warp e.lane).status = Status.waiting
            rw [← hpos']
            exact hcl.2.2
        · right
          by_cases hblk : e.record.step.block = s.block
          · exact Or.inr ⟨hblk, fun hh => hcl ⟨hblk, hh.1, hh.2⟩, Or.inl hcur⟩
          · exact Or.inl ⟨hblk, hcur⟩
    · obtain ⟨hi, hr, hee⟩ := new_record hrec e he hep h
      have hblk : e.record.step.block = s.block := by rw [hr]
      have hwp : e.record.step.warp = s.warp := by rw [hr]
      by_cases hcl : b'.atBarrier = true ∧
          (b'.pos e.record.step.warp e.lane).status = Status.waiting
      · left
        refine ⟨p, _, hrec, by omega, hblk.symm, by rw [← hbar]; exact hcl.1, ?_, ?_⟩
        · rw [hr]
          exact Nat.le_refl _
        · show (b.pos e.record.step.warp e.lane).status = Status.waiting
          rw [← hpos']
          exact hcl.2
      · right
        refine Or.inr ⟨hblk, hcl, Or.inr ⟨hwp, ?_, ?_⟩⟩
        · have := evAt_laneEv hee
          exact this
        · have := evAt_cpy hee
          exact this.symm
  · -- hbars
    intro e he hep
    show e.record.bars ≤ if e.record.step.block = s.block ∧ b.atBarrier = true then
      bars e.record.step.block + 1 else bars e.record.step.block
    by_cases h : e.index < p
    · have := hinv.hbars e he h
      split <;> omega
    · obtain ⟨_, hr, _⟩ := new_record hrec e he hep h
      have h1 : e.record.bars = bars s.block := by rw [hr]
      have h2 : e.record.step.block = s.block := by rw [hr]
      rw [h1, h2]
      split <;> omega
  · -- hrb
    intro i r hr hip hat
    show r.bars < if r.step.block = s.block ∧ b.atBarrier = true then
      bars r.step.block + 1 else bars r.step.block
    by_cases h : i < p
    · have := hinv.hrb i r hr h hat
      split <;> omega
    · have hi : i = p := by omega
      rw [hi, hrec] at hr
      cases hr
      have hat' : b.atBarrier = true := hat
      simp only [hat', and_self, ↓reduceIte]
      exact Nat.lt_succ_self _
  · -- hdone
    intro i r hr hip w l hd
    show ((if r.step.block = s.block then b.release.pos else vc.pos r.step.block) w l).status =
      Status.done
    by_cases h : i < p
    · have hold := hinv.hdone i r hr h w l hd
      by_cases hblk : r.step.block = s.block
      · simp only [hblk, ↓reduceIte]
        rw [hblk] at hold
        exact lrelease_done (stepLane_done hb w l hold)
      · simp only [hblk, ↓reduceIte]
        exact hold
    · have hi : i = p := by omega
      rw [hi, hrec] at hr
      cases hr
      simp only [↓reduceIte]
      exact lrelease_done hd

/-! ### The run -/

theorem ginv_run (hx : Ctx arith kernel start R rf co)
    {I : GLC gx gy gz n → Hist gx gy gz n → Prop}
    (hIstep : ∀ lc H, I lc H → ∀ k w l, ∃ b, stepLane arith kernel w l (lc.view k) = some b ∧
      I (lc.setBlock k b.release) (H.next k w (laneEv arith kernel (lc.view k) w l) b) ∧
      LaneRF lc H k w (laneEv arith kernel (lc.view k) w l) b) :
    ∀ (rest : List (LaneStep gx gy gz n)) (p : Nat) (vc : GLC gx gy gz n)
      (bars : BlockId gx gy gz → Nat) (lc : GLC gx gy gz n) (H : Hist gx gy gz n)
      (rs : List (Record gx gy gz n)),
      runViews arith kernel rest vc bars = some rs → (∀ i, rs[i]? = R[p + i]?) →
      GInv arith kernel start R rf co I p vc bars lc H →
      ∃ q vc' bars' lc' H', R.length ≤ q ∧ GInv arith kernel start R rf co I q vc' bars' lc' H' := by
  intro rest
  induction rest with
  | nil =>
    intro p vc bars lc H rs hrun hidx hinv
    simp only [runViews, Option.some.injEq] at hrun
    subst hrun
    have hlen : R.length ≤ p := by
      have h0 := hidx 0
      rw [Nat.add_zero, List.getElem?_nil] at h0
      exact List.getElem?_eq_none_iff.1 h0.symm
    exact ⟨p, vc, bars, lc, H, hlen, hinv⟩
  | cons s rest ih =>
    intro p vc bars lc H rs hrun hidx hinv
    obtain ⟨b, rs', hb, hrest, rfl⟩ := runViews_cons hrun
    have hrec : R[p]? = some ⟨s, vc.see s, b, bars s.block⟩ := by
      have h0 := hidx 0
      rw [List.getElem?_cons_zero, Nat.add_zero] at h0
      exact h0.symm
    obtain ⟨lc', H', hinv'⟩ := ginv_step hx hIstep hinv hb hrec
    refine ih (p + 1) _ _ lc' H' rs' hrest (fun i => ?_) hinv'
    have h1 := hidx (i + 1)
    rw [List.getElem?_cons_succ] at h1
    rw [h1]
    congr 1
    omega

/-- the graph side: an invariant of the lane runs that gives `LaneRF` for each lane step gives the
invariant `GInv` at the end of each consistent and complete run with views -/
theorem graph_final (arith : Arith) (kernel : List Instr) {gx gy gz n : Nat}
    (start : Grid gx gy gz n) (I : GLC gx gy gz n → Hist gx gy gz n → Prop)
    (h0 : I (GridLaneConfig.start start) Hist.empty)
    (hstep : ∀ lc H, I lc H → ∀ k w l, ∃ b, stepLane arith kernel w l (lc.view k) = some b ∧
      I (lc.setBlock k b.release) (H.next k w (laneEv arith kernel (lc.view k) w l) b) ∧
      LaneRF lc H k w (laneEv arith kernel (lc.view k) w l) b)
    {steps : List (LaneStep gx gy gz n)} {R : List (Record gx gy gz n)}
    {rf : Loc gx gy gz → Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop}
    {co : Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop}
    (hrun : runViews arith kernel steps (GridLaneConfig.start start) (fun _ => 0) = some R)
    (hcons : (graph arith kernel start R rf co).consistent)
    (hcomp : (graph arith kernel start R rf co).complete) (hord : rfOrder rf) :
    Ctx arith kernel start R rf co ∧
    ∃ q vc bars lc H, R.length ≤ q ∧ GInv arith kernel start R rf co I q vc bars lc H := by
  have hx : Ctx arith kernel start R rf co :=
    ⟨runViews_step _ _ _ _ hrun, runViews_mono _ _ _ _ hrun, hcons, hcomp, hord⟩
  have hinv0 : GInv arith kernel start R rf co I 0 (GridLaneConfig.start start) (fun _ => 0)
      (GridLaneConfig.start start) Hist.empty :=
    { ctl := ⟨rfl, rfl, rfl, rfl⟩
      inv := h0
      reach := ⟨[], rfl⟩
      hall := fun e _ h => absurd h (Nat.not_lt_zero _)
      hopen := fun e _ h => absurd h (Nat.not_lt_zero _)
      hbars := fun e _ h => absurd h (Nat.not_lt_zero _)
      hrb := fun i r _ h => absurd h (Nat.not_lt_zero _)
      hdone := fun i r _ h => absurd h (Nat.not_lt_zero _)
      pairs := fun e f _ _ h => absurd h (Nat.not_lt_zero _)
      mem := fun b0 => Or.inl ⟨rfl, fun L _ h => absurd h (Nat.not_lt_zero _)⟩
      cop := fun e _ h => absurd h (Nat.not_lt_zero _)
      dest := { jg := fun k v x d ⟨e, _, h, _⟩ => absurd h (Nat.not_lt_zero _)
                wg := fun k v x d ⟨e, _, h, _⟩ => absurd h (Nat.not_lt_zero _) } }
  exact ⟨hx, ginv_run hx hstep steps 0 _ _ _ _ R hrun (fun i => by rw [Nat.zero_add]) hinv0⟩

end Model
