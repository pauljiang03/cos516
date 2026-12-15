import Agent.Model.Helper.Graph.Order

namespace Model

variable {gx gy gz n : Nat} {arith : Arith} {kernel : List Instr}

theorem read_range {i : Instr} {s t : State} {l : Fin 32} {a : Access}
    (hw : s.warp = t.warp) (ha : a ∈ i.accesses arith s l) (hr : a.write = false) :
    ∃ b ∈ i.accesses arith t l, b.write = false ∧ a.range = b.range := by
  cases i <;> simp only [Instr.accesses, ldmatrixAccesses, List.mem_flatMap, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
  all_goals first
    | exact ha.elim
    | (subst ha; cases hr; done)
    | (subst ha; exact ⟨_, rfl, rfl, by rw [hw]; rfl⟩)
    | (rcases ha with rfl | rfl
       · exact ⟨_, Or.inl rfl, rfl, by simp [copySource, State.load, hw]⟩
       · cases hr)
    | (obtain ⟨_, _, rfl⟩ := ha; cases hr; done)
    | (obtain ⟨k, hk, j, hj, rfl⟩ := ha
       exact ⟨_, ⟨k, hk, j, hj, rfl⟩,rfl, by rw [hw]; rfl⟩)

def readEvent (x : Fin 32) (a : Access) (y : Fin 32) : List Access :=
  if y = x then [a] else []

theorem LaneRF.read {lc : GLC gx gy gz n} {H : Hist gx gy gz n} {s : LaneStep gx gy gz n}
    {d b : LaneConfig n} {x : Fin 32} {a : Access}
    (h : LaneRF lc H s.block s.warp (laneEv arith kernel (lc.view s.block) s.warp s.lane) b)
    (hp : (lc.view s.block).pos = d.pos) (hw : (lc.view s.block).block.warp = d.block.warp)
    (ha : a ∈ laneEv arith kernel d s.warp s.lane x) (hr : a.write = false) :
    LaneRF lc H s.block s.warp (readEvent x a) b := by
  obtain ⟨i, hi, hg, hx, hmem⟩ := mem_laneEv.mp ha
  obtain ⟨v, hv, hvr, he⟩ := read_range (t := (lc.view s.block).block.view s.warp)
    (congrFun hw.symm s.warp) hmem hr
  have hreal : v ∈ laneEv arith kernel (lc.view s.block) s.warp s.lane x :=
    mem_laneEv.mpr ⟨i, (laneInstr_congr hp _ _).trans hi, by rw [hw]; exact hg,
      by rw [together_congr hp, hp]; exact hx, hv⟩
  constructor <;> intro y u hu <;> simp [readEvent] at hu <;> obtain ⟨rfl, rfl⟩ := hu
  · intro j w l z hj hz ho hh
    rw [he] at ho
    exact h.blocks _ _ hreal j w l z hj hz ho (by simpa [hr, hvr] using hh)
  · intro w l z c hz hn ho hh
    rw [he] at ho
    have h' := (h.epoch _ _ hreal w l z c hz hn ho (by simpa [hr, hvr] using hh)).2.1
    exact absurd h' (by simp [hvr])
  · intro _ _ _ _ _ _ hh
    exact absurd hh (by simp [hr])
  · intro w l c h1 h2 ho
    rw [he] at ho
    exact absurd (h.open_ _ _ hreal w l c h1 h2 ho).1 (by simp [hvr])

theorem same_slot {R : List (Record gx gy gz n)} {e f : GEvent gx gy gz n} {start : Grid gx gy gz n}
    {rf : Loc gx gy gz → Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop}
    {co : Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop}
    (he : e ∈ graphEvents arith kernel R) (hf : f ∈ graphEvents arith kernel R)
    (hw : e.access.write = true) (ha : e.async = false) (hi : e.index = f.index) (hs : e.slot ≤ f.slot) :
    e = f ∨ (graph arith kernel start R rf co).causal (some e) (some f) := by
  obtain ⟨hre, _, i, hli, _, hx, hacc, _⟩ := mem_graphEvents.mp he
  obtain ⟨hrf, _, j, hlj, _, hy, hacc',_⟩ := mem_graphEvents.mp hf
  have er := Option.some.inj (hre.symm.trans (hi.symm ▸ hrf))
  rw [er] at hli hx hacc
  cases Option.some.inj (hli.symm.trans hlj)
  have hc : i.core.collective ≠ true :=
    fun h => Bool.noConfusion (hw.symm.trans (coll_access h (List.mem_of_getElem? hacc)).1)
  rw [ite_eq_right hc] at hx hy
  have hl := hx.trans hy.symm
  rcases Nat.eq_or_lt_of_le hs with h | h
  · rw [hl, h, hacc'] at hacc
    exact Or.inl (gevent_ext hi hl h er (Option.some.inj hacc).symm)
  · exact Or.inr (.po (g_po.mpr ⟨he, hf, ⟨by rw [er],by rw [er],hl⟩,Or.inl ⟨ha, Or.inr ⟨hi, h⟩⟩⟩))

end Model
