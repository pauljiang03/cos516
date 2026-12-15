import Agent.Model.Spec
import Agent.Model.Helper.Graph.LaneInvariant
import Agent.Model.Helper.Graph.Invariant

/-!
`GraphRaceFree`: a kernel that terminates and is race-free in the warp model has only race-free
execution graphs. Each pair of conflicting events of an execution graph is causally ordered, or
the two events are writes of the same values to the same locations.

The proof has two parts.
* Lane side (`LaneInvariant.lean`): the invariant `Inv2` of the real lane runs. Each lane step
  from a configuration with `Inv2` exists, keeps `Inv2`, and has the conditions `LaneRF`
  (`step_inv2`). This part uses `gridTerminates` and `gridRaceFree`.
* Graph side (`Invariant.lean`): `graph_final`. At the end of the run, the invariant
  `GInv` has the pairs of all events (`PairsOK`).
-/

namespace Model

variable {gx gy gz n : Nat} {arith : Arith} {kernel : List Instr} {start : Grid gx gy gz n}
  {R : List (Record gx gy gz n)}
  {rf : Loc gx gy gz → Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop}
  {co : Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop}

theorem eqW_equalWrites {e f : GEvent gx gy gz n} (he : e ∈ graphEvents arith kernel R)
    (hf : f ∈ graphEvents arith kernel R) (h : EqW e f) :
    (graph arith kernel start R rf co).equalWrites (some e) (some f) := by
  obtain ⟨_, _, w1, w2, hb, hr, hv⟩ := h
  refine ⟨fun b => ⟨fun hr1 => ?_, fun hr2 => ?_⟩, fun b => ⟨fun h1 => ?_, fun h2 => ?_⟩,
    fun b hw => ?_⟩
  · have := (g_reads.1 hr1).2.1
    rw [w1] at this
    cases this
  · have := (g_reads.1 hr2).2.1
    rw [w2] at this
    cases this
  · obtain ⟨_, _, ht⟩ := g_writes.1 h1
    exact g_writes.2 ⟨hf, w2, (touches_congr hb hr b).1 ht⟩
  · obtain ⟨_, _, ht⟩ := g_writes.1 h2
    exact g_writes.2 ⟨he, w1, (touches_congr hb hr b).2 ht⟩
  · obtain ⟨_, _, ht⟩ := g_writes.1 hw
    exact hv b ht

theorem graphRaceFree : GraphRaceFree := by
  intro arith kernel gx gy gz n start hterm hrf x hx e f hne hc
  obtain ⟨steps, R, rf, co, hrun, rfl, hcons, hcomp, hord⟩ := hx
  obtain ⟨hctx, q, vc, bars, lc, H, hq, hinv⟩ :=
    graph_final arith kernel start (Inv2 arith kernel start)
      (inv2_start start) (fun lc H hI k w l => step_inv2 hterm hrf hI k w l)
      hrun hcons hcomp hord
  cases e with
  | none =>
    cases f with
    | none => exact absurd rfl hne
    | some f =>
      left
      obtain ⟨b, ⟨_, hr | hw⟩ | ⟨hr, _⟩⟩ := hc
      · exact g_po_none (g_reads.1 hr).1
      · exact g_po_none (g_writes.1 hw).1
      · exact False.elim hr
  | some e =>
    cases f with
    | none =>
      right; left
      obtain ⟨b, ⟨hw, _⟩ | ⟨hr, _⟩⟩ := hc
      · exact g_po_none (g_writes.1 hw).1
      · exact g_po_none (g_reads.1 hr).1
    | some f =>
      obtain ⟨he, hf, b0, t1, t2, hw⟩ := conflict_some hc
      have hle : ∀ {g : GEvent gx gy gz n}, g ∈ graphEvents arith kernel R → g.index < q :=
        fun hg => Nat.lt_of_lt_of_le (ev_lt hg) hq
      rcases hinv.pairs e f he hf (hle he) (hle hf) (fun h => hne (congrArg some h))
        ⟨b0, t1, t2, hw⟩ with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (eqW_equalWrites he hf h))

end Model
