import Agent.Model.Spec
import Agent.Model.Helper.Lanes.Agreement
import Agent.Model.Helper.Graph.LaneInvariant
import Agent.Model.Helper.Graph.Invariant
import Agent.Model.Helper.Graph.NonEmpty

/-!
`GraphOutput`: for a kernel that terminates and is race-free in the warp model, the outputs of the
execution graphs (`kernelOutput`) are the outputs of the warp model (`gridOutput`).

Direction "`kernelOutput` → `gridOutput`":
* Lane side (`LaneInvariant.lean`): the invariant `Inv2` of the real lane runs
  (`step_inv2`). This part uses `gridTerminates` and `gridRaceFree`.
* Graph side (`Invariant.lean`): `graph_final`. The run with views is a real lane run; at
  its end the real memory has at each byte the value of the last write event.
* This file: all lanes are done, thus the real lane run gives a `gridLaneOutput`, and
  `lanesAgree` gives a `gridOutput`. A write event that is causally maximal for a byte of global
  memory is the last write event, or has the same value.

Direction "`gridOutput` → `kernelOutput`": `lanesAgree` gives a complete lane run with the
output; the graph of this run has the output (`kernelOutput_of_run` in `NonEmpty.lean`).
-/

namespace Model

variable {gx gy gz n : Nat} {arith : Arith} {kernel : List Instr} {start : Grid gx gy gz n}
  {R : List (Record gx gy gz n)}
  {rf : Loc gx gy gz → Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop}
  {co : Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop}

/-- the value of a causally maximal write to a byte of global memory is the value of the real
memory at the end of the run -/
theorem final_value (hx : Ctx arith kernel start R rf co)
    {I : GLC gx gy gz n → Hist gx gy gz n → Prop} {q : Nat} {vc lc : GLC gx gy gz n}
    {bars : BlockId gx gy gz → Nat} {H : Hist gx gy gz n} (hq : R.length ≤ q)
    (hinv : GInv arith kernel start R rf co I q vc bars lc H) {a : BitVec 64} {v : BitVec 8}
    (hfin : (graph arith kernel start R rf co).final (Loc.global a) v) : v = lc.grid.global a := by
  obtain ⟨W, hW, hval, hmax⟩ := hfin
  have hlt : ∀ {e : GEvent gx gy gz n}, e ∈ graphEvents arith kernel R → e.index < q :=
    fun he => Nat.lt_of_lt_of_le (ev_lt he) hq
  rcases hinv.mem (Loc.global a) with ⟨hm, hno⟩ | ⟨L, hL, hLq, hLa, hLw, hLt, hm, hmaxL⟩
  · have hm' : lc.grid.global a = start.global a := hm
    cases W with
    | none =>
      have hval' : start.global a = v := hval
      rw [hm', hval']
    | some e =>
      obtain ⟨he, hew, het⟩ := g_writes.1 hW
      exact (hno e he (hlt he) (global_write_sync (hx.step _ (List.mem_of_getElem? (mem_graphEvents.mp he).1)) he hew het) hew het).elim
  · have hm' : lc.grid.global a = L.value (Loc.global a) := hm
    cases W with
    | none =>
      exact (hmax (some L) (g_writes.2 ⟨hL, hLw, hLt⟩) (g_po_none hL)).elim
    | some e =>
      obtain ⟨he, hew, het⟩ := g_writes.1 hW
      have hea := global_write_sync (hx.step _ (List.mem_of_getElem? (mem_graphEvents.mp he).1)) he hew het
      have hval' : e.value (Loc.global a) = v := hval
      rw [hm', ← hval']
      obtain ⟨hle, hslot⟩ := hmaxL e he (hlt he) hea hew het
      by_cases hlt' : e.index < L.index
      · have hne : e ≠ L := fun h => by rw [h] at hlt'; omega
        rcases hinv.pairs e L he hL (hlt he) hLq hne ⟨_, het, hLt, Or.inl hew⟩ with h | h | h
        · exact (hmax (some L) (g_writes.2 ⟨hL, hLw, hLt⟩) h).elim
        · have := causal_index hx.mono h
          omega
        · exact h.2.2.2.2.2.2 _ het
      · have hi : e.index = L.index := by omega
        rcases same_slot (start := start) (rf := rf) (co := co) he hL hew hea hi (hslot hi) with rfl | h
        · rfl
        · exact (hmax (some L) (g_writes.2 ⟨hL, hLw, hLt⟩) h).elim

theorem graphOutput : GraphOutput := by
  intro arith kernel gx gy gz n start hterm hrf out
  constructor
  · -- an output of the graph model is an output of the warp model
    intro hout
    obtain ⟨steps, R, rf, co, hrun, hcons, hcomp, hord, hdoneR, hfinal⟩ := hout
    obtain ⟨hx, q, vc, bars, lc, H, hq, hinv⟩ :=
      graph_final arith kernel start (Inv2 arith kernel start)
        (inv2_start start) (fun lc H hI k w l => step_inv2 hterm hrf hI k w l)
        hrun hcons hcomp hord
    -- all lanes of the real lane run are done
    have hdone : lc.done := by
      intro k w lane
      obtain ⟨r, hr, hk, hd⟩ := hdoneR k w lane
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
      have hlt : i < q := by
        rcases Nat.lt_or_ge i R.length with h | h
        · omega
        · rw [List.getElem?_eq_none h] at hi
          cases hi
      have h1 := hinv.hdone i r hi hlt w lane hd
      rw [hk] at h1
      rw [hinv.ctl.1]
      exact h1
    obtain ⟨sched, hs⟩ := hinv.reach
    have hlo : gridLaneOutput arith kernel start lc.grid.global := ⟨sched, lc, hs, hdone, rfl⟩
    have hgo := ((lanesAgree arith kernel gx gy gz n start hterm hrf).2 lc.grid.global).1 hlo
    have heq : out = lc.grid.global := by
      funext a
      exact final_value hx hq hinv (hfinal a)
    rw [heq]
    exact hgo
  · -- an output of the warp model is an output of the graph model
    intro hgo
    obtain ⟨sched, c, hrun, hdone, rfl⟩ :=
      ((lanesAgree arith kernel gx gy gz n start hterm hrf).2 out).2 hgo
    exact kernelOutput_of_run arith kernel start hrun hdone

end Model
