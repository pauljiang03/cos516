import Agent.FlashAttention.Helper.Projection

--- AGENT
namespace Pack
open Instr
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option autoImplicit false
variable {a d : Nat} {b : Bool} {i : Instr} {ar : Arith} {s t : State}

theorem back (hc : cut b a = false) (h : (K b)[pos b a]? = some i) : V[a]? = some i := by
  cases hv : V[a]? with
  | some j => rw [look hv hc] at h;exact h
  | none =>
    have hn := List.getElem?_eq_none_iff.mp hv
    rw [vl] at hn
    have hlen : (K b).length = pos b 1767 := by cases b <;> decide +kernel
    have he : (K b).length ≤ pos b a := by rw [hlen];exact pm b _ _ hn
    rw [List.getElem?_eq_none_iff.mpr he] at h
    contradiction

theorem eq_jump {l : Label} (h : EqAt b a s t) (he : (a,l,d) ∈ edges) : EqAt b d s t := by
  refine StEq.mono ?_ h
  intro r hr
  simp [edges] at he
  have : d ≤ 868 ∨ 908 ≤ d := by rcases he with h|h|h|h|h|h <;> omega
  cases b
  · simp [hidden] at hr ⊢
    intro h1 h2
    specialize hr h1 h2
    omega
  · rfl

theorem cache_init (ar : Arith) (s : State) : Ready ar 0 s := by
  refine ⟨by omega,.inl ?_⟩
  intro k _ ha;simp [active] at ha

def sim (b : Bool) (ar : Arith) : FSim ar V (K b) where
  f := pos b
  f_mono := pm b
  f_zero := rfl
  R := fun a s t => EqAt b a s t ∧ Ready ar a s
  R_mem := fun _ _ _ h => ⟨h.1.shared,h.1.global⟩
  R_stable := fun _ _ _ _ _ h => ⟨⟨h.1.lane,rfl,rfl,h.1.async,h.1.params⟩,h.2⟩
  init := fun s =>
    ⟨⟨fun _ => ⟨fun _ _ => rfl,fun _ _ => rfl,rfl,rfl,fun _ _ => rfl⟩,rfl,rfl,rfl,rfl⟩,cache_init ar s⟩
  step := by
    rintro a s t p u ⟨h,hr⟩ hw
    obtain ⟨i,hk,hc⟩ := warpStep_cases hw
    cases hh : cut b a with
    | true =>
      obtain ⟨hp,he⟩ := skip ar h hr hk hh
      have hn := control_plain _ s.warp hp
      rw [warpStep_next hk hn] at hw;cases hw
      exact .inl ⟨rfl,flat hh,he,ready_step hr hk (.inl hn)⟩
    | false =>
      have hb := look hk hh
      have he := ctl h hk
      right
      rcases hc with ⟨hc,rfl,rfl⟩|⟨hc,rfl,rfl⟩|⟨l,d,hc,hf,rfl,rfl⟩|⟨hc,rfl,rfl⟩
      · exact ⟨t,warpStep_stop hb (he ▸ hc),h.shared,h.global,trivial⟩
      · have hi : i = .bar_sync 0 := by
          have h0 : V.all (fun j => !j.isBar || match j with | .bar_sync 0 => true | _ => false) = true := by decide +kernel
          have hj := List.all_eq_true.mp h0 _ (List.mem_of_getElem? hk)
          rw [control_sync_isBar _ _ hc] at hj
          simp only [Bool.not_true,Bool.false_or] at hj
          split at hj <;> first | assumption | contradiction | rfl
        subst i
        exact ⟨t,warpStep_sync hb (he ▸ hc),h.shared,h.global,up hh,same ar h hk,ready_step hr hk (.inr hc)⟩
      · obtain ⟨d',hj⟩ := edge hk (control_jump_core _ _ _ hc)
        obtain ⟨hv,ht⟩ := labels _ hj
        rw [hv] at hf;cases hf
        exact ⟨t,warpStep_jump hb (he ▸ hc) (ht b),h.shared,h.global,eq_jump h hj,ready_jump hr hk hc hj⟩
      · have hn := same ar h hk
        refine ⟨_,?_,hn.shared,hn.global,hn,ready_step hr hk (.inl hc)⟩
        rw [warpStep_next hb (he ▸ hc)]
        simp [up hh]
  prog := by
    rintro a s t ⟨h,hr⟩ hw
    obtain ⟨i,hk⟩ : ∃ i, (K b)[pos b a]? = some i := by
      cases hx : (K b)[pos b a]? with
      | none => simp [warpStep,hx] at hw
      | some i => exact ⟨i,rfl⟩
    cases hc : cut b a with
    | true =>
      have hl : a < V.length := by
        rw [vl];cases b <;> simp [cut,cold,hot] at hc <;> omega
      have he := List.getElem?_eq_getElem hl
      rw [warpStep_next he (control_plain _ _ (skip ar h hr he hc).1)];simp
    | false =>
      have hv := back hc hk
      have ht := ctl h hv
      cases hx : i.control t.warp with
      | none => simp [warpStep,hk,hx] at hw
      | some q =>
        have hs := ht.trans hx
        cases q with
        | next => rw [warpStep_next hv hs];simp
        | stop => rw [warpStep_stop hv hs];simp
        | sync => rw [warpStep_sync hv hs];simp
        | jump l =>
          obtain ⟨d,hj⟩ := edge hv (control_jump_core _ _ _ hs)
          rw [warpStep_jump hv hs (labels _ hj).1];simp
end Pack
--- AGENT
