--- AGENT
import Agent.Plain.Helper.Deferred
import Agent.Plain.Helper.RaceLib
set_option maxRecDepth 100000
set_option autoImplicit false
namespace Merge
variable {ar : Arith} {n : Nat} {a b : Config n} {w : Fin n} {p q : Pos} {s t : State}

theorem boundAt (j : (T ar).J a) (hr : (a.pos w).status = .running) :
    Bound (a.pos w).pc (a.block.view w) := by
  obtain ⟨⟨E,h⟩,_⟩ := j
  have hh := h w
  simp only [TCert.WJ,hr] at hh
  exact hh.1.2

theorem stalled_step (j : (T ar).J a) (hs : stall a) (hr : (a.pos w).status = .running)
    (hw : warpStep ar plainGemm (a.pos w).pc (a.block.view w) = some (p,t)) :
    Local ar (norm (a.pos w)) (a.block.view w) (norm p) t := by
  have hb := boundAt j hr
  have hz := zone j (.inl hs) hr
  obtain ⟨sh,gm,eff⟩ := read_eff hz hb hw
  rw [norm_run hr]
  refine ⟨hr,?_,sh,gm,fun g => mirror (s := gl (a.block.view w) g) hb (eff g)⟩
  cases hp : p.status with
  | running => rw [norm_run hp,hp]
  | waiting =>
    obtain ⟨v,hv⟩ := hs
    obtain ⟨⟨E,he⟩,_⟩ := j
    have hv' := he v
    have hw' := he w
    simp only [TCert.WJ,hr] at hw'
    simp only [TCert.WJ,hv.1] at hv'
    obtain ⟨ep,_,sync⟩ := warpStep_waiting hw hp
    have eq := (T ar).align _ _ _ _ hw'.1 hv'.1 rfl sync hv'.2.2 (hw'.2.trans hv'.2.1.symm)
    rw [norm_gate ⟨hp,ep.trans (eq.trans hv.2)⟩]
  | done =>
    obtain ⟨i,hk,hc⟩ := warpStep_cases hw
    have hn : RaceLib.isRet i = false := by
      have h : allIdx (fun x y => !decide (region x) || !RaceLib.isRet y) 0 plainGemm = true :=
        by decide +kernel
      simpa [hz] using allIdx_get plainGemm 0 h (a.pos w).pc i hk
    rcases hc with ⟨e,_,_⟩|⟨_,rfl,_⟩|⟨_,_,_,_,rfl,_⟩|⟨_,rfl,_⟩
    · rw [RaceLib.control_stop _ _ e] at hn; cases hn
    all_goals cases hp

theorem stall_keep (hr : (a.pos w).status = .running) (p : Pos) (t : State) :
    stall a → stall (a.setWarp w p t) := by
  rintro ⟨v,hv⟩
  have ne : v ≠ w := by rintro rfl; have := hv.1; rw [hr] at this; cases this
  exact ⟨v,by rw [pos_setWarp_ne _ _ _ _ _ ne];exact hv⟩

/-- Let another warp of A finish a local step while a warp is blocked at the erased barrier. -/
theorem Rel.rush (h : Rel ar a b) (j : (T ar).J a) (hs : stall a)
    (hr : (a.pos w).status = .running) {a' : Config n} (he : stepWarp ar plainGemm w a = some a') :
    Rel ar a'.release b := by
  rw [stepWarp_running _ _ hr] at he
  obtain ⟨⟨p,t⟩,hw,rfl⟩ := Option.map_eq_some_iff.mp he
  have e := stalled_step j hs hr hw
  have hs' := stall_keep hr p t hs
  refine Rel.releaseLeft ⟨e.sh.trans h.sh,e.gm.trans h.gm,fun v => ?_⟩ hs'
  by_cases hv : v = w
  · subst v
    rw [pos_setWarp_self,view_setWarp_self _ _ _ _ (warpStep_params hw)]
    obtain ⟨m,path,_⟩ := h.warp w
    exact ⟨m+1,path.snoc e,fun _ => .inl hs'⟩
  · rw [pos_setWarp_ne _ _ _ _ _ hv,view_setWarp_ne _ _ _ _ _ hv,e.sh,e.gm]
    exact (h.warp v).mono (fun _ => hs')

/-- When the active warp agrees, execute the same instruction in both kernels. -/
theorem Rel.matching (h : Rel ar a b) (j : (T ar).J a)
    (hr : (a.pos w).status = .running) (ep : b.pos w = norm (a.pos w))
    (es : b.block.view w = a.block.view w)
    {a' : Config n} (he : stepWarp ar plainGemm w a = some a') :
    ∃ b', stepWarp ar merged w b = some b' ∧ Rel ar a'.release b'.release := by
  rw [stepWarp_running _ _ hr] at he
  obtain ⟨⟨p,t⟩,hw,rfl⟩ := Option.map_eq_some_iff.mp he
  have hb := boundAt j hr
  rw [norm_run hr] at ep
  have hr' : (b.pos w).status = .running := by rw [ep,hr]
  refine ⟨b.setWarp w (norm p) t,?_,Rel.release ⟨rfl,rfl,fun v => ?_⟩⟩
  · rw [stepWarp_running _ _ hr',ep,es,mirror hb hw]; rfl
  · by_cases hv : v = w
    · subst v
      have ht : t.params = b.block.params := (warpStep_params hw).trans (congrArg State.params es.symm)
      rw [pos_setWarp_self,pos_setWarp_self,view_setWarp_self _ _ _ _ (warpStep_params hw),
        view_setWarp_self _ _ _ _ ht]
      exact Link.exact' rfl rfl
    · rw [pos_setWarp_ne _ _ _ _ _ hv,view_setWarp_ne _ _ _ _ _ hv,
        pos_setWarp_ne _ _ _ _ _ hv,view_setWarp_ne _ _ _ _ _ hv]
      by_cases hh : busy a
      · obtain ⟨sh,gm,_⟩ := read_eff (zone j hh hr) hb hw
        rw [sh,gm]
        have eq : ({ b.block.view v with shared := (a.block.view w).shared, global := (a.block.view w).global } : State) = b.block.view v := by
          change ({ b.block.view v with shared := a.block.shared,global := a.block.global } : State) = _
          rw [h.sh,h.gm]; rfl
        rw [eq]
        exact (h.warp v).mono (stall_keep hr p t)
      · obtain ⟨hp,hv'⟩ := (h.warp v).flat (fun x => hh (.inl x)) (fun x => hh (.inr ⟨v,x⟩))
        exact Link.exact' hp (by rw [hv'])

theorem Path.head {m : Nat} (h : Path ar (m+1) p s q t) :
    ∃ u r, Local ar p s u r ∧ Path ar m u r q t := by
  cases h with
  | cons e f => exact ⟨_,_,e,f⟩

/-- Replay one deferred step in the merged kernel. -/
theorem Rel.consume (h : Rel ar a b) {m : Nat}
    (hp : Path ar (m+1) (b.pos w) (b.block.view w) (norm (a.pos w)) (a.block.view w))
    (hs : stall a ∨ due (a.pos w)) :
    ∃ b', stepWarp ar merged w b = some b' ∧ Rel ar a b'.release ∧
      Path ar m (b'.release.pos w) (b'.release.block.view w) (norm (a.pos w)) (a.block.view w) := by
  obtain ⟨q,t,e,tail⟩ := hp.head
  have ht : t.params = b.block.params := warpStep_params e.now
  refine ⟨b.setWarp w q t,?_,?_⟩
  · rw [stepWarp_running _ _ e.src,e.now]; rfl
  · rw [no_release (w := w) (by rw [pos_setWarp_self]; exact e.dst)]
    refine ⟨⟨h.sh.trans e.sh.symm,h.gm.trans e.gm.symm,fun v => ?_⟩,?_⟩
    · by_cases hv : v = w
      · subst v
        rw [pos_setWarp_self,view_setWarp_self _ _ _ _ ht]
        exact ⟨m,tail,fun _ => hs⟩
      · rw [pos_setWarp_ne _ _ _ _ _ hv,view_setWarp_ne _ _ _ _ _ hv,e.sh,e.gm]
        exact h.warp v
    · rw [pos_setWarp_self,view_setWarp_self _ _ _ _ ht]
      exact tail
end Merge
--- AGENT
