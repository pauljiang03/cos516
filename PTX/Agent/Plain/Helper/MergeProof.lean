--- AGENT
import Agent.Plain.Helper.Exchange
import Agent.Plain.Helper.Simulation
import Agent.Plain.Helper.WideSim

/-!
The merged kernel and A need not schedule the same warp at the same time.
If a merged warp crosses the deleted barrier before another warp arrives,
the reverse simulation advances the remaining A warps to that barrier.
Their local steps are saved in Path and replayed by the merged schedule.
Shared memory stays unchanged in this window, and global memory may change
arbitrarily in other blocks. No launch or initial memory restriction is used.
-/
set_option maxRecDepth 100000
set_option autoImplicit false
namespace Merge
variable {ar : Arith} {gx gy gz n : Nat}
  {a b : GridConfig gx gy gz n} {k : BlockId gx gy gz} {w : Fin n}

structure GR (ar : Arith) (a b : GridConfig gx gy gz n) : Prop where
  inv : (T ar).GJ a
  mem : a.grid.global = b.grid.global
  block : ∀ k, Rel ar (a.view k) (b.view k)

theorem init (ar : Arith) (g : Grid gx gy gz n) : GR ar (.start g) (.start g) :=
  ⟨fun k => (T ar).start_J (g.view k),rfl,fun _ => ⟨rfl,rfl,fun _ => Link.exact' rfl rfl⟩⟩

theorem GR.done (h : GR ar a b) : a.done ↔ b.done :=
  ⟨fun hd k w => ((h.block k).done w).mpr (hd k w),fun hd k w => ((h.block k).done w).mp (hd k w)⟩

theorem GR.set (h : GR ar a b) {u v : Config n} (he : Rel ar u v)
    (hj : (T ar).GJ (a.setBlock k u)) (hu : u.block.params = a.grid.params)
    (hv : v.block.params = b.grid.params) : GR ar (a.setBlock k u) (b.setBlock k v) := by
  refine ⟨hj,he.gm,fun j => ?_⟩
  by_cases e : j = k
  · subst j
    rw [view_setBlock_self _ _ _ hu,view_setBlock_self _ _ _ hv]; exact he
  · rw [view_setBlock_ne _ _ _ _ e,view_setBlock_ne _ _ _ _ e,he.gm]
    exact (h.block j).global _

theorem GR.left (h : GR ar a b) {u : Config n} (he : Rel ar u (b.view k))
    (hj : (T ar).GJ (a.setBlock k u)) (hu : u.block.params = a.grid.params) :
    GR ar (a.setBlock k u) b := by
  have eq := h.set he hj hu rfl
  rw [setBlock_view] at eq; exact eq

theorem GR.right (h : GR ar a b) {v : Config n} (he : Rel ar (a.view k) v)
    (hv : v.block.params = b.grid.params) : GR ar a (b.setBlock k v) := by
  have eq := h.set (k := k) he (by rw [setBlock_view]; exact h.inv) rfl hv
  rw [setBlock_view] at eq; exact eq

theorem releaseJ {c : Config n} (h : (T ar).J c) : c.release = c := by
  rcases h.2 with ⟨w,hw⟩ | hd
  · exact no_release hw
  · apply release_of_not
    cases hb : c.atBarrier with
    | false => rfl
    | true =>
      obtain ⟨⟨w,hw⟩,_⟩ := (atBarrier_iff _).mp hb
      rw [hd] at hw; cases hw

/-- Consume any outstanding work for the selected warp before matching a step of A. -/
theorem forwardAux {u : Config n} (he : stepWarp ar plainGemm w (a.view k) = some u)
    (hr : ((a.view k).pos w).status = .running) (hj : (T ar).GJ (a.setBlock k u.release)) :
    ∀ m (b : GridConfig gx gy gz n), GR ar a b →
      Path ar m ((b.view k).pos w) ((b.view k).block.view w)
        (norm ((a.view k).pos w)) ((a.view k).block.view w) →
      (0 < m → stall (a.view k) ∨ due ((a.view k).pos w)) →
      ∃ sch b', runGrid ar merged sch b = some b' ∧ GR ar (a.setBlock k u.release) b' := by
  intro m
  induction m with
  | zero =>
    intro b h hp _
    obtain ⟨eq,es⟩ := hp.zero
    obtain ⟨v,hv,r⟩ := (h.block k).matching (h.inv k) hr eq es he
    exact ⟨[(k,w)],_,by simp [runGrid,hv],h.set r hj (step_release_params he) (step_release_params hv)⟩
  | succ m ih =>
    intro b h hp hs
    obtain ⟨v,hv,r,tail⟩ := (h.block k).consume hp (hs (by omega))
    have pv := step_release_params hv
    obtain ⟨sch,b',hb,h'⟩ := ih _ (h.right r pv) (by rw [view_setBlock_self _ _ _ pv];exact tail)
      (fun _ => hs (by omega))
    exact ⟨(k,w)::sch,b',by simp only [runGrid,hv,Option.bind_some]; exact hb,h'⟩

theorem forwardStep (h : GR ar a b) {u : Config n}
    (he : stepWarp ar plainGemm w (a.view k) = some u) :
    ∃ sch b', runGrid ar merged sch b = some b' ∧ GR ar (a.setBlock k u.release) b' := by
  by_cases hr : ((a.view k).pos w).status = .running
  · obtain ⟨v,hv,hj,_⟩ := (T ar).gstep a h.inv k w
    rw [he] at hv; cases hv
    obtain ⟨m,hp,hs⟩ := (h.block k).warp w
    exact forwardAux he hr hj m b h hp hs
  · rw [stepWarp_not_running _ _ hr] at he; cases he
    rw [releaseJ (h.inv k),setBlock_view]
    exact ⟨[],_,rfl,h⟩

/-- Reverse simulation. Each postponed request decreases A's block termination measure. -/
theorem backwardStep (k : BlockId gx gy gz) (w : Fin n) (b : GridConfig gx gy gz n) :
    ∀ m (a : GridConfig gx gy gz n), GR ar a b → (T ar).M (a.view k) ≤ m →
    ∃ sch a' v, runGrid ar plainGemm sch a = some a' ∧ stepWarp ar merged w (b.view k) = some v ∧
      GR ar a' (b.setBlock k v.release) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro a h hm
    have r := h.block k
    have j := h.inv k
    by_cases hr : ((b.view k).pos w).status = .running
    · obtain ⟨d,hp,hs⟩ := r.warp w
      cases d with
      | succ d =>
        obtain ⟨v,hv,r',_⟩ := r.consume hp (hs (by omega))
        exact ⟨[],a,v,rfl,hv,h.right r' (step_release_params hv)⟩
      | zero =>
        obtain ⟨eq,es⟩ := hp.zero
        by_cases run : ((a.view k).pos w).status = .running
        · obtain ⟨u,hu,hj,_⟩ := (T ar).gstep a h.inv k w
          obtain ⟨v,hv,r'⟩ := r.matching j run eq es hu
          exact ⟨[(k,w)],_,v,by simp [runGrid,hu],hv,
            h.set r' hj (step_release_params hu) (step_release_params hv)⟩
        · have hg : gate ((a.view k).pos w) := by
            apply Classical.byContradiction; intro hn
            rw [eq,norm,ite_eq_right hn] at hr; exact run hr
          rcases j.2 with ⟨z,hz⟩|hd
          · obtain ⟨u,hu,hj,_,lt⟩ := (T ar).gstep a h.inv k z
            have r' := r.rush j ⟨w,hg⟩ hz hu
            obtain ⟨sch,a',v,ha,hv,h'⟩ := ih _ (Nat.lt_of_lt_of_le (lt hz) hm) _
              (h.left r' hj (step_release_params hu)) (Nat.le_refl _)
            exact ⟨(k,z)::sch,a',v,by simp only [runGrid,hu,Option.bind_some];exact ha,hv,h'⟩
          · have hw := hd w; rw [hg.1] at hw; cases hw
    · refine ⟨[],a,b.view k,rfl,stepWarp_not_running _ _ hr,?_⟩
      rw [r.idle j,setBlock_view]; exact h

theorem forward (sched : List (BlockId gx gy gz × Fin n)) :
    ∀ (a b a' : GridConfig gx gy gz n), GR ar a b →
    runGrid ar plainGemm sched a = some a' →
    ∃ sch b', runGrid ar merged sch b = some b' ∧ GR ar a' b' := by
  induction sched with
  | nil =>
    intro a b a' h he
    cases he; exact ⟨[],b,rfl,h⟩
  | cons x xs ih =>
    intro a b a' h he
    obtain ⟨k,w⟩ := x
    simp only [runGrid] at he
    cases hu : stepWarp ar plainGemm w (a.view k) with
    | none => rw [hu] at he; cases he
    | some u =>
      rw [hu] at he
      obtain ⟨s,c,hc,h'⟩ := forwardStep h hu
      obtain ⟨t,d,hd,h''⟩ := ih _ c a' h' he
      exact ⟨s++t,d,by rw [runGrid_append,hc];exact hd,h''⟩

theorem backward (sched : List (BlockId gx gy gz × Fin n)) :
    ∀ (a b : GridConfig gx gy gz n), GR ar a b →
    ∃ sch a' b', runGrid ar plainGemm sch a = some a' ∧ runGrid ar merged sched b = some b' ∧
      GR ar a' b' := by
  induction sched with
  | nil => exact fun a b h => ⟨[],a,b,rfl,rfl,h⟩
  | cons x xs ih =>
    intro a b h
    obtain ⟨k,w⟩ := x
    obtain ⟨s,c,v,hc,hv,h'⟩ := backwardStep k w b _ a h (Nat.le_refl _)
    obtain ⟨t,d,e,hd,he,h''⟩ := ih _ _ h'
    exact ⟨s++t,d,e,by rw [runGrid_append,hc];exact hd,by simp only [runGrid,hv,Option.bind_some];exact he,h''⟩

theorem mergedTerm (ar : Arith) (g : Grid gx gy gz n) : gridTerminates ar merged g := by
  intro sched
  obtain ⟨sch,a,b,ha,hb,h⟩ := backward sched _ _ (init ar g)
  obtain ⟨more,a',hc,hd⟩ := (T ar).gterminates g sch
  rw [runGrid_append,ha] at hc
  obtain ⟨s,b',he,h'⟩ := forward more _ _ _ h hc
  exact ⟨s,b',by rw [runGrid_append,hb];exact he,h'.done.mp hd⟩

theorem mergedEquiv : gridEquiv gx gy gz n plainGemm merged := by
  intro ar g
  refine ⟨⟨fun _ => mergedTerm ar g,fun _ => (T ar).gterminates g⟩,fun out => ⟨?_,?_⟩⟩
  · rintro ⟨f,⟨sch,a,ha,hd,rfl⟩,ho⟩
    obtain ⟨s,b,hb,h⟩ := forward sch _ _ _ (init ar g) ha
    exact ⟨b.grid,⟨s,b,hb,h.done.mp hd,rfl⟩,h.mem.symm.trans ho⟩
  · rintro ⟨f,⟨sch,b,hb,hd,rfl⟩,ho⟩
    obtain ⟨s,a,c,ha,hc,h⟩ := backward sch _ _ (init ar g)
    rw [hb] at hc; cases hc
    exact ⟨a.grid,⟨s,a,ha,h.done.mpr hd,rfl⟩,h.mem.trans ho⟩
end Merge

theorem plainGemm_equiv' : Equivalent plainGemmB := by
  intro gx gy gz n ar g
  have h := Merge.mergedEquiv ar g
  have t := FSim.gridEquiv OPT.simB gx gy gz n Merge.mergedTerm ar g
  have tp : ∀ ar (g : Grid gx gy gz n), gridTerminates ar Ring.packed g :=
    fun ar g => (FSim.gridEquiv OPT.simB gx gy gz n Merge.mergedTerm ar g).1.mp (Merge.mergedTerm ar g)
  have u := FSim.gridEquiv Ring.simulation gx gy gz n tp
  have tm : ∀ ar (g : Grid gx gy gz n), gridTerminates ar Ring.masked g :=
    fun ar g => (u ar g).1.mp (tp ar g)
  have w := FSim.gridEquiv WAddress.simulation gx gy gz n tm
  have v := FSim.gridEquiv CopyMask.simulation gx gy gz n
    (fun ar g => (w ar g).1.mp (tm ar g)) ar g
  exact ⟨h.1.trans (t.1.trans ((u ar g).1.trans ((w ar g).1.trans v.1))),
    fun out => (h.2 out).trans ((t.2 out).trans
      (((u ar g).2 out).trans (((w ar g).2 out).trans (v.2 out))))⟩

theorem plainGemmB_terminates' : TerminatesB plainGemmB := fun ar gx gy gz n start hv =>
  ((plainGemm_equiv' gx gy gz n ar start).1).1 (plainGemm_terminates' ar gx gy gz n start hv)
--- AGENT
