--- AGENT
import Agent.Plain.Helper.ReadWindow
set_option maxRecDepth 100000
set_option autoImplicit false
namespace Merge
variable {ar : Arith} {n : Nat}

/-- A pending step may read shared memory. It leaves both memories intact
and can execute under any intervening change to global memory. -/
structure Local (ar : Arith) (p : Pos) (s : State) (q : Pos) (t : State) : Prop where
  src : p.status = .running
  dst : q.status = .running
  sh : t.shared = s.shared
  gm : t.global = s.global
  run : ∀ g, warpStep ar merged p.pc (gl s g) = some (q,gl t g)

theorem Local.now {p q : Pos} {s t : State} (h : Local ar p s q t) :
    warpStep ar merged p.pc s = some (q,t) := by
  have ht := h.run s.global
  have hg : gl t s.global = t := by rw [← h.gm]; rfl
  rw [hg] at ht; exact ht

inductive Path (ar : Arith) : Nat → Pos → State → Pos → State → Prop
  | nil (p s) : Path ar 0 p s p s
  | cons {m p s u r q t} : Local ar p s u r → Path ar m u r q t → Path ar (m+1) p s q t

namespace Path
variable {m : Nat} {p q u : Pos} {s t r : State}

theorem snoc (h : Path ar m p s q t) (e : Local ar q t u r) :
    Path ar (m+1) p s u r := by
  induction h with
  | nil => exact .cons e (.nil _ _)
  | cons x _ ih => exact .cons x (ih e)

theorem global (h : Path ar m p s q t) (g : GlobalMem) :
    Path ar m p (gl s g) q (gl t g) := by
  induction h with
  | nil => exact .nil _ _
  | cons x _ ih => exact .cons (r := gl _ g) ⟨x.src,x.dst,x.sh,rfl,x.run⟩ ih

theorem status (h : Path ar m p s q t) : p.status = q.status := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact x.src.trans (x.dst.symm.trans ih)

theorem positive (h : Path ar m p s q t) (i : 0 < m) : q.status = .running := by
  cases h with
  | nil => omega
  | cons x y => exact y.status.symm.trans x.dst

theorem zero (h : Path ar 0 p s q t) : p = q ∧ s = t := by
  cases h; exact ⟨rfl,rfl⟩
end Path

def Link (ar : Arith) (wait : Prop) (p : Pos) (s : State) (q : Pos) (t : State) :=
  ∃ m, Path ar m q t (norm p) s ∧ (0 < m → wait ∨ due p)

namespace Link
variable {p q : Pos} {s t : State} {u v : Prop}
theorem exact' (hp : q = norm p) (hs : t = s) : Link ar u p s q t := by
  subst q; subst t; exact ⟨0,.nil _ _,by omega⟩
theorem mono (h : Link ar u p s q t) (e : u → v) : Link ar v p s q t := by
  obtain ⟨m,h,b⟩ := h; exact ⟨m,h,fun i => (b i).imp_left e⟩
theorem status (h : Link ar u p s q t) : q.status = (norm p).status := by
  obtain ⟨_,h,_⟩ := h; exact h.status
theorem flat (h : Link ar u p s q t) (hu : ¬ u) (hd : ¬ due p) : q = norm p ∧ t = s := by
  obtain ⟨m,h,b⟩ := h
  cases m with
  | zero => exact h.zero
  | succ _ => exact absurd ((b (by omega)).resolve_left hu) hd
theorem global (h : Link ar u p s q t) (g : GlobalMem) :
    Link ar u p (gl s g) q (gl t g) := by
  obtain ⟨m,h,b⟩ := h; exact ⟨m,h.global g,b⟩
end Link

structure Rel (ar : Arith) (a b : Config n) : Prop where
  sh : a.block.shared = b.block.shared
  gm : a.block.global = b.block.global
  warp : ∀ w, Link ar (stall a) (a.pos w) (a.block.view w) (b.pos w) (b.block.view w)

variable {a b : Config n}

theorem Rel.global (h : Rel ar a b) (g : GlobalMem) : Rel ar (a.withGlobal g) (b.withGlobal g) :=
  ⟨h.sh,rfl,fun w => (h.warp w).global g⟩

theorem Rel.done (h : Rel ar a b) (w : Fin n) :
    (b.pos w).status = .done ↔ (a.pos w).status = .done := by
  rw [(h.warp w).status,norm_done]

theorem Rel.gate_run (h : Rel ar a b) {w : Fin n} (hw : gate (a.pos w)) :
    (b.pos w).status = .running := by rw [(h.warp w).status,norm_gate hw]

theorem no_release {c : Config n} {w : Fin n} (h : (c.pos w).status = .running) :
    c.release = c := release_of_not _ (FSim.not_atBarrier_of_running c w h)

theorem Rel.releaseLeft (h : Rel ar a b) (hs : stall a) : Rel ar a.release b := by
  cases ha : a.atBarrier with
  | false => rw [release_of_not a ha]; exact h
  | true =>
    obtain ⟨v,hv⟩ := hs
    obtain ⟨_,hr,he⟩ := (atBarrier_iff _).mp ha
    refine ⟨by rw [release_block]; exact h.sh, by rw [release_block]; exact h.gm,fun w => ?_⟩
    rw [release_block,release_pos_of a ha w]
    obtain ⟨m,hp,_⟩ := h.warp w
    cases hw : (a.pos w).status with
    | running => exact absurd hw (hr w)
    | waiting =>
      have hg : gate (a.pos w) := ⟨hw,(he w v hw hv.1).trans hv.2⟩
      rw [norm_gate hg] at hp
      simp only [ite_true,hg.2]
      exact ⟨m,hp,fun _ => Or.inr ⟨rfl,rfl⟩⟩
    | done =>
      have hn : norm (a.pos w) = a.pos w := by simp [norm,gate,hw]
      simp only [reduceCtorEq,ite_false]
      refine ⟨m,hp,fun i => ?_⟩
      have h1 := hp.positive i
      rw [hn,hw] at h1; cases h1

theorem Rel.release (h : Rel ar a b) : Rel ar a.release b.release := by
  by_cases hs : stall a
  · obtain ⟨v,hv⟩ := hs
    rw [no_release (h.gate_run hv)]
    exact h.releaseLeft ⟨v,hv⟩
  have hn : ∀ w, norm (a.pos w) = a.pos w := fun w => ite_eq_right fun hw => hs ⟨w,hw⟩
  have hst : ∀ w, (b.pos w).status = (a.pos w).status := fun w => by rw [(h.warp w).status,hn]
  have he : ∀ w, (a.pos w).status = .waiting → b.pos w = a.pos w := by
    intro w hw
    rw [((h.warp w).flat hs (by simp [due,hw])).1,hn]
  have eq : a.atBarrier = true ↔ b.atBarrier = true := by
    rw [atBarrier_iff,atBarrier_iff]
    simp only [hst]
    constructor <;> rintro ⟨x,y,z⟩ <;> refine ⟨x,y,fun v w hv hw => ?_⟩
    · rw [he v hv,he w hw,z v w hv hw]
    · simpa only [he v hv,he w hw] using z v w hv hw
  by_cases ha : a.atBarrier = true
  · have hb := eq.mp ha
    refine ⟨by rw [release_block,release_block]; exact h.sh,by rw [release_block,release_block]; exact h.gm,fun w => ?_⟩
    have hd : ¬ due (a.pos w) := fun e => (atBarrier_iff _ |>.mp ha).2.1 w e.1
    obtain ⟨ep,es⟩ := (h.warp w).flat hs hd
    rw [hn] at ep
    rw [release_pos_of a ha w,release_pos_of b hb w,release_block,release_block,ep]
    refine Link.exact' ?_ es
    split
    · rfl
    · exact (hn w).symm
  · rw [release_of_not a (by simpa using ha),release_of_not b (by simpa using mt eq.mpr ha)]
    exact h

theorem Rel.idle (h : Rel ar a b) (j : (T ar).J a) : b.release = b := by
  rcases j.2 with ⟨w,hw⟩|hd
  · apply no_release (w := w); rw [(h.warp w).status,norm_run hw,hw]
  · apply release_of_not
    cases hb : b.atBarrier with
    | false => rfl
    | true =>
      obtain ⟨⟨w,hw⟩,_⟩ := (atBarrier_iff _).mp hb
      rw [(h.done w).mpr (hd w)] at hw; cases hw
end Merge
--- AGENT
