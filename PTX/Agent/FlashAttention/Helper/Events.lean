import Agent.FlashAttention.Helper.Block
--- AGENT
namespace FA
open Instr
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

variable {gx gy e : Nat} {K : List Instr} {ar : Arith} {P : Params} {k : BlockId gx gy 108}
  {c d : Config 4} {w : Fin 4} {lg : List (Event 4)}
section
variable {n : Nat}
theorem events_char (c : Config n) (w : Fin n) (i : Instr) (hk : K[(c.pos w).pc]? = some i)
    (f : Event n) (hf : f ∈ warpEvents ar K w c) :
    f.warp = w ∧ f.closed = false ∧ i.lanes (c.block.view w).warp (fun _ => true) f.lane = true ∧
      f.access ∈ i.core.accesses ar (c.block.view w) f.lane := by
  unfold warpEvents at hf
  split at hf
  · next instr hst hi =>
    rw [hk] at hi; cases hi
    rw [List.mem_flatMap] at hf
    obtain ⟨lane, _, hl⟩ := hf
    split at hl
    · next hact =>
      rw [List.mem_map] at hl
      obtain ⟨a, ha, rfl⟩ := hl
      exact ⟨rfl, rfl, hact, ha⟩
    · simp at hl
  · simp at hf

theorem overlap_isGlobal {r s : Range} (h : r.overlap s) : r.isGlobal = s.isGlobal := by
  cases r <;> cases s <;> simp [Range.overlap, Range.hasShared, Range.hasGlobal, Range.isGlobal] at h ⊢

end

theorem event_get {f : Event 4} (hf : f ∈ warpEvents ar K w c) :
    (c.pos w).status = .running ∧ ∃ i, K[(c.pos w).pc]? = some i := by
  unfold warpEvents at hf;split at hf
  · next i h hk => exact ⟨h,_,hk⟩
  · simp at hf

theorem stay (hs : stepWarp ar K w c = some d) {v : Fin 4} (h : Bar K c v) : Bar K d v := by
  by_cases hr : (c.pos w).status = .running
  · rw [stepWarp_running c w hr] at hs
    by_cases hv : v = w
    · subst v;rw [warpStep_sync h (control_bar ..)] at hs;cases hs
      simpa [Bar,Config.setWarp] using h
    · obtain ⟨⟨p,s⟩,_,rfl⟩ := Option.map_eq_some_iff.mp hs
      simpa [Bar,Config.setWarp,hv] using h
  · rw [stepWarp_not_running c w hr] at hs;cases hs;exact h

namespace Witness
variable (C : Witness K)
theorem event (hi : C.WI ar P k e c) (hb : Layout P gx gy)
    {f : Event 4} (hf : f ∈ warpEvents ar K w c) :
    f.warp = w ∧ ¬ Bar K c w ∧ ∃ red, GoodAcc (ctx ar P k w) e f.lane f.access red ∧
    (∀ g ∈ warpEvents ar K w c, GoodAcc (ctx ar P k w) e g.lane g.access red ∧
      (red = true → f.lane.val/4 = g.lane.val/4 →
        f.access.kind = .store ∧ g.access.kind = .store ∧ f.access.data = g.access.data)) ∧
    ∀ d, stepWarp ar K w c = some d →
      (red = true → Bar K d w) ∧
      (∀ x, x ∈ (aq (c.block.async w f.lane)).all → x ∈ (aq (d.block.async w f.lane)).all →
       ¬ f.access.range.overlap (Range.shared x 16)) := by
  obtain ⟨hr,i,hk⟩ := event_get hf
  obtain ⟨hw,_,_,ha⟩ := events_char _ _ _ hk f hf
  obtain ⟨red,hl,hb'⟩ := C.site (hi w).1 (bound hb) hk
  rcases (basic_control (basic_get C.basicK hk) (c.block.view w).warp).2.2.2.2 with hn|⟨he,hc⟩
  · have hh : ∀ j, noAcc j = true → j.accesses ar (c.block.view w) f.lane = [] := by
      intro j hj;cases j <;> first | rfl | simp [noAcc] at hj
    rw [hh _ hn] at ha;cases ha
  have ho := ((hl.1 f.lane).2 _ ha).2
  refine ⟨hw,?_,red,ho.1,?_,?_⟩
  · intro hh;unfold Bar at hh;rw [hh] at hk;cases hk;rw [control_bar] at hc;cases hc
  · intro g hg
    have hh := (events_char _ _ _ hk _ hg).2.2.2
    exact ⟨((hl.1 g.lane).2 _ hh).2.1,fun h he' => hl.2 h _ _ he' _ _ ha hh⟩
  · intro d hs
    rw [stepWarp_running c w hr,warpStep_next hk hc] at hs
    cases hs
    have hx := ho.2;rw [he] at hx
    simp only [Bar,Config.setWarp,Block.update,ite_true]
    exact ⟨hb',hx⟩

theorem append (hi : C.WI ar P k e c) (hb : Layout P gx gy)
    (hl : LI ar P k K e c lg) (hs : stepWarp ar K w c = some d) :
    LI ar P k K e d (lg ++ warpEvents ar K w c) := by
  intro f hf
  rcases List.mem_append.mp hf with h|h
  · obtain ⟨hg,hx⟩ := hl _ h
    refine ⟨hg,fun h' => ⟨(hx h').1,?_⟩⟩
    rcases (hx h').2 with he|⟨r,hr,hn⟩
    · exact .inl he
    · exact .inr ⟨r,hr,fun h'' => stay hs (hn h'')⟩
  · obtain ⟨hw,_,r,ha,_,hh⟩ := C.event hi hb h
    rw [hw]
    rcases ha with ⟨hg,ha⟩|⟨hg,ha⟩
    · exact ⟨fun _ => ha,by simp [hg]⟩
    · have hk : f.access.kind ≠ .copyLoad := by obtain ⟨_,_,_,_,_,_,hk,_⟩ := ha;exact hk
      exact ⟨by simp [hg],fun _ => ⟨hk,.inr ⟨r,ha,(hh d hs).1⟩⟩⟩

theorem norace (hi : C.WI ar P k e c) (hb : Layout P gx gy)
    (hl : LI ar P k K e c lg) (hs : stepWarp ar K w c = some d) : ¬ raceStep ar K w c d lg := by
  rintro (⟨g,f,hg,hf,⟨ho,hw⟩,hn⟩|⟨f,g,hf,hg,hl',⟨ho,hw⟩,hn⟩|⟨f,v,l,n,x,hf,h1,h2,ho⟩)
  · obtain ⟨he,hn',r,ha,_⟩ := C.event hi hb hf
    have he' := overlap_isGlobal ho
    apply hn
    rcases ha with ⟨h,ha⟩|⟨h,ha⟩
    · obtain ⟨_,_,_,hw',hl',hk⟩ := g_conflict (c:=ctx ar P k g.warp) (d:=ctx ar P k w) (bound hb) (bound hb) rfl ((hl _ hg).1 (he'.trans h)) ha ho hw
      exact .inl ⟨hw'.trans he.symm,hl',by rw [hk];decide⟩
    · obtain ⟨hk,hc|⟨_,hx,hb'⟩⟩ := (hl _ hg).2 (he'.trans h)
      · exact .inr hc
      obtain ⟨hw',hh⟩ := shared_nc (c:=ctx ar P k g.warp) (d:=ctx ar P k w) rfl hx ha ho hw
      change g.warp = w at hw'
      rcases hh with hh|hh
      · exact .inl ⟨hw'.trans he.symm,hh,hk⟩
      · exact (hn' (hw' ▸ hb' hh.1)).elim
  · obtain ⟨_,_,r,ha,hg',_⟩ := C.event hi hb hf
    obtain ⟨ha',hv⟩ := hg' _ hg
    have he := overlap_isGlobal ho
    rcases ha with ⟨h,ha⟩|⟨h,ha⟩ <;> rcases ha' with ⟨h',ha'⟩|⟨h',ha'⟩
    · exact hl' (g_conflict (bound hb) (bound hb) rfl ha ha' ho hw).2.2.2.2.1
    · simp [h,h'] at he
    · simp [h,h'] at he
    · obtain ⟨_,hh⟩ := shared_nc rfl ha ha' ho hw
      obtain ⟨hr,_,hq,he'⟩ := hh.resolve_left hl'
      obtain ⟨h1,h2,h3⟩ := hv hr hq
      exact hn ⟨h1,h2,he',h3⟩
  · obtain ⟨_,_,r,ha,_,hh⟩ := C.event hi hb hf
    rcases ha with ⟨h,_⟩|⟨_,ha⟩
    · have he := overlap_isGlobal ho;rw [h] at he;cases he
    have h1' := aq_open (c.block.async v l) x n h1
    have h2' := aq_open (d.block.async v l) x n h2
    obtain ⟨hw,hl'⟩ := copy_nc (c:=ctx ar P k w) (d:=ctx ar P k v) rfl ha (C.openInv (hi v).1 l h1') ho
    change w = v at hw;subst v;subst l
    exact (hh d hs).2 _ h1' h2' ho
end Witness
end FA
--- AGENT
