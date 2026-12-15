import Agent.FlashAttention.Helper.Site
--- AGENT
namespace FA
open TA Instr
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

variable {c : Ctx} {gx gy a : Nat} {s : State}
def Fresh (a j : Nat) : Prop := mark a j < 32 ∧ mark a j ∉ (seqQ a j).all
instance (a j : Nat) : Decidable (Fresh a j) := by unfold Fresh; infer_instance

theorem copy_slot (r : Reach c a s) (ha : a ≤ 1866) (hf : phaseAt a = 0 ∨ phaseAt a = 12)
    (hr : redAt a = false) (l : Fin 32) (x : Access) (k : Nat)
    (hk : k < 32) (he : x.range = .shared (slot (tid c.w l) k) 16)
    (hal : x.align = 16 ∨ x.align = 1) (hx : x.kind ≠ .copyLoad) :
    x.safe (flashRule.launch gx gy 108 c.p) ∧ GoodAcc c (epoch a s) l x (redAt a) := by
  obtain ⟨h1,h2,h3,_⟩ := slot_prop (tl c.w l) hk
  have hs : Stamp c.p (epoch a s) 0 0 := by
    have h := stamp_at r ha
    rcases hf with h'|h' <;> rw [h'] at h <;> exact h
  refine ⟨?_,.inr ⟨by rw [he];rfl,0,0,_,16,hs,he,hx,?_,by rw [hr];decide⟩⟩
  · unfold Access.safe; rw [he]
    exact ⟨by rcases hal with h|h <;> rw [h] <;> omega, Nat.le_trans h2 (show 65536 ≤ 81920 by decide)⟩
  · exact ⟨h1,.inr rfl,by omega,.inl ⟨h2,rfl,.inl ⟨rfl,h3⟩⟩⟩

theorem cp_site (r : Reach c a s) (h : Bound c gx gy) (ha : a ≤ 1863)
    (hf : phaseAt a = 0 ∨ phaseAt a = 12) (hr : redAt a = false)
    (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[a]? = some (cp_async_cg_shared_global d src z))
    (hm : ∀ j : Fin 2, Fresh a j.val)
    (hi : Nat) (hi' : hi < 3)
    (hg : ∀ l, AtG c hi (tid c.w l) (src.read (s.warp l).r64))
    (hz : ∀ l, (z.read (s.warp l).r32).toNat ≤ 16) :
    Site c gx gy a s (cp_async_cg_shared_global d src z) := by
  refine ⟨fun l => ⟨hz l,?_⟩, by simp [hr]⟩
  intro x hx
  simp only [Instr.accesses,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · obtain ⟨hs,hgl,hg'⟩ := global_ok h l (copySource src z s l) _ _ _
      (Nat.le_of_lt hi') (hg l) rfl (Nat.min_le_right ..) rfl (by change false = true ↔ _;simp;omega) (by intro;omega)
    exact ⟨hs,.inl ⟨hgl,hg'⟩,by simp [copySource,Range.overlap,Range.hasShared,Range.hasGlobal]⟩
  · obtain ⟨j,hj,hj',hq⟩ := queue r l
    have hd := dest r l d src z hk
    rw [←hj' ha] at hd
    obtain ⟨hl,hn⟩ := hm ⟨j,hj⟩
    have he : (startCopy d src z s l).issue.range = Range.shared (slot (tid c.w l) (mark a j)) 16 := by
      change Range.shared (d.read (s.warp l).r32) 16 = _;rw [hd]
    obtain ⟨hs,hg'⟩ := copy_slot (gx:=gx) (gy:=gy) r (by omega) hf hr l _ _ hl he (.inl rfl) (by intro h; cases h)
    refine ⟨hs,hg',?_⟩
    intro y hy _ ho
    rw [he] at ho
    rw [hq,map_all,List.mem_map] at hy
    obtain ⟨k,hk',rfl⟩ := hy
    have hv := slot_apart (tl _ _) hl (seq_bound hj hk').1 ho
    exact hn (hv.symm ▸ hk')

def WGood (a n j : Nat) := ∀ k ∈ (seqQ a j).done n, k < 32 ∧ k ∉ ((seqQ a j).wait n).all
theorem wait_site (r : Reach c a s) (ha : a ≤ 1866) (hf : phaseAt a = 0)
    (hr : redAt a = false) (n : Nat) (hm : ∀ j : Fin 2, WGood a n j.val) :
    Site c gx gy a s (cp_async_wait_group n) := by
  refine ⟨fun l => ⟨trivial,?_⟩, by simp [hr]⟩
  intro x hx
  change x ∈ ((s.async l).done n).map AsyncCopy.complete at hx
  obtain ⟨cp,hcp,rfl⟩ := List.mem_map.mp hx
  have hv : cp.dst ∈ (aq (s.async l)).done n := by rw [aq_done];exact List.mem_map_of_mem hcp
  obtain ⟨j,hj,_,hq⟩ := queue r l
  rw [hq,map_done,List.mem_map] at hv
  obtain ⟨k,hk,he⟩ := hv
  obtain ⟨hl,hn⟩ := hm ⟨j,hj⟩ k hk
  have he' : cp.complete.range = Range.shared (slot (tid c.w l) k) 16 := by rw [he];rfl
  obtain ⟨hs,hg⟩ := copy_slot (gx:=gx) (gy:=gy) r ha (.inl hf) hr l _ _ hl he' (.inr rfl) (by intro h; cases h)
  refine ⟨hs,hg,?_⟩
  intro y hy hy' ho
  have hw : aq ((step c.ar (cp_async_wait_group n) s).async l) =
      ((seqQ a j).wait n).map (slot (tid c.w l)) :=
    nextQ_step _ _ _ _ _ _ _ hq (by intros;contradiction) (by rintro p k (h|h) <;> cases h)
  rw [hw,map_all,List.mem_map] at hy'
  obtain ⟨k',hm',rfl⟩ := hy'
  have hk' : k' ∈ (seqQ a j).all := by
    simp only [Q.wait,Q.all,List.mem_append,List.mem_flatten] at hm' ⊢
    rcases hm' with ⟨u,hu,h'⟩|hh
    · exact .inl ⟨u,List.mem_of_mem_drop hu,h'⟩
    · exact .inr hh
  rw [he'] at ho
  have hv := slot_apart (tl _ _) hl (seq_bound hj hk').1 ho
  exact hn (hv.symm ▸ hm')

theorem wcheck (a n j : Nat) (h : ((seqQ a j).done n).all
    (fun k => k < 32 && !((seqQ a j).wait n).all.contains k) = true) : WGood a n j := by
  simpa [WGood] using h
end FA
--- AGENT
