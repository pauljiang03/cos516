import Agent.FlashAttention.Helper.Shared
--- AGENT
namespace FA
open TA Instr
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 100000

variable {c : Ctx} {a : Nat} {s : State}
def phaseAt (a : Nat) := ep a 0 0 0
theorem shift_ep (a x y z : Nat) (h : 658 < a ∧ a ≤ 1863) :
    ep a x y z = x + phaseAt a ∧ phaseAt a ≤ 16 ∧ (a ≤ 1739 → phaseAt a ≤ 12) := by
  unfold phaseAt
  have hh := ep_cases a x y z
  have hh' := ep_cases a 0 0 0
  generalize ep a x y z = k at hh ⊢
  generalize ep a 0 0 0 = t at hh' ⊢
  omega

theorem stamp_zero (p : Params) (j t : Nat) :
    Stamp p (Ef (Mv p) t) (code 0) (bankOf j 0) :=
  ⟨t,0,rfl,Ef_mono _ _ _ (Nat.le_succ _),rfl,rfl⟩

theorem stamp_at (r : Reach c a s) (ha : a ≤ 1866) :
    Stamp c.p (epoch a s) (code (phaseAt a)) (bankOf (cnt s).toNat (phaseAt a)) := by
  rw [←r.env.1]
  have h16 : 1739 < a → a ≤ 1863 → Ef (Mv s.params) ((cnt s).toNat+1) = Ef (Mv s.params) (cnt s).toNat + 16 :=
    fun h h' => Ef_succ_16 _ _ (r.inv.xM (by omega) h')
  unfold epoch
  generalize Nit s.params (zOf s) = n
  generalize (cnt s).toNat = j at h16 ⊢
  generalize s.params = p at h16 ⊢
  by_cases hb : 658 < a ∧ a ≤ 1863
  · obtain ⟨he,h1,h2⟩ := shift_ep a (Ef (Mv p) j) (Ef (Mv p) (j+1)) (Ef (Mv p) n) hb
    refine ⟨j,phaseAt a,he,?_,rfl,rfl⟩
    rw [he]
    have := Ef_succ_ge (Mv p) j
    by_cases h : a ≤ 1739
    · exact Nat.le_trans (Nat.add_le_add_left (h2 h) _) this
    · rw [h16 (by omega) hb.2];exact Nat.add_le_add_left h1 _
  have ho (x y z : Nat) : (ep a x y z = 0 ∨ ep a x y z = y ∨ ep a x y z = z) := by
    have := ep_cases a x y z
    generalize ep a x y z = k at this ⊢
    omega
  have hp : phaseAt a = 0 := by unfold phaseAt;simpa using ho 0 0 0
  rw [hp]
  rcases ho (Ef (Mv p) j) (Ef (Mv p) (j+1)) (Ef (Mv p) n) with h|h|h <;> rw [h]
  · exact stamp_zero p j 0
  · exact stamp_zero p j (j+1)
  · exact stamp_zero p j n

theorem slot_prop {t k : Nat} (ht : t < 128) (hk : k < 32) :
    (slot t k).toNat % 16 = 0 ∧ (slot t k).toNat+16 ≤ 65536 ∧ ds (slot t k).toNat = t ∧
    (slot t k).toNat / 16384 % 2 = k/8%2 ∧ (slot t k).toNat/2048 = k := by
  have hs := (show ∀ t : Fin 128, (sw t.val).toNat % 16 = 0 ∧ (sw t.val).toNat < 2048 ∧
    ds (sw t.val).toNat = t.val by decide +kernel) ⟨t,ht⟩
  change (sw t).toNat % 16 = 0 ∧ (sw t).toNat < 2048 ∧ ds (sw t).toNat = t at hs
  unfold slot
  rw [BitVec.toNat_add,show (b (k*2048)).toNat = k*2048 from Nat.mod_eq_of_lt (by omega)]
  rw [Nat.mod_eq_of_lt (show (sw t).toNat + k * 2048 < 2^32 by omega)]
  refine ⟨by omega,by omega,?_,by omega,by omega⟩
  unfold ds
  rw [show ((sw t).toNat + k * 2048)%2048 = (sw t).toNat%2048 by omega]
  exact hs.2.2

theorem slot_apart {t k j : Nat} (ht : t < 128) (hk : k < 32) (hj : j < 32)
    (ho : (Range.shared (slot t k) 16).overlap (Range.shared (slot t j) 16)) : k = j := by
  have h := slot_prop ht hk
  have h' := slot_prop ht hj
  have := overlap_shared ho (by omega) (by omega)
  omega

theorem part_bound {k u n : Nat} (h : k ∈ part u n) : u ≤ k ∧ k < u + n := by
  simp [part] at h
  obtain ⟨i,hi,rfl⟩ := h;omega

theorem seq_bound {a j k : Nat} (hj : j < 2) (hk : k ∈ (seqQ a j).all) :
    k < 32 ∧ a ≤ 1865 ∧ (906 < a → a ≤ 1460 → k/8%2 ≠ j) := by
  unfold seqQ at hk
  (repeat' split at hk)
  all_goals simp only [Q.all,bank,full,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.mem_append,List.not_mem_nil,or_false,List.cons_append,List.nil_append] at hk
  all_goals
    try contradiction
  all_goals
    repeat' (first | (have hh := part_bound hk;omega) | (rcases hk with hk|hk))

theorem opened (r : Reach c a s) (l : Fin 32) {d : BitVec 32}
    (hd : d ∈ (aq (s.async l)).all) : Open c (epoch a s) l d := by
  obtain ⟨j,hj,hj',hq⟩ := queue r l
  rw [hq,map_all,List.mem_map] at hd
  obtain ⟨k,hk,rfl⟩ := hd
  obtain ⟨hk',ha,hm⟩ := seq_bound hj hk
  obtain ⟨h1,h2,h3,h4,_⟩ := slot_prop (tl c.w l) hk'
  refine ⟨h1,h2,h3,?_⟩
  intro n j' hs hl
  obtain ⟨rfl,rfl⟩ := stamp_same hs (stamp_at r (by omega))
  have hh : phaseAt a = 1 ∨ phaseAt a = 8 := by unfold loadPhase code at hl; split at hl <;> omega
  have hb : 906 < a ∧ a ≤ 1460 := by
    unfold phaseAt at hh
    have := ep_cases a 0 0 0
    omega
  rw [h4,bankOf,ite_eq_left hh]
  have hj'' : j = (cnt s).toNat%2 := by rw [hj' (by omega)]; unfold idx tick; (repeat' split) <;> omega
  rw [←hj''];exact hm hb.1 hb.2

theorem closed (r : Reach c 1867 s) (l : Fin 32) : (s.async l).open = [] := by
  obtain ⟨j,_,_,h⟩ := queue r l
  have hh := aq_all (s.async l)
  rw [h] at hh
  have he : ((s.async l).groups.flatten ++ (s.async l).pending).map AsyncCopy.dst = [] := hh.symm
  have hf := List.map_eq_nil_iff.mp he
  unfold AsyncState.open;rw [hf];rfl
end FA
--- AGENT
