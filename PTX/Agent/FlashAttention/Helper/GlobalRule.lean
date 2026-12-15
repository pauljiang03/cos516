import Agent.FlashAttention.Helper.Addresses
--- AGENT
namespace FA
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
theorem overlap_shared {d d' : BitVec 32} {n n' : Nat}
    (h : (Range.shared d n).overlap (Range.shared d' n')) (hd : d.toNat + n ≤ 2 ^ 32)
    (hd' : d'.toNat + n' ≤ 2 ^ 32) : d.toNat < d'.toNat + n' ∧ d'.toNat < d.toNat + n := by
  rcases h with ⟨a, ⟨i, hi, h1⟩, ⟨i', hi', h2⟩⟩ | ⟨a, h1, _⟩
  · have h3 := congrArg BitVec.toNat (h1.trans h2.symm)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h3
    omega
  · exact absurd h1 id

theorem overlap_global {d d' : BitVec 64} {n n' : Nat}
    (h : (Range.global d n).overlap (Range.global d' n')) (hd : d.toNat + n ≤ 2 ^ 64)
    (hd' : d'.toNat + n' ≤ 2 ^ 64) : d.toNat < d'.toNat + n' ∧ d'.toNat < d.toNat + n := by
  rcases h with ⟨a, h1, _⟩ | ⟨a, ⟨i, hi, h1⟩, ⟨i', hi', h2⟩⟩
  · exact absurd h1 id
  · have h3 := congrArg BitVec.toNat (h1.trans h2.symm)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h3
    omega

/-- two buffers that do not overlap as ranges are apart as intervals of numbers -/
theorem apart_of_not_overlap {d d' : BitVec 64} {n n' : Nat}
    (h : ¬ (Range.global d n).overlap (Range.global d' n')) (hd : d.toNat + n ≤ 2 ^ 64)
    (hd' : d'.toNat + n' ≤ 2 ^ 64) (hn : 0 < n) (hn' : 0 < n') :
    d.toNat + n ≤ d'.toNat ∨ d'.toNat + n' ≤ d.toNat := by
  refine Classical.byContradiction fun hc => h (Or.inr ?_)
  have h1 : d'.toNat < d.toNat + n := by omega
  have h2 : d.toNat < d'.toNat + n' := by omega
  by_cases hle : d.toNat ≤ d'.toNat
  · refine ⟨d', ⟨d'.toNat - d.toNat, by omega, ?_⟩, ⟨0, by omega, ?_⟩⟩
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  · refine ⟨d, ⟨0, by omega, ?_⟩, ⟨d.toNat - d'.toNat, by omega, ?_⟩⟩
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega

variable {c d : Ctx} {gx gy : Nat}
theorem Bound.apart (hc : Bound c gx gy) (i : Nat) (hi : i < 3) :
    (c.p.b64 i).toNat + (buf c.p gx gy i).size ≤ (c.p.b64 3).toNat ∨
    (c.p.b64 3).toNat + (buf c.p gx gy 3).size ≤ (c.p.b64 i).toNat := by
  have h := hc.valid.2.2
  change List.Pairwise _ [buf c.p gx gy 0,buf c.p gx gy 1,buf c.p gx gy 2,buf c.p gx gy 3] at h
  simp only [List.pairwise_cons] at h
  apply apart_of_not_overlap _ (hc.valid.2.1 _ (hc.member (i:=i) (by omega)))
    (hc.valid.2.1 _ (hc.member (i:=3) (by decide))) (by simp [buf]) (by simp [buf])
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact h.1 _ (.tail _ (.tail _ (.head _))) (.inr rfl)
  · exact h.2.1 _ (.tail _ (.head _)) (.inr rfl)
  · exact h.2.2.1 _ (.head _) (.inr rfl)

def GOK (c : Ctx) (l : Fin 32) (a : Access) :=
  ∃ i d n, i ≤ 3 ∧ AtG c i (tid c.w l) d ∧ a.range = Range.global d n ∧ n ≤ 16 ∧
    a.align = 16 ∧ (a.write = true ↔ i = 3) ∧ (i = 3 → a.kind = .store)

theorem g_safe (h : Bound c gx gy) {a : Access} {l : Fin 32} (ha : GOK c l a) :
    a.safe (flashRule.launch gx gy 108 c.p) := by
  obtain ⟨i,d,n,hi,⟨row,hr,hb,_⟩,he,hn,hal,hw,_⟩ := ha
  obtain ⟨h1,h2,_,h4⟩ := h.addr (t:=tid c.w l) hi hr
  unfold Access.safe; rw [he,hal]
  exact ⟨hb ▸ h4,.inr ⟨_,h.member hi,by rw [hb];exact h1,by rw [hb];exact Nat.le_trans (Nat.add_le_add_left hn _) h2,
    fun hh => by have := hw.mp hh;subst i;rfl⟩⟩

theorem splitRow (x z o u p : Nat) (he : x*p+o = z*p+u) (ho : o < p) (hu : u < p) :
    x = z ∧ o = u := by
  rcases Nat.lt_trichotomy x z with h|h|h
  · have := Nat.mul_le_mul_right p h
    rw [Nat.succ_mul] at this;omega
  · subst x;omega
  · have := Nat.mul_le_mul_right p h
    rw [Nat.succ_mul] at this;omega

theorem align_writes (hc : Bound c gx gy) (hd : Bound d gx gy) (hp : d.p = c.p)
    {l m : Fin 32} {x y : BitVec 64} (hx : AtG c 3 (tid c.w l) x) (hy : AtG d 3 (tid d.w m) y)
    (he : x.toNat = y.toNat) :
    c.x = d.x ∧ c.y = d.y ∧ c.z = d.z ∧ c.w = d.w ∧ l = m := by
  obtain ⟨r,hr,h1,h2⟩ := hx.row
  obtain ⟨s,hs,h3,h4⟩ := hy.row
  rw [h1,h3] at he;unfold byte off at he
  rw [hp] at hs he
  have h5 := hc.head
  have h6 := hc.batch
  have h7 := hc.row
  have hr' := Nat.mul_le_mul_right (st c.p 9) (Nat.le_sub_one_of_lt hr)
  have hs' := Nat.mul_le_mul_right (st c.p 9) (Nat.le_sub_one_of_lt hs)
  have hc' := Nat.mul_le_mul_right (st c.p 5) (Nat.le_sub_one_of_lt hc.y)
  have hd' := Nat.mul_le_mul_right (st c.p 5) (Nat.le_sub_one_of_lt hd.y)
  let u := r * st c.p 9 + 8 * (tid c.w l % 16)
  let v := s * st c.p 9 + 8 * (tid d.w m % 16)
  change (c.p.b64 3).toNat + 2 * (c.x * st c.p 4 + c.y * st c.p 5 + r * st c.p 9) + _ =
    (c.p.b64 3).toNat + 2 * (d.x * st c.p 4 + d.y * st c.p 5 + s * st c.p 9) + _ at he
  obtain ⟨ex,hx⟩ := splitRow c.x d.x (c.y * st c.p 5 + u) (d.y * st c.p 5 + v)
    (st c.p 4) (by unfold u v;omega) (by unfold u;omega) (by unfold v;omega)
  obtain ⟨ey,hy⟩ := splitRow _ _ _ _ _ hx (by unfold u;omega) (by unfold v;omega)
  obtain ⟨er,ec⟩ := splitRow r s _ _ _ (show u = v from hy) (by omega) (by omega)
  have := h2 rfl
  have := h4 rfl
  unfold tid at *
  refine ⟨ex,ey,by omega,Fin.ext (by omega),Fin.ext (by omega)⟩

theorem g_conflict (hc : Bound c gx gy) (hd : Bound d gx gy) (hp : d.p = c.p)
    {l m : Fin 32} {a b : Access} (ha : GOK c l a) (hb : GOK d m b) (ho : a.range.overlap b.range)
    (hw : a.write = true ∨ b.write = true) :
    c.x = d.x ∧ c.y = d.y ∧ c.z = d.z ∧ c.w = d.w ∧ l = m ∧ a.kind = .store := by
  obtain ⟨i,x,n,hi,hx,h1,hn,_,hw1,hs⟩ := ha
  obtain ⟨j,y,k,hj,hy,h2,hk,_,hw2,_⟩ := hb
  rw [h1,h2] at ho
  rw [hw1,hw2] at hw
  have hh (c : Ctx) (h : Bound c gx gy) (i : Nat) (hi : i ≤ 3) (x : BitVec 64) (t : Nat) (h' : AtG c i t x) :
      (c.p.b64 i).toNat ≤ x.toNat ∧ x.toNat + 16 ≤ (c.p.b64 i).toNat + (buf c.p gx gy i).size ∧
      x.toNat + 16 ≤ 2^64 ∧ x.toNat % 16 = 0 := by
    obtain ⟨r,hr,e,_⟩ := h'.row
    rw [e]
    obtain ⟨h1,h2,h3,h4⟩ := h.addr (t:=t) hi hr
    exact ⟨h1,h2,Nat.le_trans h2 h3,h4⟩
  obtain ⟨a1,a2,a3,a4⟩ := hh c hc i hi x _ hx
  obtain ⟨b1,b2,b3,b4⟩ := hh d hd j hj y _ hy
  have hov := overlap_global ho (by omega) (by omega)
  have he : x.toNat = y.toNat := by omega
  rw [hp] at b1 b2
  have hx3 : i = 3 := by
    apply Classical.byContradiction;intro h
    have hj3 := hw.resolve_left h
    subst j
    have := hc.apart i (by omega)
    omega
  subst i
  have hy3 : j = 3 := by
    apply Classical.byContradiction;intro h
    have := hc.apart j (by omega)
    omega
  subst j
  obtain ⟨e1,e2,e3,e4,e5⟩ := align_writes hc hd hp hx hy he
  exact ⟨e1,e2,e3,e4,e5,hs rfl⟩
end FA
--- AGENT
