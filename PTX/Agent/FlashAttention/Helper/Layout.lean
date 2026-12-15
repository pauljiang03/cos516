import Agent.FlashAttention.Helper.Bits
import Agent.FlashAttention.Helper.Formulas
--- AGENT
namespace FA
open TA FABV
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option autoImplicit false

abbrev st (p : Params) (i : Nat) := (p.b32 i).toNat
abbrev nT (p : Params) := st p 10 / 64
def off (p : Params) (x y : Nat) := x * st p 4 + y * st p 5
def buf (p : Params) (gx gy i : Nat) : Buffer :=
  ⟨p.b64 i,2 * (off p (gx-1) (gy-1) + (st p 10 - 1) * st p (i+6) + 128),decide (i = 3)⟩

structure Layout (p : Params) (gx gy : Nat) : Prop where
  size : 0 < st p 10
  m64 : st p 10 % 64 = 0
  m4 : st p 4 % 16 = 0
  m5 : st p 5 % 16 = 0
  str : ∀ i, i ≤ 3 → st p (i+6) % 16 = 0
  row : 128 ≤ st p 9
  head : (st p 10-1)*st p 9 + 128 ≤ st p 5
  batch : (gy-1)*st p 5 + (st p 10-1)*st p 9 + 128 ≤ st p 4
  grid : off p (gx-1) (gy-1) < 2^31
  lim : ∀ i, i ≤ 3 → (st p 10-1)*st p (i+6) < 2^31
  align : ∀ i, i ≤ 3 → (p.b64 i).toNat % 16 = 0
  valid : (flashRule.launch gx gy 108 p).valid

variable {p : Params} {gx gy : Nat}
theorem layout (hg : flashRule.grid gx gy 108 p) (hp : flashRule.params p)
    (hv : (flashRule.launch gx gy 108 p).valid) : Layout p gx gy := by
  obtain ⟨_,ba,gr⟩ := hg
  obtain ⟨h1,h2,h3,h4,m0,m1,m2,m3,r,h,l0,l1,l2,l3,a0,a1,a2,a3⟩ := hp
  refine ⟨h1,h2,h3,h4,?_,r,h,ba,gr,?_,?_,hv⟩
  all_goals
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;> assumption

theorem Layout.len (h : Layout p gx gy) : 0 < nT p ∧ st p 10 = nT p * 64 ∧ st p 10 ≤ 2^24 := by
  have := h.size
  have := h.m64
  have hl : (st p 10-1)*st p 9 < 2^31 := h.lim 3 (by decide)
  have := Nat.mul_le_mul_left (st p 10-1) h.row
  unfold nT; omega

theorem Layout.tiles (h : Layout p gx gy) : (v2 p).toNat = nT p := by
  have := h.len
  have h166 : (v166 p).toNat = st p 10 + 63 := by unfold v166; exact add_nat (p.b32 10) 63 (st p 10) 63 rfl rfl (by omega)
  have h167 : (v167 p).toNat = 0 := by
    unfold v167
    rw [sshr_nat _ _ _ h166 (by omega)]
    omega
  have h168 : (v168 p).toNat = 0 := by unfold v168; exact ushr_nat _ 26 _ h167
  have h169 : (v169 p).toNat = st p 10 + 63 := by unfold v169; exact add_nat _ _ (st p 10 + 63) 0 h166 h168 (by omega)
  unfold v2
  rw [sshr_nat _ _ _ h169 (by omega)]
  omega

theorem Layout.minus (h : Layout p gx gy) : (Mv p).toNat + 1 = nT p := by
  have := h.len
  unfold Mv
  rw [BitVec.toNat_add,h.tiles]
  simp;omega

theorem Layout.y (h : Layout p gx gy) (j : Nat) : (yS (Mv p) j).toNat < nT p := by
  have hm := h.minus
  have := h.len
  induction j with
  | zero =>
    simp only [yS]; split
    · next he =>
      have : (Mv p).toNat ≠ 0 := by intro h; simp [show Mv p = 0 from BitVec.eq_of_toNat_eq h] at he
      simp; omega
    · simp; omega
  | succ j ih =>
    simp only [yS]; split
    · simp; omega
    · next he =>
      have hh : (yS (Mv p) j).toNat ≠ (Mv p).toNat :=
        fun h => he (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq h))
      rw [BitVec.toNat_add];simp;omega

theorem hiBound (a : BitVec 32) (q : Nat) (ha : a.toNat < q) (hq : q ≤ 6912) :
    ((wide true a * wide true (1272582903 : BitVec 32)).extractLsb' 32 32).toNat <
      ((q-1) * 1272582903) / (2^32) + 1 := by
  unfold BitVec.extractLsb'
  rw [BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,BitVec.toNat_mul,
    wide_nat a _ rfl (by omega), show (wide true (1272582903 : BitVec 32)).toNat = 1272582903 by decide +kernel]
  rw [Nat.mod_eq_of_lt (show a.toNat * 1272582903 < 2^64 by omega), Nat.mod_eq_of_lt (show a.toNat * 1272582903 / 2^32 < 2^32 by omega)]
  omega

theorem Layout.active (h : Layout p gx gy) (z : Nat) (hz : z < 108)
    (ha : (Nv p (b z)).slt 1 = false) : z < nT p := by
  by_cases hh : z < nT p
  · exact hh
  have := h.len
  have ht := h.tiles
  have hf : (v166 p).toNat < 6912 := by
    unfold v166; rw [BitVec.toNat_add]; simp; unfold st at *; omega
  have h1 : (v170 p).toNat < 2048 := by
    unfold v170; have := hiBound _ _ hf (by decide);omega
  have h2 : (v174 p).toNat < 32 := by
    unfold v174; have := hiBound (v2 p) 108 (by omega) (by decide);omega
  have h3 : v173 p = 0 := by
    apply BitVec.eq_of_toNat_eq
    unfold v173 v172 v171
    rw [BitVec.toNat_add,sshr_nat _ _ _ rfl (by omega),ushr_nat _ _ _ rfl];simp;omega
  have h4 : v177 p = 0 := by
    apply BitVec.eq_of_toNat_eq
    unfold v177 v176 v175
    rw [BitVec.toNat_add,sshr_nat _ _ _ rfl (by omega),ushr_nat _ _ _ rfl];simp;omega
  have h5 : v179 p = v2 p := by simp [v179,v178,h4]
  have hz' : (b z).toNat = z := Nat.mod_eq_of_lt (by omega)
  have h6 : (b z).slt (v2 p) = false := by
    rw [slt_nat _ _ _ _ hz' ht (by omega) (by omega)];simp [hh]
  simp [Nv,v182,v180,h3,h5,h6] at ha

end FA
--- AGENT
