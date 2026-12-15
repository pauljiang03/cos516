--- AGENT
import DSL.Execution

/-! Kernel-independent lemmas: Nat value of 32-bit and 64-bit operations when no value wraps. -/

set_option autoImplicit false

namespace FABV

theorem msb32 (a : BitVec 32) (h : a.toNat < 2 ^ 31) : a.msb = false :=
  BitVec.msb_eq_false_iff_two_mul_lt.2 (by omega)

theorem add_nat (a b : BitVec 32) (x y : Nat) (ha : a.toNat = x) (hb : b.toNat = y)
    (h : x + y < 2 ^ 32) : (a + b).toNat = x + y := by
  rw [BitVec.toNat_add, ha, hb]; omega

/-- add of a negative constant `c = 2^32 - d` -/
theorem addneg_nat (a b : BitVec 32) (x d : Nat) (ha : a.toNat = x) (hb : b.toNat = 2 ^ 32 - d)
    (hd : d ≤ x) (hd0 : 0 < d) (hx : x < 2 ^ 32) : (a + b).toNat = x - d := by
  rw [BitVec.toNat_add, ha, hb]; omega

theorem sub_nat (a b : BitVec 32) (x y : Nat) (ha : a.toNat = x) (hb : b.toNat = y)
    (h : y ≤ x) : (a - b).toNat = x - y := by
  have := a.isLt
  rw [BitVec.toNat_sub, ha, hb]; omega

theorem mul_nat (a b : BitVec 32) (x y : Nat) (ha : a.toNat = x) (hb : b.toNat = y)
    (h : x * y < 2 ^ 32) : (a * b).toNat = x * y := by
  rw [BitVec.toNat_mul, ha, hb]; exact Nat.mod_eq_of_lt h

theorem shl_nat (a : BitVec 32) (c : Nat) (x : Nat) (ha : a.toNat = x)
    (h : x * 2 ^ c < 2 ^ 32) : (a <<< c).toNat = x * 2 ^ c := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ha]; exact Nat.mod_eq_of_lt h

theorem sshr_nat (a : BitVec 32) (c : Nat) (x : Nat) (ha : a.toNat = x) (h : x < 2 ^ 31) :
    (a.sshiftRight c).toNat = x / 2 ^ c := by
  rw [BitVec.sshiftRight_eq_of_msb_false (msb32 a (ha ▸ h)), BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, ha]

theorem ushr_nat (a : BitVec 32) (c : Nat) (x : Nat) (ha : a.toNat = x) :
    (a >>> c).toNat = x / 2 ^ c := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ha]

theorem sdiv_nat (a b : BitVec 32) (x y : Nat) (ha : a.toNat = x) (hb : b.toNat = y)
    (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) : (a.sdiv b).toNat = x / y := by
  rw [BitVec.sdiv_eq, msb32 a (ha ▸ hx), msb32 b (hb ▸ hy)]
  show (a / b).toNat = x / y
  rw [BitVec.toNat_udiv, ha, hb]

theorem srem_nat (a b : BitVec 32) (x y : Nat) (ha : a.toNat = x) (hb : b.toNat = y)
    (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) : (a.srem b).toNat = x % y := by
  rw [BitVec.srem_eq, msb32 a (ha ▸ hx), msb32 b (hb ▸ hy)]
  show (a % b).toNat = x % y
  rw [BitVec.toNat_umod, ha, hb]

/-- signed compare of two values that are not negative -/
theorem slt_nat (a b : BitVec 32) (x y : Nat) (ha : a.toNat = x) (hb : b.toNat = y)
    (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) : a.slt b = decide (x < y) := by
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, ha, hb]
  have h1 : 2 * x < 2 ^ 32 := by omega
  have h2 : 2 * y < 2 ^ 32 := by omega
  simp only [h1, h2, ↓reduceIte]
  congr 1
  exact propext ⟨fun h => by omega, fun h => by omega⟩

/-- signed compare: the right value is `y - d` as an integer (it can be negative) -/
theorem slt_int (a b : BitVec 32) (x y d : Nat) (ha : a.toNat = x) (hx : x < 2 ^ 31)
    (hb : b.toNat = (y + (2 ^ 32 - d)) % 2 ^ 32) (hy : y < 2 ^ 31) (hd : d < 2 ^ 31) :
    a.slt b = decide (x + d < y) := by
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, ha, hb]
  have h1 : 2 * x < 2 ^ 32 := by omega
  simp only [h1, ↓reduceIte]
  congr 1
  apply propext
  by_cases hyd : d ≤ y
  · have e : (y + (2 ^ 32 - d)) % 2 ^ 32 = y - d := by omega
    rw [e]
    have h2 : 2 * (y - d) < 2 ^ 32 := by omega
    simp only [h2, ↓reduceIte]
    constructor <;> intro h <;> omega
  · have e : (y + (2 ^ 32 - d)) % 2 ^ 32 = y + 2 ^ 32 - d := by omega
    rw [e]
    have h2 : ¬ 2 * (y + 2 ^ 32 - d) < 2 ^ 32 := by omega
    simp only [h2, ↓reduceIte]
    constructor <;> intro h <;> omega

/-- OR of a multiple of `2^k` and a value below `2^k` is the sum -/
theorem or_nat (a b : BitVec 32) (k : Nat) (ha : a.toNat % 2 ^ k = 0) (hb : b.toNat < 2 ^ k) :
    (a ||| b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_or]
  have e : a.toNat = (a.toNat / 2 ^ k) <<< k := by
    rw [Nat.shiftLeft_eq]
    have := Nat.div_add_mod a.toNat (2 ^ k)
    rw [ha, Nat.add_zero, Nat.mul_comm] at this
    exact this.symm
  rw [e]
  exact (Nat.shiftLeft_add_eq_or_of_lt hb _).symm

/-- sign extension of a value that is not negative -/
theorem wide_nat (a : BitVec 32) (x : Nat) (ha : a.toNat = x) (h : x < 2 ^ 31) :
    (wide true a).toNat = x := by
  have hm := msb32 a (ha ▸ h)
  simp only [wide, ↓reduceIte, BitVec.toNat_signExtend, hm, BitVec.toNat_setWidth,
    Bool.false_eq_true, Nat.add_zero]
  have := a.isLt
  omega

/-- sign extension keeps the value modulo 8 -/
theorem wide_mod8 (a : BitVec 32) : (wide true a).toNat % 8 = a.toNat % 8 := by
  simp only [wide, ↓reduceIte, BitVec.toNat_signExtend, BitVec.toNat_setWidth]
  have := a.isLt
  split <;> omega

theorem wide_mod32 (a : BitVec 32) : (wide true a).toNat % 32 = a.toNat % 32 := by
  simp only [wide, ↓reduceIte, BitVec.toNat_signExtend, BitVec.toNat_setWidth]
  have := a.isLt
  split <;> omega

theorem add64_nat (a b : BitVec 64) (x y : Nat) (ha : a.toNat = x) (hb : b.toNat = y)
    (h : x + y < 2 ^ 64) : (a + b).toNat = x + y := by
  rw [BitVec.toNat_add, ha, hb]; omega

theorem mul64_nat (a b : BitVec 64) (x y : Nat) (ha : a.toNat = x) (hb : b.toNat = y)
    (h : x * y < 2 ^ 64) : (a * b).toNat = x * y := by
  rw [BitVec.toNat_mul, ha, hb]; exact Nat.mod_eq_of_lt h

/-- a product is a multiple of `d` if one factor is -/
theorem mul_mod_left (d x y : Nat) (h : x % d = 0) : (x * y) % d = 0 := by
  rw [Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod]

theorem mul_mod_right (d x y : Nat) (h : y % d = 0) : (x * y) % d = 0 := by
  rw [Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod]

end FABV
--- AGENT
