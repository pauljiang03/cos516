--- AGENT
import Agent.Plain.Helper.Mask

/-! A column base can be reused from the initial copy. Sign-extend the
already truncated stride exactly as in the original code. The only bounded
operand is the iteration multiplier. -/
set_option autoImplicit false
namespace WAddress
open M

def factor (n : BitVec 32) := n * 2 + 8

theorem coeff (j : Nat) (hj : j < 2^26) :
    wide true (factor (c335 j)) = BitVec.ofNat 64 j * 2 + 8 := by
  have e : (factor (c335 j)).toNat = j*2+8 := by
    unfold factor
    rw [BitVec.toNat_add,BitVec.toNat_mul,c335v j (by omega)]
    change (j * 2 % 2^32 + 8) % 2^32 = _
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BV.wide_nat _ _ e (by omega),BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat]
  change _ = (j % 2^64 * 2 % 2^64 + 8) % 2^64
  omega

theorem twice (x : BitVec 64) : x <<< 1 = x * 2 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_mul]
  rfl

theorem eight (x : BitVec 64) : x <<< 3 = x * 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_mul]
  rfl

theorem address (P : Params) (j : Nat) (hj : j < 2^26) (x : BitVec 32) :
    wide true (V.r126 P) * wide true (factor (c335 j)) +
      (wide true x * wide true (2 : BitVec 32) + V.q14 P) =
    c61 P j + (wide true x <<< 1) := by
  rw [coeff j hj]
  let stride := wide true (V.r126 P)
  let k := BitVec.ofNat 64 j
  change stride * (k*2+8) + (wide true x * 2 + V.q14 P) =
    V.q14 P + (stride <<< 3) + k * (stride <<< 1) + (wide true x <<< 1)
  rw [twice,twice,eight,BitVec.mul_add,← BitVec.mul_assoc,BitVec.mul_comm stride k,
    BitVec.mul_assoc]
  ac_rfl

theorem compare (j : Nat) :
    (3#32).slt (c301 j + 1) = (2#32).slt (c301 j) := by
  have h : ∀ k : Fin 5, (3#32).slt (e301 k + 1) = (2#32).slt (e301 k) := by decide +kernel
  exact h (ix j)
end WAddress
--- AGENT
