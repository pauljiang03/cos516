--- AGENT
import DSL.Execution
namespace Ring
def inc (x : BitVec 32) := if (3 : BitVec 32).slt (x + 1) then (0 : BitVec 32) else x + 1

theorem mod4 (x : BitVec 32) : (x &&& 3).toNat = x.toNat % 4 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 2

theorem adv (x : BitVec 32) : inc (x &&& 3) = ((x + 1) &&& 3) := by
  have h : x &&& 3 = 0 ∨ x &&& 3 = 1 ∨ x &&& 3 = 2 ∨ x &&& 3 = 3 := by
    have := mod4 x
    simp only [← BitVec.toNat_inj]
    change (x &&& 3).toNat = 0 ∨ (x &&& 3).toNat = 1 ∨ (x &&& 3).toNat = 2 ∨ (x &&& 3).toNat = 3
    omega
  apply BitVec.eq_of_toNat_eq
  rw [mod4, BitVec.toNat_add]
  have hx := mod4 x
  rcases h with h | h | h | h <;> rw [h] at hx ⊢ <;> simp only [show (1 : BitVec 32).toNat = 1 from rfl]
  · change 0 = x.toNat % 4 at hx
    change 1 = _
    omega
  · change 1 = x.toNat % 4 at hx
    change 2 = _
    omega
  · change 2 = x.toNat % 4 at hx
    change 3 = _
    omega
  · change 3 = x.toNat % 4 at hx
    change 0 = _
    omega

theorem maskSucc (x : BitVec 32) : (((x &&& 3) + 1) &&& 3) = inc (x &&& 3) := by
  rw [adv]
  apply BitVec.eq_of_toNat_eq
  rw [mod4,mod4,BitVec.toNat_add,BitVec.toNat_add,mod4]
  omega

theorem scale (base x : BitVec 32) : base + (x <<< 12) = base + (x <<< 11) + (x <<< 11) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega
end Ring
--- AGENT
