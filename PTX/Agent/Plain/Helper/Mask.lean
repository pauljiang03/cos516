--- AGENT
import Agent.Plain.Helper.RaceStore
import Agent.Plain.Helper.Ring

/-! Although parameters outside the launch domain may have any bit pattern,
falling through the prologue branch forces K into a non-wrapping interval.
This also bounds the final look-ahead subtraction, even near INT_MAX. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace CopyMask
open M

theorem bounds {P : Params} (h : V.p1 P = false) :
    1 ≤ Kn P ∧ Kn P + 31 < 2^31 ∧ 1 ≤ nit P ∧ nit P < 2^26 := by
  have hk : Kn P < 2^32 := (P.b32 5).isLt
  have hv : (V.r122 P).toNat = (Kn P + 31) % 2^32 := by
    show (V.r42 P + 31#32).toNat = _
    rw [BitVec.toNat_add]; rfl
  change (V.r122 P).slt 32 = false at h
  rw [BitVec.slt_eq_decide,show (32 : BitVec 32).toInt = 32 by decide,
      BitVec.toInt_eq_toNat_cond,hv] at h
  unfold nit
  split at h <;> simp only [decide_eq_false_iff_not] at h <;> omega

theorem size (P : Params) (hp : V.p1 P = false) :
    (V.r10 P).toNat = nit P :=
  cdiv_nat (V.r42 P) 31 27 5 (bounds hp).2.1

theorem nonnegative (t : BitVec 32) :
    (V.r9 t).toNat < 2^31 ∧ (V.r3 t).toNat < 2^31 ∧ (V.r5 t).toNat < 2^31 := by
  have h8 : (V.r8 t).toNat = (V.r2 t).toNat % 4 := Ring.mod4 _
  have e3 : V.r3 t = ((V.r2 t >>> 3) &&& 7) := by
    change ((V.r2 t >>> 3) &&& 7) ||| 0 = _
    exact BitVec.or_zero
  have h3 : (V.r3 t).toNat = (V.r2 t >>> 3).toNat % 8 := by
    rw [e3,BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 3
  refine ⟨?_, by omega, ?_⟩
  · change (V.r8 t <<< 3).toNat < _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    omega
  · have hx : (V.r3 t).msb = false := BV.msb32 _ (by omega)
    have hy : (V.r5 t).msb = false := by
      unfold V.r5
      rw [BitVec.msb_or,hx]
      rfl
    have := BitVec.msb_eq_false_iff_two_mul_lt.mp hy
    omega

theorem redundant (P : Params) (hp : V.p1 P = false) (j : Nat) (hj : j < nit P)
    (a : BitVec 32) (ha : a.toNat < 2^31) :
    (if V.Lp18 P (c335 j) then
      (if a.slt (c298 P j) then (16 : BitVec 32) else 0) else 0) =
    (if a.slt (c298 P j) then 16 else 0) := by
  obtain ⟨_,hk,_,hn⟩ := bounds hp
  have e : (V.r38 P).toNat = (nit P + (2^32-4)) % 2^32 := by
    show (V.r10 P + 4294967292#32).toNat = _
    rw [BitVec.toNat_add,size P hp]; rfl
  have he : V.Lp18 P (c335 j) = decide (j+4 < nit P) :=
    BV.slt_int _ _ _ _ _ (c335v j (by omega)) (by omega) e (by omega) (by omega)
  rw [he]
  by_cases h : j + 4 < nit P
  · simp [h]
  have hs : a.slt (c298 P j) = false := by
    rw [BitVec.slt_eq_decide,BitVec.toInt_eq_toNat_cond,BitVec.toInt_eq_toNat_cond,
        c298v P j (by omega)]
    unfold nit at h hj
    apply decide_eq_false
    split <;> split <;> omega
  simp [hs]

theorem maskA (P : Params) (hp : V.p1 P = false) (t : BitVec 32) (j : Nat) (hj : j < nit P) :
    V.Lr175 t P (c298 P j) (c335 j) = V.Lr205 t (c298 P j) :=
  redundant P hp j hj _ (nonnegative t).1

theorem maskB (P : Params) (hp : V.p1 P = false) (t : BitVec 32) (j : Nat) (hj : j < nit P) :
    V.Lr178 t P (c298 P j) (c335 j) = V.Lr207 t (c298 P j) :=
  redundant P hp j hj _ (nonnegative t).2.1

theorem maskC (P : Params) (hp : V.p1 P = false) (t : BitVec 32) (j : Nat) (hj : j < nit P) :
    V.Lr181 t P (c298 P j) (c335 j) = V.Lr208 t (c298 P j) :=
  redundant P hp j hj _ (nonnegative t).2.2
end CopyMask
--- AGENT
