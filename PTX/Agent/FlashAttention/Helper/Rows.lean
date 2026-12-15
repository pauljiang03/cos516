import Agent.FlashAttention.Helper.Global
--- AGENT
namespace FA
open TA FABV
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000
variable {c : Ctx} {gx gy : Nat}

def row0 (t : Nat) := bfe32 false (b t) 4 3
def col0 (t : Nat) := ((b t &&& 15) <<< 3)
theorem column (t : Nat) (ht : t < 128) :
    (wide false (col0 t)).toNat = t%16 * 8 ∧ (row0 t).toNat = t/16 := by
  exact (show ∀ t : Fin 128, (wide false (col0 t.val)).toNat = t.val%16 * 8 ∧
    (row0 t.val).toNat = t.val/16 by decide +kernel) ⟨t,ht⟩

theorem Bound.base (h : Bound c gx gy) (t i : Nat) (ht : t < 128) (hi : i ≤ 3) :
    let z := wide true (u12 c.p c.x c.y c.z t 0)
    let f := wide false (col0 t)
    let d := c.p.b64 i
    let n := d.toNat + 2 * off c.p c.x c.y + 16 * (t%16)
    (d + z * wide true (2 : BitVec 32) + f * wide false (2 : BitVec 32)).toNat = n ∧
    (d + (z <<< 1) + (f <<< 1)).toNat = n := by
  have hb := h.addr (t:=t) hi h.size
  have hz := wide_nat _ _ (h.off_eq t) (Nat.lt_of_le_of_lt h.off_le h.grid)
  have hf := (column _ ht).1
  have hg := Nat.lt_of_le_of_lt h.off_le h.grid
  simp only [BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,hz,hf,
    show (wide true (2 : BitVec 32)).toNat = 2 by decide,
    show (wide false (2 : BitVec 32)).toNat = 2 by decide]
  simp only [byte,Nat.zero_mul,Nat.add_zero] at hb
  have h1 : (c.p.b64 i).toNat + off c.p c.x c.y * 2 < 2^64 := by omega
  have h2 : (c.p.b64 i).toNat + off c.p c.x c.y * 2 + t%16*8*2 < 2^64 := by omega
  simp only [show 2^1 = 2 by decide, Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,
    Nat.mod_eq_of_lt (show t%16*8*2 < 2^64 by omega),
    Nat.mod_eq_of_lt (show off c.p c.x c.y * 2 < 2^64 by omega)]
  omega

theorem Bound.zrem (h : Bound c gx gy) (ha : c.z < nT c.p) :
    ((b c.z).srem (v2 c.p)).toNat = c.z := by
  have := h.len
  have := h.z
  rw [srem_nat _ _ _ _ (show (b c.z).toNat = c.z from Nat.mod_eq_of_lt (by omega)) h.tiles
    (by omega) (by omega),Nat.mod_eq_of_lt ha]

theorem Bound.second (h : Bound c gx gy) :
    ∃ e, e < nT c.p ∧ (if Mv c.p != 0 then (64 : BitVec 32) else 0).toNat = e * 64 := by
  have := h.minus
  split
  · next he =>
    have hh : (Mv c.p).toNat ≠ 0 := by intro hf; simp [show Mv c.p = 0 from BitVec.eq_of_toNat_eq hf] at he
    exact ⟨1,by omega,rfl⟩
  · exact ⟨0,by omega,rfl⟩

theorem Bound.highRow (h : Bound c gx gy) {a : BitVec 32} {e : Nat}
    (he : a.toNat = e) (ht : e < nT c.p) : (a <<< 6).toNat = e * 64 :=
  shl_nat _ 6 _ he (by have := h.len;omega)

theorem Bound.prod (h : Bound c gx gy) {i : Nat} (hi : i ≤ 3) (t k e : Nat)
    (ht : t < 128) (hk : k < 8) (he : e < nT c.p)
    (a b' : BitVec 32) (ha : a.toNat = e * 64) (hb : b'.toNat = t / 16 + 8*k) :
    ((a ||| b') * c.p.b32 (i+6)).toNat =
      (e * 64 + (t / 16 + 8*k)) * st c.p (i+6) := by
  have := h.len
  apply mul_nat
  · rw [or_nat _ _ 6 (by omega) (by omega),ha,hb]
  · rfl
  · have := Nat.lt_of_le_of_lt (h.lim_at hi (show e*64 + (t/16+8*k) < st c.p 10 by omega)) (h.lim i hi)
    omega

theorem rowBit (k t : Nat) (hk : k < 8) (ht : t < 128) :
    (row0 t ||| b (8*k)).toNat = t/16 + 8*k := by
  rw [BitVec.or_comm,or_nat _ _ 3, (column t ht).2]
  all_goals
    have := (column t ht).2
    have hh : (b (8*k)).toNat = 8*k := Nat.mod_eq_of_lt (by omega)
    omega

theorem strMul (a d : BitVec 32) (t k : Nat) (ha : a.toNat = t) (h : (t+k) * d.toNat < 2^31) :
    (d * a + d * b k).toNat = (t+k) * d.toNat ∧
    (d * b k + d * a).toNat = (t+k) * d.toNat := by
  by_cases hd : d.toNat = 0
  · simp [BitVec.toNat_add,BitVec.toNat_mul,hd]
  have hk : (b k).toNat = k := Nat.mod_eq_of_lt (by have := Nat.mul_le_mul_left (t+k) (show 1 ≤ d.toNat by omega);omega)
  rw [Nat.add_mul] at h ⊢
  simp only [BitVec.toNat_add,BitVec.toNat_mul,ha,hk,Nat.mul_comm d.toNat]
  omega
theorem shift_mul (a : BitVec 32) (k : Nat) : a <<< k = a * b (2^k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_mul,b,BitVec.toNat_ofNat,Nat.mul_mod_mod]
end FA
--- AGENT
