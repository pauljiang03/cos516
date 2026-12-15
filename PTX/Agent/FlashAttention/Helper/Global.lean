import Agent.FlashAttention.Helper.Layout
--- AGENT
namespace FA
open TA FABV
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

structure Bound (c : Ctx) (gx gy : Nat) : Prop extends Layout c.p gx gy where
  x : c.x < gx
  y : c.y < gy
  z : c.z < 108

variable {c : Ctx} {gx gy : Nat} {l : Fin 32}
theorem tl (w : Fin 4) (l : Fin 32) : tid w l < 128 := by unfold tid;omega

theorem Bound.off_le (h : Bound c gx gy) : off c.p c.x c.y ≤ off c.p (gx-1) (gy-1) :=
  Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt h.x))
    (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt h.y))

theorem Bound.off_eq (h : Bound c gx gy) (t : Nat) :
    (u12 c.p c.x c.y c.z t 0).toNat = off c.p c.x c.y := by
  have hh := Nat.lt_of_le_of_lt h.off_le h.grid
  unfold off at *
  have f (x m : Nat) (hm : 0 < m) (ha : x*m < 2^31) : (b x).toNat = x :=
    Nat.mod_eq_of_lt (by have := Nat.mul_le_mul_left x hm;omega)
  have hp := h.head
  have hb := h.batch
  have ex := f c.x (st c.p 4) (by omega) (by omega)
  have ey := f c.y (st c.p 5) (by omega) (by omega)
  change (c.p.b32 5 * b c.y + c.p.b32 4 * b c.x).toNat = _
  rw [BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_mul,ex,ey,
      Nat.mul_comm _ c.x,Nat.mul_comm _ c.y]
  unfold st at *;omega

theorem Bound.member (h : Bound c gx gy) {i : Nat} (hi : i ≤ 3) :
    buf c.p gx gy i ∈ (flashRule.launch gx gy 108 c.p).buffers := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.head _)))

def byte (c : Ctx) (i t row : Nat) :=
  (c.p.b64 i).toNat + 2 * (off c.p c.x c.y + row * st c.p (i+6)) + 16 * (t%16)
structure AtG (c : Ctx) (i t : Nat) (d : BitVec 64) : Prop where
  row : ∃ row, row < st c.p 10 ∧ d.toNat = byte c i t row ∧
    (i = 3 → row / 64 = c.z ∧ row % 8 = t/16)

theorem Bound.lim_at (h : Bound c gx gy) {i row : Nat} (hi : i ≤ 3) (hr : row < st c.p 10) :
    row * st c.p (i+6) ≤ (st c.p 10-1) * st c.p (i+6) :=
  Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hr)

theorem Bound.addr (h : Bound c gx gy) {i row t : Nat} (hi : i ≤ 3) (hr : row < st c.p 10) :
    (c.p.b64 i).toNat ≤ byte c i t row ∧ byte c i t row + 16 ≤
      (c.p.b64 i).toNat + (buf c.p gx gy i).size ∧
      (c.p.b64 i).toNat + (buf c.p gx gy i).size ≤ 2^64 ∧ byte c i t row % 16 = 0 := by
  have hf : (c.p.b64 i).toNat + (buf c.p gx gy i).size ≤ 2^64 := h.valid.2.1 _ (h.member hi)
  have ha := h.align i hi
  have hx := mul_mod_right _ c.x _ h.m4
  have hy := mul_mod_right _ c.y _ h.m5
  have hr' := mul_mod_right _ row _ (h.str i hi)
  have hm := h.off_le
  have hn := h.lim_at hi hr
  simp only [byte,buf,off] at *;omega

theorem Bound.global (h : Bound c gx gy) {i row t : Nat} (hi : i ≤ 3)
    (hr : row < st c.p 10) (ho : i = 3 → row / 64 = c.z ∧ row % 8 = t/16)
    {a : BitVec 32} {d : BitVec 64} (ha : a.toNat = row * st c.p (i+6))
    (hd : d.toNat = (c.p.b64 i).toNat + 2 * off c.p c.x c.y + 16 * (t%16)) :
    AtG c i t (wide true a * wide true (2 : BitVec 32) + d) := by
  refine ⟨row,hr,?_,ho⟩
  have hl := Nat.lt_of_le_of_lt (h.lim_at hi hr) (h.lim i hi)
  have hb := h.addr (t:=t) hi hr
  rw [BitVec.toNat_add,BitVec.toNat_mul,wide_nat _ _ ha hl,hd,
      show (wide true (2 : BitVec 32)).toNat = 2 by decide]
  unfold byte at *;omega

end FA
--- AGENT
