import Agent.FlashAttention.Helper.Rows
--- AGENT
namespace FA
open TA FABV
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
variable {c : Ctx} {gx gy : Nat}
theorem addr59 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 0 t (u59 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 0 ht (by decide)).1
  have hr : t/16 + 0 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 0) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact mul_nat (c.p.b32 6) (row0 t) _ _ rfl (column t ht).2 (by rw [Nat.mul_comm]; exact Nat.lt_trans hw (by decide)) |>.trans (Nat.mul_comm ..)
theorem addr60 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 0 t (u60 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 0 ht (by decide)).1
  have hr : t/16 + 8 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 0) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  change (c.p.b32 6 * row0 t + (c.p.b32 6 <<< 3)).toNat = _
  rw [shift_mul]
  exact (strMul _ (c.p.b32 6) _ 8 (column t ht).2 hw).1
theorem addr61 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 0 t (u61 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 0 ht (by decide)).1
  have hr : t/16 + 16 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 0) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  change (c.p.b32 6 * row0 t + (c.p.b32 6 <<< 4)).toNat = _
  rw [shift_mul]
  exact (strMul _ (c.p.b32 6) _ 16 (column t ht).2 hw).1
theorem addr62 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 0 t (u62 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 0 ht (by decide)).1
  have hr : t/16 + 24 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 0) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact (strMul _ (c.p.b32 6) _ 24 (column t ht).2 hw).2
theorem addr63 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 0 t (u63 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 0 ht (by decide)).1
  have hr : t/16 + 32 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 0) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  change (c.p.b32 6 * row0 t + (c.p.b32 6 <<< 5)).toNat = _
  rw [shift_mul]
  exact (strMul _ (c.p.b32 6) _ 32 (column t ht).2 hw).1
theorem addr64 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 0 t (u64 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 0 ht (by decide)).1
  have hr : t/16 + 40 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 0) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact (strMul _ (c.p.b32 6) _ 40 (column t ht).2 hw).2
theorem addr65 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 0 t (u65 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 0 ht (by decide)).1
  have hr : t/16 + 48 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 0) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact (strMul _ (c.p.b32 6) _ 48 (column t ht).2 hw).2
theorem addr66 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 0 t (u66 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 0 ht (by decide)).1
  have hr : t/16 + 56 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 0) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact (strMul _ (c.p.b32 6) _ 56 (column t ht).2 hw).2
theorem addr125 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 1 t (u125 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  have hr : t/16 + 0 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 1) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact mul_nat (c.p.b32 7) (row0 t) _ _ rfl (column t ht).2 (by rw [Nat.mul_comm]; exact Nat.lt_trans hw (by decide)) |>.trans (Nat.mul_comm ..)
theorem addr126 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 1 t (u126 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  have hr : t/16 + 8 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 1) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  change (c.p.b32 7 * row0 t + (c.p.b32 7 <<< 3)).toNat = _
  rw [shift_mul]
  exact (strMul _ (c.p.b32 7) _ 8 (column t ht).2 hw).1
theorem addr127 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 1 t (u127 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  have hr : t/16 + 16 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 1) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  change (c.p.b32 7 * row0 t + (c.p.b32 7 <<< 4)).toNat = _
  rw [shift_mul]
  exact (strMul _ (c.p.b32 7) _ 16 (column t ht).2 hw).1
theorem addr128 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 1 t (u128 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  have hr : t/16 + 24 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 1) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact (strMul _ (c.p.b32 7) _ 24 (column t ht).2 hw).2
theorem addr129 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 1 t (u129 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  have hr : t/16 + 32 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 1) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  change (c.p.b32 7 * row0 t + (c.p.b32 7 <<< 5)).toNat = _
  rw [shift_mul]
  exact (strMul _ (c.p.b32 7) _ 32 (column t ht).2 hw).1
theorem addr130 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 1 t (u130 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  have hr : t/16 + 40 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 1) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact (strMul _ (c.p.b32 7) _ 40 (column t ht).2 hw).2
theorem addr131 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 1 t (u131 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  have hr : t/16 + 48 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 1) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact (strMul _ (c.p.b32 7) _ 48 (column t ht).2 hw).2
theorem addr132 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 1 t (u132 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  have hr : t/16 + 56 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 1) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact (strMul _ (c.p.b32 7) _ 56 (column t ht).2 hw).2
theorem addr145 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 2 t (u145 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  have hr : t/16 + 0 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 2) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact mul_nat (c.p.b32 8) (row0 t) _ _ rfl (column t ht).2 (by rw [Nat.mul_comm]; exact Nat.lt_trans hw (by decide)) |>.trans (Nat.mul_comm ..)
theorem addr146 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 2 t (u146 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  have hr : t/16 + 8 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 2) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  change (c.p.b32 8 * row0 t + (c.p.b32 8 <<< 3)).toNat = _
  rw [shift_mul]
  exact (strMul _ (c.p.b32 8) _ 8 (column t ht).2 hw).1
theorem addr147 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 2 t (u147 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  have hr : t/16 + 16 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 2) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  change (c.p.b32 8 * row0 t + (c.p.b32 8 <<< 4)).toNat = _
  rw [shift_mul]
  exact (strMul _ (c.p.b32 8) _ 16 (column t ht).2 hw).1
theorem addr148 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 2 t (u148 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  have hr : t/16 + 24 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 2) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact (strMul _ (c.p.b32 8) _ 24 (column t ht).2 hw).2
theorem addr149 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 2 t (u149 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  have hr : t/16 + 32 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 2) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  change (c.p.b32 8 * row0 t + (c.p.b32 8 <<< 5)).toNat = _
  rw [shift_mul]
  exact (strMul _ (c.p.b32 8) _ 32 (column t ht).2 hw).1
theorem addr150 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 2 t (u150 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  have hr : t/16 + 40 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 2) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact (strMul _ (c.p.b32 8) _ 40 (column t ht).2 hw).2
theorem addr151 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 2 t (u151 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  have hr : t/16 + 48 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 2) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact (strMul _ (c.p.b32 8) _ 48 (column t ht).2 hw).2
theorem addr152 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 2 t (u152 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  have hr : t/16 + 56 < st c.p 10 := by omega
  have hw := Nat.lt_of_le_of_lt (h.lim_at (i := 2) (by decide) hr) (h.lim _ (by decide))
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact (strMul _ (c.p.b32 8) _ 56 (column t ht).2 hw).2
theorem addr211 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 1 t (u211 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  obtain ⟨e,he,ha⟩ := h.second
  have hr : e * 64 + (t/16+8*0) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=1) (by decide) t 0 _ ht (by decide) he _ _ ha ((column t ht).2)
theorem addr212 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 1 t (u212 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  obtain ⟨e,he,ha⟩ := h.second
  have hr : e * 64 + (t/16+8*1) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=1) (by decide) t 1 _ ht (by decide) he _ _ ha (rowBit 1 t (by decide) ht)
theorem addr213 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 1 t (u213 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  obtain ⟨e,he,ha⟩ := h.second
  have hr : e * 64 + (t/16+8*2) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=1) (by decide) t 2 _ ht (by decide) he _ _ ha (rowBit 2 t (by decide) ht)
theorem addr214 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 1 t (u214 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  obtain ⟨e,he,ha⟩ := h.second
  have hr : e * 64 + (t/16+8*3) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=1) (by decide) t 3 _ ht (by decide) he _ _ ha (rowBit 3 t (by decide) ht)
theorem addr215 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 1 t (u215 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  obtain ⟨e,he,ha⟩ := h.second
  have hr : e * 64 + (t/16+8*4) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=1) (by decide) t 4 _ ht (by decide) he _ _ ha (rowBit 4 t (by decide) ht)
theorem addr216 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 1 t (u216 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  obtain ⟨e,he,ha⟩ := h.second
  have hr : e * 64 + (t/16+8*5) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=1) (by decide) t 5 _ ht (by decide) he _ _ ha (rowBit 5 t (by decide) ht)
theorem addr217 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 1 t (u217 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  obtain ⟨e,he,ha⟩ := h.second
  have hr : e * 64 + (t/16+8*6) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=1) (by decide) t 6 _ ht (by decide) he _ _ ha (rowBit 6 t (by decide) ht)
theorem addr218 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 1 t (u218 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  obtain ⟨e,he,ha⟩ := h.second
  have hr : e * 64 + (t/16+8*7) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=1) (by decide) t 7 _ ht (by decide) he _ _ ha (rowBit 7 t (by decide) ht)
theorem addr227 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 2 t (u227 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  obtain ⟨e,he,ha⟩ := h.second
  have hr : e * 64 + (t/16+8*0) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=2) (by decide) t 0 _ ht (by decide) he _ _ ha ((column t ht).2)
theorem addr228 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 2 t (u228 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  obtain ⟨e,he,ha⟩ := h.second
  have hr : e * 64 + (t/16+8*1) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=2) (by decide) t 1 _ ht (by decide) he _ _ ha (rowBit 1 t (by decide) ht)
theorem addr229 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 2 t (u229 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  obtain ⟨e,he,ha⟩ := h.second
  have hr : e * 64 + (t/16+8*2) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=2) (by decide) t 2 _ ht (by decide) he _ _ ha (rowBit 2 t (by decide) ht)
theorem addr230 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 2 t (u230 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  obtain ⟨e,he,ha⟩ := h.second
  have hr : e * 64 + (t/16+8*3) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=2) (by decide) t 3 _ ht (by decide) he _ _ ha (rowBit 3 t (by decide) ht)
theorem addr231 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 2 t (u231 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  obtain ⟨e,he,ha⟩ := h.second
  have hr : e * 64 + (t/16+8*4) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=2) (by decide) t 4 _ ht (by decide) he _ _ ha (rowBit 4 t (by decide) ht)
theorem addr232 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 2 t (u232 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  obtain ⟨e,he,ha⟩ := h.second
  have hr : e * 64 + (t/16+8*5) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=2) (by decide) t 5 _ ht (by decide) he _ _ ha (rowBit 5 t (by decide) ht)
theorem addr233 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 2 t (u233 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  obtain ⟨e,he,ha⟩ := h.second
  have hr : e * 64 + (t/16+8*6) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=2) (by decide) t 6 _ ht (by decide) he _ _ ha (rowBit 6 t (by decide) ht)
theorem addr234 (h : Bound c gx gy) (t : Nat) (ht : t < 128)   :
    AtG c 2 t (u234 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  obtain ⟨e,he,ha⟩ := h.second
  have hr : e * 64 + (t/16+8*7) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=2) (by decide) t 7 _ ht (by decide) he _ _ ha (rowBit 7 t (by decide) ht)
theorem addr692 (h : Bound c gx gy) (t : Nat) (ht : t < 128) (ha : c.z < nT c.p)  :
    AtG c 0 t (u692 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 0 ht (by decide)).1
  have hh := h.highRow (h.zrem ha) ha
  have hr : c.z * 64 + (t/16+8*0) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=0) (by decide) t 0 _ ht (by decide) ha _ _ hh ((column t ht).2)
theorem addr693 (h : Bound c gx gy) (t : Nat) (ht : t < 128) (ha : c.z < nT c.p)  :
    AtG c 0 t (u693 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 0 ht (by decide)).1
  have hh := h.highRow (h.zrem ha) ha
  have hr : c.z * 64 + (t/16+8*1) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=0) (by decide) t 1 _ ht (by decide) ha _ _ hh (rowBit 1 t (by decide) ht)
theorem addr694 (h : Bound c gx gy) (t : Nat) (ht : t < 128) (ha : c.z < nT c.p)  :
    AtG c 0 t (u694 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 0 ht (by decide)).1
  have hh := h.highRow (h.zrem ha) ha
  have hr : c.z * 64 + (t/16+8*2) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=0) (by decide) t 2 _ ht (by decide) ha _ _ hh (rowBit 2 t (by decide) ht)
theorem addr695 (h : Bound c gx gy) (t : Nat) (ht : t < 128) (ha : c.z < nT c.p)  :
    AtG c 0 t (u695 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 0 ht (by decide)).1
  have hh := h.highRow (h.zrem ha) ha
  have hr : c.z * 64 + (t/16+8*3) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=0) (by decide) t 3 _ ht (by decide) ha _ _ hh (rowBit 3 t (by decide) ht)
theorem addr696 (h : Bound c gx gy) (t : Nat) (ht : t < 128) (ha : c.z < nT c.p)  :
    AtG c 0 t (u696 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 0 ht (by decide)).1
  have hh := h.highRow (h.zrem ha) ha
  have hr : c.z * 64 + (t/16+8*4) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=0) (by decide) t 4 _ ht (by decide) ha _ _ hh (rowBit 4 t (by decide) ht)
theorem addr697 (h : Bound c gx gy) (t : Nat) (ht : t < 128) (ha : c.z < nT c.p)  :
    AtG c 0 t (u697 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 0 ht (by decide)).1
  have hh := h.highRow (h.zrem ha) ha
  have hr : c.z * 64 + (t/16+8*5) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=0) (by decide) t 5 _ ht (by decide) ha _ _ hh (rowBit 5 t (by decide) ht)
theorem addr698 (h : Bound c gx gy) (t : Nat) (ht : t < 128) (ha : c.z < nT c.p)  :
    AtG c 0 t (u698 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 0 ht (by decide)).1
  have hh := h.highRow (h.zrem ha) ha
  have hr : c.z * 64 + (t/16+8*6) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=0) (by decide) t 6 _ ht (by decide) ha _ _ hh (rowBit 6 t (by decide) ht)
theorem addr699 (h : Bound c gx gy) (t : Nat) (ht : t < 128) (ha : c.z < nT c.p)  :
    AtG c 0 t (u699 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 0 ht (by decide)).1
  have hh := h.highRow (h.zrem ha) ha
  have hr : c.z * 64 + (t/16+8*7) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=0) (by decide) t 7 _ ht (by decide) ha _ _ hh (rowBit 7 t (by decide) ht)
theorem addr1587 (h : Bound c gx gy) (t : Nat) (ht : t < 128)  (j : Nat) :
    AtG c 1 t (u1587 c.p c.x c.y c.z t j) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  have he := h.toLayout.y (j+1)
  have hh := h.highRow rfl he
  have hr : (yS (Mv c.p) (j+1)).toNat * 64 + (t/16+8*0) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=1) (by decide) t 0 _ ht (by decide) he _ _ hh ((column t ht).2)
theorem addr1588 (h : Bound c gx gy) (t : Nat) (ht : t < 128)  (j : Nat) :
    AtG c 1 t (u1588 c.p c.x c.y c.z t j) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  have he := h.toLayout.y (j+1)
  have hh := h.highRow rfl he
  have hr : (yS (Mv c.p) (j+1)).toNat * 64 + (t/16+8*1) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=1) (by decide) t 1 _ ht (by decide) he _ _ hh (rowBit 1 t (by decide) ht)
theorem addr1589 (h : Bound c gx gy) (t : Nat) (ht : t < 128)  (j : Nat) :
    AtG c 1 t (u1589 c.p c.x c.y c.z t j) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  have he := h.toLayout.y (j+1)
  have hh := h.highRow rfl he
  have hr : (yS (Mv c.p) (j+1)).toNat * 64 + (t/16+8*2) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=1) (by decide) t 2 _ ht (by decide) he _ _ hh (rowBit 2 t (by decide) ht)
theorem addr1590 (h : Bound c gx gy) (t : Nat) (ht : t < 128)  (j : Nat) :
    AtG c 1 t (u1590 c.p c.x c.y c.z t j) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  have he := h.toLayout.y (j+1)
  have hh := h.highRow rfl he
  have hr : (yS (Mv c.p) (j+1)).toNat * 64 + (t/16+8*3) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=1) (by decide) t 3 _ ht (by decide) he _ _ hh (rowBit 3 t (by decide) ht)
theorem addr1591 (h : Bound c gx gy) (t : Nat) (ht : t < 128)  (j : Nat) :
    AtG c 1 t (u1591 c.p c.x c.y c.z t j) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  have he := h.toLayout.y (j+1)
  have hh := h.highRow rfl he
  have hr : (yS (Mv c.p) (j+1)).toNat * 64 + (t/16+8*4) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=1) (by decide) t 4 _ ht (by decide) he _ _ hh (rowBit 4 t (by decide) ht)
theorem addr1592 (h : Bound c gx gy) (t : Nat) (ht : t < 128)  (j : Nat) :
    AtG c 1 t (u1592 c.p c.x c.y c.z t j) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  have he := h.toLayout.y (j+1)
  have hh := h.highRow rfl he
  have hr : (yS (Mv c.p) (j+1)).toNat * 64 + (t/16+8*5) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=1) (by decide) t 5 _ ht (by decide) he _ _ hh (rowBit 5 t (by decide) ht)
theorem addr1593 (h : Bound c gx gy) (t : Nat) (ht : t < 128)  (j : Nat) :
    AtG c 1 t (u1593 c.p c.x c.y c.z t j) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  have he := h.toLayout.y (j+1)
  have hh := h.highRow rfl he
  have hr : (yS (Mv c.p) (j+1)).toNat * 64 + (t/16+8*6) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=1) (by decide) t 6 _ ht (by decide) he _ _ hh (rowBit 6 t (by decide) ht)
theorem addr1594 (h : Bound c gx gy) (t : Nat) (ht : t < 128)  (j : Nat) :
    AtG c 1 t (u1594 c.p c.x c.y c.z t j) := by
  have hl := h.len
  have hb := (h.base t 1 ht (by decide)).1
  have he := h.toLayout.y (j+1)
  have hh := h.highRow rfl he
  have hr : (yS (Mv c.p) (j+1)).toNat * 64 + (t/16+8*7) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=1) (by decide) t 7 _ ht (by decide) he _ _ hh (rowBit 7 t (by decide) ht)
theorem addr1603 (h : Bound c gx gy) (t : Nat) (ht : t < 128)  (j : Nat) :
    AtG c 2 t (u1603 c.p c.x c.y c.z t j) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  have he := h.toLayout.y (j+1)
  have hh := h.highRow rfl he
  have hr : (yS (Mv c.p) (j+1)).toNat * 64 + (t/16+8*0) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=2) (by decide) t 0 _ ht (by decide) he _ _ hh ((column t ht).2)
theorem addr1604 (h : Bound c gx gy) (t : Nat) (ht : t < 128)  (j : Nat) :
    AtG c 2 t (u1604 c.p c.x c.y c.z t j) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  have he := h.toLayout.y (j+1)
  have hh := h.highRow rfl he
  have hr : (yS (Mv c.p) (j+1)).toNat * 64 + (t/16+8*1) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=2) (by decide) t 1 _ ht (by decide) he _ _ hh (rowBit 1 t (by decide) ht)
theorem addr1605 (h : Bound c gx gy) (t : Nat) (ht : t < 128)  (j : Nat) :
    AtG c 2 t (u1605 c.p c.x c.y c.z t j) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  have he := h.toLayout.y (j+1)
  have hh := h.highRow rfl he
  have hr : (yS (Mv c.p) (j+1)).toNat * 64 + (t/16+8*2) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=2) (by decide) t 2 _ ht (by decide) he _ _ hh (rowBit 2 t (by decide) ht)
theorem addr1606 (h : Bound c gx gy) (t : Nat) (ht : t < 128)  (j : Nat) :
    AtG c 2 t (u1606 c.p c.x c.y c.z t j) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  have he := h.toLayout.y (j+1)
  have hh := h.highRow rfl he
  have hr : (yS (Mv c.p) (j+1)).toNat * 64 + (t/16+8*3) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=2) (by decide) t 3 _ ht (by decide) he _ _ hh (rowBit 3 t (by decide) ht)
theorem addr1607 (h : Bound c gx gy) (t : Nat) (ht : t < 128)  (j : Nat) :
    AtG c 2 t (u1607 c.p c.x c.y c.z t j) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  have he := h.toLayout.y (j+1)
  have hh := h.highRow rfl he
  have hr : (yS (Mv c.p) (j+1)).toNat * 64 + (t/16+8*4) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=2) (by decide) t 4 _ ht (by decide) he _ _ hh (rowBit 4 t (by decide) ht)
theorem addr1608 (h : Bound c gx gy) (t : Nat) (ht : t < 128)  (j : Nat) :
    AtG c 2 t (u1608 c.p c.x c.y c.z t j) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  have he := h.toLayout.y (j+1)
  have hh := h.highRow rfl he
  have hr : (yS (Mv c.p) (j+1)).toNat * 64 + (t/16+8*5) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=2) (by decide) t 5 _ ht (by decide) he _ _ hh (rowBit 5 t (by decide) ht)
theorem addr1609 (h : Bound c gx gy) (t : Nat) (ht : t < 128)  (j : Nat) :
    AtG c 2 t (u1609 c.p c.x c.y c.z t j) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  have he := h.toLayout.y (j+1)
  have hh := h.highRow rfl he
  have hr : (yS (Mv c.p) (j+1)).toNat * 64 + (t/16+8*6) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=2) (by decide) t 6 _ ht (by decide) he _ _ hh (rowBit 6 t (by decide) ht)
theorem addr1610 (h : Bound c gx gy) (t : Nat) (ht : t < 128)  (j : Nat) :
    AtG c 2 t (u1610 c.p c.x c.y c.z t j) := by
  have hl := h.len
  have hb := (h.base t 2 ht (by decide)).1
  have he := h.toLayout.y (j+1)
  have hh := h.highRow rfl he
  have hr : (yS (Mv c.p) (j+1)).toNat * 64 + (t/16+8*7) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=2) (by decide) t 7 _ ht (by decide) he _ _ hh (rowBit 7 t (by decide) ht)
theorem addr1731 (h : Bound c gx gy) (t : Nat) (ht : t < 128) (ha : c.z < nT c.p)  :
    AtG c 3 t (u1731 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 3 ht (by decide)).2
  have hh := h.highRow (h.zrem ha) ha
  have hr : c.z * 64 + (t/16+8*0) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=3) (by decide) t 0 _ ht (by decide) ha _ _ hh ((column t ht).2)
theorem addr1732 (h : Bound c gx gy) (t : Nat) (ht : t < 128) (ha : c.z < nT c.p)  :
    AtG c 3 t (u1732 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 3 ht (by decide)).2
  have hh := h.highRow (h.zrem ha) ha
  have hr : c.z * 64 + (t/16+8*1) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=3) (by decide) t 1 _ ht (by decide) ha _ _ hh (rowBit 1 t (by decide) ht)
theorem addr1733 (h : Bound c gx gy) (t : Nat) (ht : t < 128) (ha : c.z < nT c.p)  :
    AtG c 3 t (u1733 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 3 ht (by decide)).2
  have hh := h.highRow (h.zrem ha) ha
  have hr : c.z * 64 + (t/16+8*2) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=3) (by decide) t 2 _ ht (by decide) ha _ _ hh (rowBit 2 t (by decide) ht)
theorem addr1734 (h : Bound c gx gy) (t : Nat) (ht : t < 128) (ha : c.z < nT c.p)  :
    AtG c 3 t (u1734 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 3 ht (by decide)).2
  have hh := h.highRow (h.zrem ha) ha
  have hr : c.z * 64 + (t/16+8*3) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=3) (by decide) t 3 _ ht (by decide) ha _ _ hh (rowBit 3 t (by decide) ht)
theorem addr1735 (h : Bound c gx gy) (t : Nat) (ht : t < 128) (ha : c.z < nT c.p)  :
    AtG c 3 t (u1735 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 3 ht (by decide)).2
  have hh := h.highRow (h.zrem ha) ha
  have hr : c.z * 64 + (t/16+8*4) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=3) (by decide) t 4 _ ht (by decide) ha _ _ hh (rowBit 4 t (by decide) ht)
theorem addr1736 (h : Bound c gx gy) (t : Nat) (ht : t < 128) (ha : c.z < nT c.p)  :
    AtG c 3 t (u1736 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 3 ht (by decide)).2
  have hh := h.highRow (h.zrem ha) ha
  have hr : c.z * 64 + (t/16+8*5) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=3) (by decide) t 5 _ ht (by decide) ha _ _ hh (rowBit 5 t (by decide) ht)
theorem addr1737 (h : Bound c gx gy) (t : Nat) (ht : t < 128) (ha : c.z < nT c.p)  :
    AtG c 3 t (u1737 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 3 ht (by decide)).2
  have hh := h.highRow (h.zrem ha) ha
  have hr : c.z * 64 + (t/16+8*6) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=3) (by decide) t 6 _ ht (by decide) ha _ _ hh (rowBit 6 t (by decide) ht)
theorem addr1738 (h : Bound c gx gy) (t : Nat) (ht : t < 128) (ha : c.z < nT c.p)  :
    AtG c 3 t (u1738 c.p c.x c.y c.z t 0) := by
  have hl := h.len
  have hb := (h.base t 3 ht (by decide)).2
  have hh := h.highRow (h.zrem ha) ha
  have hr : c.z * 64 + (t/16+8*7) < st c.p 10 := by omega
  refine h.global (by decide) hr (by intros;omega) ?_ hb
  exact h.prod (i:=3) (by decide) t 7 _ ht (by decide) ha _ _ hh (rowBit 7 t (by decide) ht)
end FA
--- AGENT
