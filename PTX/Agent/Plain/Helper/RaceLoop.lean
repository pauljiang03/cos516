--- AGENT
import Agent.Plain.Helper.RacePlain

/-! the abstract state of a lane in a kernel with one loop: prologue `[0, LOOP)`, body
`[LOOP, LOOP + BODY)` (the last instruction of the body is the back edge), then the tail -/

set_option autoImplicit false
open RaceLib Instr

namespace PL

/-- the state at the top of iteration `j` -/
def top (P : Params) (K : List Instr) (LOOP BODY : Nat) (x : ALane) : Nat → ALane
  | 0 => runSeg P K 0 LOOP x
  | j + 1 => runSeg P K LOOP BODY (top P K LOOP BODY x j)

/-- the state in iteration `j` before instruction `pc` -/
def stf (K : List Instr) (LOOP BODY : Nat) (P : Params) (x : ALane) (j pc : Nat) : ALane :=
  if pc < LOOP then runSeg P K 0 pc x else runSeg P K LOOP (pc - LOOP) (top P K LOOP BODY x j)

theorem stf_lo (K : List Instr) (LOOP BODY : Nat) (P : Params) (x : ALane) (j pc : Nat)
    (h : pc < LOOP) : stf K LOOP BODY P x j pc = runSeg P K 0 pc x := if_pos h

theorem stf_hi (K : List Instr) (LOOP BODY : Nat) (P : Params) (x : ALane) (j pc n : Nat)
    (h : pc = LOOP + n) : stf K LOOP BODY P x j pc = runSeg P K LOOP n (top P K LOOP BODY x j) := by
  subst h
  unfold stf
  rw [if_neg (by omega), show LOOP + n - LOOP = n by omega]

theorem stf_zero (K : List Instr) (LOOP BODY : Nat) (P : Params) (x : ALane) :
    stf K LOOP BODY P x 0 0 = x := by
  unfold stf
  split
  · rfl
  · next h => rw [show LOOP = 0 by omega]; rfl

theorem stf_succ (K : List Instr) (LOOP BODY : Nat) (P : Params) (x : ALane) (j pc : Nat)
    (i : Instr) (hk : K[pc]? = some i) (h : pc < LOOP → j = 0) :
    stf K LOOP BODY P x j (pc + 1) = lstep P i (stf K LOOP BODY P x j pc) := by
  by_cases h1 : pc + 1 < LOOP
  · rw [stf_lo _ _ _ _ _ _ _ h1, stf_lo _ _ _ _ _ _ _ (by omega)]
    exact runSeg_succ P K 0 pc x i (by rw [Nat.zero_add]; exact hk)
  · by_cases h2 : pc < LOOP
    · have hj := h h2
      subst hj
      have hl : pc + 1 = LOOP := by omega
      rw [stf_hi _ _ _ _ _ _ _ 0 (by omega), stf_lo _ _ _ _ _ _ _ h2]
      show runSeg P K 0 LOOP x = _
      rw [← hl]
      exact runSeg_succ P K 0 pc x i (by rw [Nat.zero_add]; exact hk)
    · rw [stf_hi _ _ _ _ _ _ _ (pc - LOOP + 1) (by omega),
        stf_hi _ _ _ _ _ _ _ (pc - LOOP) (by omega)]
      exact runSeg_succ P K LOOP (pc - LOOP) _ i (by rw [show LOOP + (pc - LOOP) = pc by omega]; exact hk)

/-- the back edge does not change the state of the lane -/
theorem stf_back (K : List Instr) (LOOP BODY : Nat) (P : Params) (x : ALane) (j BACK n : Nat)
    (i : Instr) (hb : BACK = LOOP + n) (hB : BODY = n + 1) (hk : K[BACK]? = some i)
    (hid : ∀ y : ALane, lstep P i y = y) :
    stf K LOOP BODY P x (j + 1) LOOP = stf K LOOP BODY P x j BACK := by
  rw [stf_hi _ _ _ _ _ _ _ 0 (by omega), stf_hi _ _ _ _ _ _ _ n hb]
  show runSeg P K LOOP BODY (top P K LOOP BODY x j) = _
  subst hB
  rw [runSeg_succ P K LOOP n _ i (by rw [← hb]; exact hk), hid]

/-- a barrier does not change the state of the lane -/
theorem lstep_bar (P : Params) (i : Instr) (y : ALane) (h : isBar i = true) : lstep P i y = y := by
  cases i <;> first | rfl | simp [isBar, Instr.core] at h

theorem G8e (t : Fin 64) (j : Nat) :
    M.G8 t (j + 4) = [M.gA t (j + 4 + 1), M.gB t (j + 4 + 1), M.gA t (j + 4 + 2), M.gB t (j + 4 + 2),
      M.gA t (j + 4 + 3), M.gB t (j + 4 + 3), M.gA t j, M.gB t j] := by
  show M.G6 t (j + 4) ++ [M.gA t (j + 4 + 4), M.gB t (j + 4 + 4)] = _
  rw [← M.g_new t j]; rfl

theorem G6e (t : Fin 64) (j : Nat) :
    M.G6 t (j + 5) = [M.gA t (j + 4 + 2), M.gB t (j + 4 + 2), M.gA t (j + 4 + 3), M.gB t (j + 4 + 3),
      M.gA t j, M.gB t j] := by
  have e : (M.G8 t (j + 4)).drop 2 = M.G6 t (j + 5) := M.G8_drop t (j + 4)
  rw [← e, G8e]; rfl

theorem add0 (b : BitVec 32) : b + 0 = b := BitVec.add_zero b

end PL
--- AGENT
