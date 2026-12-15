import Agent.FlashAttention.Helper.Integer6
--- AGENT
namespace FA.Replay
open Instr TA
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

-- This path tracks the number of completed iterations mathematically.
-- Initial states and intervening memory writes are unrestricted.
def inc (a n : Nat) := if a = 655 then 0 else if a = 658 then n+1 else n

inductive Path (ar : Arith) : Nat → Nat → State → Prop
 | init {s : State} : Path ar 0 0 s
 | next {n a : Nat} {s : State} {i : Instr} : Path ar n a s → flashAttention[a]? = some i →
    (i.control s.warp = some .next ∨ i.control s.warp = some .sync) →
    Path ar (inc a n) (a+1) (step ar i s)
 | jump {n a d : Nat} {s : State} {i : Instr} {t : Label} : Path ar n a s → flashAttention[a]? = some i →
    i.control s.warp = some (.jump t) → findLabel flashAttention t = some d → Path ar n d s
 | mem {n a : Nat} {s : State} (sh : SharedMem) (gl : GlobalMem) : Path ar n a s →
    Path ar n a {s with shared := sh, global := gl}

def Run (ar : Arith) (a : Nat) (s : State) := ∃ n, Path ar n a s
variable {ar : Arith} {n a : Nat} {s : State}
theorem Run.next {i : Instr} (r : Run ar a s) (hk : flashAttention[a]? = some i)
    (hc : i.control s.warp = some .next ∨ i.control s.warp = some .sync) :
    Run ar (a+1) (step ar i s) := by
  obtain ⟨_,r⟩ := r; exact ⟨_,.next r hk hc⟩

theorem keep {lo hi : Nat} (f : Instr → Bool) (P : WarpState → Prop)
    (fr : ∀ i (t : State), f i = false → P t.warp → P (step ar i t).warp)
    (hq : Quiet f lo hi = true) (hi' : ∀ t i, Run ar lo t → flashAttention[lo]? = some i →
      P (step ar i t).warp) (r : Run ar a s) (h : lo < a ∧ a ≤ hi) : P s.warp := by
  simp only [Quiet,Bool.and_eq_true,List.all_eq_true] at hq
  obtain ⟨n,r⟩ := r
  induction r with
  | init => omega
  | @next n j t i rt hk _ ih =>
    by_cases hj : j = lo
    · subst j; exact hi' _ _ ⟨_,rt⟩ hk
    apply fr i t _ (ih (by omega))
    have hm : ((flashAttention.drop (lo+1)).take (hi-lo-1))[j-(lo+1)]? = some i := by
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le (by omega), hk]
    simpa using hq.2 i (List.mem_of_getElem? hm)
  | @jump n j d t i l rt hk hc hd ih =>
    have he := hq.1 (j,d) (branch hk hc hd)
    simp [h.1,h.2] at he
    exact ih he
  | mem _ _ _ ih => exact ih h
theorem prev {j : Nat} {i : Instr} (hk : flashAttention[j]? = some i)
    (he : Edges.all (fun e => e.2 != j+1) = true) (r : Run ar (j+1) s) :
    ∃ t, Run ar j t ∧ s.warp = (step ar i t).warp := by
  generalize ha : j+1 = a at r
  obtain ⟨n,r⟩ := r
  induction r with
  | init => omega
  | @next n k t u rt hu _ _ =>
    have := Nat.succ.inj ha
    subst k
    rw [hk] at hu
    cases hu
    exact ⟨t,⟨_,rt⟩,rfl⟩
  | jump _ hu hc hd _ =>
    have := List.all_eq_true.mp he _ (branch hu hc hd)
    simp [ha] at this
  | mem _ _ _ ih => exact ih ha


theorem reset (r : Path ar n 656 s) : n = 0 := by
  generalize ha : 656 = a at r
  induction r with
  | init => omega
  | @next k j _ _ _ _ _ _ =>
    have : j = 655 := by omega
    subst j; rfl
  | jump _ hk hc hf _ => have := branch hk hc hf; simp [Edges,←ha] at this
  | mem _ _ _ ih => exact ih ha

theorem zero (r : Run ar 656 s) (l : Fin 32) : (s.warp l).r32 ⟨1379⟩ = 0 := by
  obtain ⟨t,rt,h⟩ := prev k655 (by decide) r
  rw [h];change (t.warp l).r32 ⟨1359⟩ = 0
  refine keep (lo:=575) (hi:=655) (wr32 ⟨1359⟩) (fun w => (w l).r32 ⟨1359⟩ = 0)
    ?_ (by decide +kernel) ?_ rt (by decide)
  · intro i u hw hu; rw [fr32 _ _ _ hw];exact hu
  · intro u i _ hk;rw [k575] at hk;cases hk;rfl

theorem counter (r : Path ar n a s) (ha : 656 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨1379⟩ = b n := by
  induction r with
  | init => omega
  | @next k j t i rt hk hc ih =>
    have := no656 hk hc
    have he := ih (by omega)
    unfold inc;split
    · omega
    split
    · next h =>
      subst j;rw [k658] at hk;cases hk
      change (t.warp l).r32 ⟨1379⟩ + 1 = b (k+1)
      rw [he];simp [b,BitVec.ofNat_add]
    · next h =>
      have hh : allIdx (fun a i => (a ≤ 656 || a == 658) || !i.wr32 ⟨1379⟩) 0 flashAttention = true := by decide +kernel
      have hw := allIdx_get _ _ hh _ _ hk
      simp [h,show ¬j ≤ 656 by omega] at hw
      rw [fr32 _ _ _ hw];exact he
  | @jump k j d t i z rt hk hc hf ih =>
    by_cases h : j = 656
    · subst j;rw [reset rt];exact zero ⟨_,rt⟩ l
    have := branch hk hc hf;simp [Edges] at this;apply ih;omega
  | mem _ _ _ ih => exact ih ha

theorem cycle_reg (init u : Nat) (reg : Reg32) (v : BitVec 32)
    (hi : 0 < init ∧ init < 656) (hu : 900 ≤ u ∧ u < 1649)
    (hv : v = 1 ∨ v = 4294967295)
    (hw : allIdx (fun a i => (a == init || a == u) || !i.wr32 reg) 0 flashAttention = true)
    (start : ∀ i t, flashAttention[init]? = some i → ∀ l, ((step ar i t).warp l).r32 reg = v)
    (upd : ∀ i t, flashAttention[u]? = some i → Run ar u t →
      ∀ l, ((step ar i t).warp l).r32 reg = toggle ((t.warp l).r32 reg))
    (r : Path ar n a s) (ha : init < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 reg = phase v (tick u a n) := by
  induction r with
  | init => omega
  | @next k j t i rt hk hc ih =>
    by_cases hj : j = init
    · subst j; rw [start _ _ hk l]; simp [tick,show init+1 ≤ 656 by omega,phase]
    have hf := ih (by omega)
    by_cases hj' : j = u
    · subst j
      rw [upd _ _ hk ⟨_,rt⟩ l,hf,toggle_phase _ hv]
      congr 1; unfold tick inc; (repeat' split) <;> omega
    have hh := allIdx_get _ _ hw _ _ hk
    simp [hj,hj'] at hh
    have := no656 hk hc
    have he : tick u (j+1) (inc j k) = tick u j k := by unfold tick inc; (repeat' split) <;> omega
    rw [fr32 _ _ _ hh,he];exact hf
  | @jump k j d t i lbl rt hk hc hd ih =>
    have he := branch hk hc hd
    rw [tick_jump u hu ha.2 he (by intro e;subst j;exact reset rt)]
    apply ih
    simp [Edges] at he
    omega
  | mem _ _ _ ih => exact ih ha
theorem phase904 (r : Path ar n a s) (h : 904 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨1360⟩ = b (n%2) := by
  have hh : (s.warp l).r32 ⟨1360⟩ = phase 4294967295 (tick 904 a n) := by
    refine cycle_reg 574 904 _ _ (by decide) (by decide) (by decide) (by decide +kernel) ?_ ?_ r (by omega) l
    · intro i t hk l; rw [k574] at hk; cases hk; rfl
    · intro i t hk rt l
      rw [k904] at hk; cases hk
      obtain ⟨t',rt',ht⟩ := prev k903 (by decide) rt
      obtain ⟨t'',_,ht'⟩ := prev k902 (by decide) rt'
      rw [ht]; simp only [step,stepActive,onActive,ite_true,setPred_pred,setPred_r32,ite_eq_left rfl,Src.read,ht,ht']
      rfl
  rw [hh,show tick 904 a n = n + 1 by unfold tick; (repeat' split) <;> omega];rfl
theorem phase1566 (r : Path ar n a s) (h : 1566 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨1361⟩ = b (n%2) := by
  have hh : (s.warp l).r32 ⟨1361⟩ = phase 1 (tick 1566 a n) := by
    refine cycle_reg 573 1566 _ _ (by decide) (by decide) (by decide) (by decide +kernel) ?_ ?_ r (by omega) l
    · intro i t hk l; rw [k573] at hk; cases hk; rfl
    · intro i t hk rt l
      rw [k1566] at hk; cases hk
      obtain ⟨t',rt',ht⟩ := prev k1565 (by decide) rt
      obtain ⟨t'',_,ht'⟩ := prev k1564 (by decide) rt'
      rw [ht]; simp only [step,stepActive,onActive,ite_true,setPred_pred,setPred_r32,ite_eq_left rfl,Src.read,ht,ht']
      rfl
  rw [hh,show tick 1566 a n = n + 1 by unfold tick; (repeat' split) <;> omega];rfl
theorem bank (r : Run ar 907 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1360⟩ = ((s.warp l).r32 ⟨1379⟩ &&& 1) := by
  obtain ⟨n,r⟩ := r
  rw [phase904 r (by decide), counter r (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp [b,BitVec.toNat_and,Nat.and_one_is_mod]
  omega

theorem shiftMask (x : BitVec 32) : (x <<< (6 : Nat)) &&& 56 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hh : (!decide (i < 6) && (56 : BitVec 32).getLsbD i) = false :=
    (show ∀ i : Fin 32, (!decide (i.val < 6) && (56 : BitVec 32).getLsbD i.val) = false by decide +kernel) ⟨i,hi⟩
  rw [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft]
  simp at hh;by_cases h : i < 6
  · simp [h]
  · simp [hh (by omega)]

theorem lowMask (x : BitVec 32) : bfe32 false x 4 3 &&& 56 = 0 := by
  change (((x >>> (4 : Nat)) &&& 7) ||| 0) &&& 56 = 0
  rw [BitVec.and_or_distrib_right,BitVec.and_assoc,show (7 : BitVec 32) &&& 56 = 0 by decide];simp

theorem combine (x y z v : BitVec 32) (hx : x &&& 56 = 0) (hy : y &&& 56 = 0)
    (hz : 56 &&& z = z) : (x ||| (y ||| z)) * v = v*z + (x ||| y)*v := by
  have hh : (x ||| y) &&& z = 0 := by
    rw [←hz,←BitVec.and_assoc,BitVec.and_or_distrib_right,hx,hy];simp
  rw [←BitVec.or_assoc,←BitVec.add_eq_or_of_and_eq_zero _ _ hh,BitVec.add_mul,BitVec.add_comm,BitVec.mul_comm z]
theorem e156 (r : Run ar a s) (ha : 156 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨220⟩ = 0 := by
  refine keep (lo:=156) (hi:=1863) (fun i => i.wr32 ⟨220⟩) (fun w => (w l).r32 ⟨220⟩ = 0) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    have h0 := hw
    rw [fr32 _ _ _ h0];exact ht
  · intro t i _ hk;rw [k156] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e907 (r : Run ar a s) (ha : 907 < a ∧ a ≤ 1613) (l : Fin 32) :
    (s.warp l).r32 ⟨859⟩ = (s.warp l).r32 ⟨1360⟩ <<< (14 : Nat) := by
  refine keep (lo:=907) (hi:=1613) (fun i => i.wr32 ⟨859⟩ || i.wr32 ⟨1360⟩) (fun w => (w l).r32 ⟨859⟩ = (w l).r32 ⟨1360⟩ <<< (14 : Nat)) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨h0,h1⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1];exact ht
  · intro t i _ hk;rw [k907] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e908 (r : Run ar a s) (ha : 908 < a ∧ a ≤ 1613) (l : Fin 32) :
    (s.warp l).r32 ⟨860⟩ = (s.warp l).r32 ⟨220⟩ + (s.warp l).r32 ⟨859⟩ := by
  refine keep (lo:=908) (hi:=1613) (fun i => i.wr32 ⟨860⟩ || i.wr32 ⟨220⟩ || i.wr32 ⟨859⟩) (fun w => (w l).r32 ⟨860⟩ = (w l).r32 ⟨220⟩ + (w l).r32 ⟨859⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k908] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e1611 (r : Run ar a s) (ha : 1611 < a ∧ a ≤ 1613) (l : Fin 32) :
    (s.warp l).r32 ⟨1212⟩ = (s.warp l).r32 ⟨1361⟩ <<< (14 : Nat) := by
  refine keep (lo:=1611) (hi:=1613) (fun i => i.wr32 ⟨1212⟩ || i.wr32 ⟨1361⟩) (fun w => (w l).r32 ⟨1212⟩ = (w l).r32 ⟨1361⟩ <<< (14 : Nat)) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨h0,h1⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1];exact ht
  · intro t i _ hk;rw [k1611] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e1612 (r : Run ar a s) (ha : 1612 < a ∧ a ≤ 1613) (l : Fin 32) :
    (s.warp l).r32 ⟨1213⟩ = (s.warp l).r32 ⟨220⟩ + (s.warp l).r32 ⟨1212⟩ := by
  refine keep (lo:=1612) (hi:=1613) (fun i => i.wr32 ⟨1213⟩ || i.wr32 ⟨220⟩ || i.wr32 ⟨1212⟩) (fun w => (w l).r32 ⟨1213⟩ = (w l).r32 ⟨220⟩ + (w l).r32 ⟨1212⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k1612] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl

theorem parity (r : Run ar 1613 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1213⟩ = (s.warp l).r32 ⟨860⟩ := by
  rw [e1612 r (by decide),e908 r (by decide),e907 r (by decide),e1611 r (by decide)]
  obtain ⟨n,r⟩ := r
  rw [phase904 r (by decide),phase1566 r (by decide)]
theorem e34 (r : Run ar a s) (ha : 34 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨4⟩ &&& 56 = 0 := by
  refine keep (lo:=34) (hi:=1863) (fun i => i.wr32 ⟨4⟩) (fun w => (w l).r32 ⟨4⟩ &&& 56 = 0) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    have h0 := hw
    rw [fr32 _ _ _ h0];exact ht
  · intro t i _ hk;rw [k34] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals exact lowMask _
theorem e35 (r : Run ar a s) (ha : 35 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨5⟩ = (s.warp l).r32 ⟨4⟩ ||| 8 := by
  refine keep (lo:=35) (hi:=1863) (fun i => i.wr32 ⟨5⟩ || i.wr32 ⟨4⟩) (fun w => (w l).r32 ⟨5⟩ = (w l).r32 ⟨4⟩ ||| 8) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨h0,h1⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1];exact ht
  · intro t i _ hk;rw [k35] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e36 (r : Run ar a s) (ha : 36 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨6⟩ = (s.warp l).r32 ⟨4⟩ ||| 16 := by
  refine keep (lo:=36) (hi:=1863) (fun i => i.wr32 ⟨6⟩ || i.wr32 ⟨4⟩) (fun w => (w l).r32 ⟨6⟩ = (w l).r32 ⟨4⟩ ||| 16) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨h0,h1⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1];exact ht
  · intro t i _ hk;rw [k36] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e37 (r : Run ar a s) (ha : 37 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨7⟩ = (s.warp l).r32 ⟨4⟩ ||| 24 := by
  refine keep (lo:=37) (hi:=1863) (fun i => i.wr32 ⟨7⟩ || i.wr32 ⟨4⟩) (fun w => (w l).r32 ⟨7⟩ = (w l).r32 ⟨4⟩ ||| 24) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨h0,h1⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1];exact ht
  · intro t i _ hk;rw [k37] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e38 (r : Run ar a s) (ha : 38 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨8⟩ = (s.warp l).r32 ⟨4⟩ ||| 32 := by
  refine keep (lo:=38) (hi:=1863) (fun i => i.wr32 ⟨8⟩ || i.wr32 ⟨4⟩) (fun w => (w l).r32 ⟨8⟩ = (w l).r32 ⟨4⟩ ||| 32) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨h0,h1⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1];exact ht
  · intro t i _ hk;rw [k38] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e39 (r : Run ar a s) (ha : 39 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨9⟩ = (s.warp l).r32 ⟨4⟩ ||| 40 := by
  refine keep (lo:=39) (hi:=1863) (fun i => i.wr32 ⟨9⟩ || i.wr32 ⟨4⟩) (fun w => (w l).r32 ⟨9⟩ = (w l).r32 ⟨4⟩ ||| 40) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨h0,h1⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1];exact ht
  · intro t i _ hk;rw [k39] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e40 (r : Run ar a s) (ha : 40 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨10⟩ = (s.warp l).r32 ⟨4⟩ ||| 48 := by
  refine keep (lo:=40) (hi:=1863) (fun i => i.wr32 ⟨10⟩ || i.wr32 ⟨4⟩) (fun w => (w l).r32 ⟨10⟩ = (w l).r32 ⟨4⟩ ||| 48) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨h0,h1⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1];exact ht
  · intro t i _ hk;rw [k40] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e41 (r : Run ar a s) (ha : 41 < a ∧ a ≤ 1863) (l : Fin 32) :
    (s.warp l).r32 ⟨11⟩ = (s.warp l).r32 ⟨4⟩ ||| 56 := by
  refine keep (lo:=41) (hi:=1863) (fun i => i.wr32 ⟨11⟩ || i.wr32 ⟨4⟩) (fun w => (w l).r32 ⟨11⟩ = (w l).r32 ⟨4⟩ ||| 56) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨h0,h1⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1];exact ht
  · intro t i _ hk;rw [k41] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e194 (r : Run ar a s) (ha : 194 < a ∧ a ≤ 226) (l : Fin 32) :
    (s.warp l).r32 ⟨221⟩ &&& 56 = 0 := by
  refine keep (lo:=194) (hi:=226) (fun i => i.wr32 ⟨221⟩) (fun w => (w l).r32 ⟨221⟩ &&& 56 = 0) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    have h0 := hw
    rw [fr32 _ _ _ h0];exact ht
  · intro t i _ hk;rw [k194] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals split <;> decide
theorem e195 (r : Run ar a s) (ha : 195 < a ∧ a ≤ 226) (l : Fin 32) :
    (s.warp l).r32 ⟨222⟩ = (s.warp l).r32 ⟨221⟩ ||| (s.warp l).r32 ⟨4⟩ := by
  refine keep (lo:=195) (hi:=226) (fun i => i.wr32 ⟨222⟩ || i.wr32 ⟨221⟩ || i.wr32 ⟨4⟩) (fun w => (w l).r32 ⟨222⟩ = (w l).r32 ⟨221⟩ ||| (w l).r32 ⟨4⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k195] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e196 (r : Run ar a s) (ha : 196 < a ∧ a ≤ 226) (l : Fin 32) :
    (s.warp l).r32 ⟨223⟩ = (s.warp l).r32 ⟨221⟩ ||| (s.warp l).r32 ⟨5⟩ := by
  refine keep (lo:=196) (hi:=226) (fun i => i.wr32 ⟨223⟩ || i.wr32 ⟨221⟩ || i.wr32 ⟨5⟩) (fun w => (w l).r32 ⟨223⟩ = (w l).r32 ⟨221⟩ ||| (w l).r32 ⟨5⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k196] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e197 (r : Run ar a s) (ha : 197 < a ∧ a ≤ 226) (l : Fin 32) :
    (s.warp l).r32 ⟨224⟩ = (s.warp l).r32 ⟨221⟩ ||| (s.warp l).r32 ⟨6⟩ := by
  refine keep (lo:=197) (hi:=226) (fun i => i.wr32 ⟨224⟩ || i.wr32 ⟨221⟩ || i.wr32 ⟨6⟩) (fun w => (w l).r32 ⟨224⟩ = (w l).r32 ⟨221⟩ ||| (w l).r32 ⟨6⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k197] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e198 (r : Run ar a s) (ha : 198 < a ∧ a ≤ 226) (l : Fin 32) :
    (s.warp l).r32 ⟨225⟩ = (s.warp l).r32 ⟨221⟩ ||| (s.warp l).r32 ⟨7⟩ := by
  refine keep (lo:=198) (hi:=226) (fun i => i.wr32 ⟨225⟩ || i.wr32 ⟨221⟩ || i.wr32 ⟨7⟩) (fun w => (w l).r32 ⟨225⟩ = (w l).r32 ⟨221⟩ ||| (w l).r32 ⟨7⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k198] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e199 (r : Run ar a s) (ha : 199 < a ∧ a ≤ 226) (l : Fin 32) :
    (s.warp l).r32 ⟨226⟩ = (s.warp l).r32 ⟨221⟩ ||| (s.warp l).r32 ⟨8⟩ := by
  refine keep (lo:=199) (hi:=226) (fun i => i.wr32 ⟨226⟩ || i.wr32 ⟨221⟩ || i.wr32 ⟨8⟩) (fun w => (w l).r32 ⟨226⟩ = (w l).r32 ⟨221⟩ ||| (w l).r32 ⟨8⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k199] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e200 (r : Run ar a s) (ha : 200 < a ∧ a ≤ 226) (l : Fin 32) :
    (s.warp l).r32 ⟨227⟩ = (s.warp l).r32 ⟨221⟩ ||| (s.warp l).r32 ⟨9⟩ := by
  refine keep (lo:=200) (hi:=226) (fun i => i.wr32 ⟨227⟩ || i.wr32 ⟨221⟩ || i.wr32 ⟨9⟩) (fun w => (w l).r32 ⟨227⟩ = (w l).r32 ⟨221⟩ ||| (w l).r32 ⟨9⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k200] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e201 (r : Run ar a s) (ha : 201 < a ∧ a ≤ 226) (l : Fin 32) :
    (s.warp l).r32 ⟨228⟩ = (s.warp l).r32 ⟨221⟩ ||| (s.warp l).r32 ⟨10⟩ := by
  refine keep (lo:=201) (hi:=226) (fun i => i.wr32 ⟨228⟩ || i.wr32 ⟨221⟩ || i.wr32 ⟨10⟩) (fun w => (w l).r32 ⟨228⟩ = (w l).r32 ⟨221⟩ ||| (w l).r32 ⟨10⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k201] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e202 (r : Run ar a s) (ha : 202 < a ∧ a ≤ 226) (l : Fin 32) :
    (s.warp l).r32 ⟨229⟩ = (s.warp l).r32 ⟨221⟩ ||| (s.warp l).r32 ⟨11⟩ := by
  refine keep (lo:=202) (hi:=226) (fun i => i.wr32 ⟨229⟩ || i.wr32 ⟨221⟩ || i.wr32 ⟨11⟩) (fun w => (w l).r32 ⟨229⟩ = (w l).r32 ⟨221⟩ ||| (w l).r32 ⟨11⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k202] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e675 (r : Run ar a s) (ha : 675 < a ∧ a ≤ 691) (l : Fin 32) :
    (s.warp l).r32 ⟨408⟩ &&& 56 = 0 := by
  refine keep (lo:=675) (hi:=691) (fun i => i.wr32 ⟨408⟩) (fun w => (w l).r32 ⟨408⟩ &&& 56 = 0) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    have h0 := hw
    rw [fr32 _ _ _ h0];exact ht
  · intro t i _ hk;rw [k675] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals exact shiftMask _
theorem e676 (r : Run ar a s) (ha : 676 < a ∧ a ≤ 691) (l : Fin 32) :
    (s.warp l).r32 ⟨409⟩ = (s.warp l).r32 ⟨408⟩ ||| (s.warp l).r32 ⟨4⟩ := by
  refine keep (lo:=676) (hi:=691) (fun i => i.wr32 ⟨409⟩ || i.wr32 ⟨408⟩ || i.wr32 ⟨4⟩) (fun w => (w l).r32 ⟨409⟩ = (w l).r32 ⟨408⟩ ||| (w l).r32 ⟨4⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k676] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e677 (r : Run ar a s) (ha : 677 < a ∧ a ≤ 691) (l : Fin 32) :
    (s.warp l).r32 ⟨410⟩ = (s.warp l).r32 ⟨408⟩ ||| (s.warp l).r32 ⟨5⟩ := by
  refine keep (lo:=677) (hi:=691) (fun i => i.wr32 ⟨410⟩ || i.wr32 ⟨408⟩ || i.wr32 ⟨5⟩) (fun w => (w l).r32 ⟨410⟩ = (w l).r32 ⟨408⟩ ||| (w l).r32 ⟨5⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k677] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e678 (r : Run ar a s) (ha : 678 < a ∧ a ≤ 691) (l : Fin 32) :
    (s.warp l).r32 ⟨411⟩ = (s.warp l).r32 ⟨408⟩ ||| (s.warp l).r32 ⟨6⟩ := by
  refine keep (lo:=678) (hi:=691) (fun i => i.wr32 ⟨411⟩ || i.wr32 ⟨408⟩ || i.wr32 ⟨6⟩) (fun w => (w l).r32 ⟨411⟩ = (w l).r32 ⟨408⟩ ||| (w l).r32 ⟨6⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k678] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e679 (r : Run ar a s) (ha : 679 < a ∧ a ≤ 691) (l : Fin 32) :
    (s.warp l).r32 ⟨412⟩ = (s.warp l).r32 ⟨408⟩ ||| (s.warp l).r32 ⟨7⟩ := by
  refine keep (lo:=679) (hi:=691) (fun i => i.wr32 ⟨412⟩ || i.wr32 ⟨408⟩ || i.wr32 ⟨7⟩) (fun w => (w l).r32 ⟨412⟩ = (w l).r32 ⟨408⟩ ||| (w l).r32 ⟨7⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k679] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e680 (r : Run ar a s) (ha : 680 < a ∧ a ≤ 691) (l : Fin 32) :
    (s.warp l).r32 ⟨413⟩ = (s.warp l).r32 ⟨408⟩ ||| (s.warp l).r32 ⟨8⟩ := by
  refine keep (lo:=680) (hi:=691) (fun i => i.wr32 ⟨413⟩ || i.wr32 ⟨408⟩ || i.wr32 ⟨8⟩) (fun w => (w l).r32 ⟨413⟩ = (w l).r32 ⟨408⟩ ||| (w l).r32 ⟨8⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k680] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e681 (r : Run ar a s) (ha : 681 < a ∧ a ≤ 691) (l : Fin 32) :
    (s.warp l).r32 ⟨414⟩ = (s.warp l).r32 ⟨408⟩ ||| (s.warp l).r32 ⟨9⟩ := by
  refine keep (lo:=681) (hi:=691) (fun i => i.wr32 ⟨414⟩ || i.wr32 ⟨408⟩ || i.wr32 ⟨9⟩) (fun w => (w l).r32 ⟨414⟩ = (w l).r32 ⟨408⟩ ||| (w l).r32 ⟨9⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k681] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e682 (r : Run ar a s) (ha : 682 < a ∧ a ≤ 691) (l : Fin 32) :
    (s.warp l).r32 ⟨415⟩ = (s.warp l).r32 ⟨408⟩ ||| (s.warp l).r32 ⟨10⟩ := by
  refine keep (lo:=682) (hi:=691) (fun i => i.wr32 ⟨415⟩ || i.wr32 ⟨408⟩ || i.wr32 ⟨10⟩) (fun w => (w l).r32 ⟨415⟩ = (w l).r32 ⟨408⟩ ||| (w l).r32 ⟨10⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k682] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e683 (r : Run ar a s) (ha : 683 < a ∧ a ≤ 691) (l : Fin 32) :
    (s.warp l).r32 ⟨416⟩ = (s.warp l).r32 ⟨408⟩ ||| (s.warp l).r32 ⟨11⟩ := by
  refine keep (lo:=683) (hi:=691) (fun i => i.wr32 ⟨416⟩ || i.wr32 ⟨408⟩ || i.wr32 ⟨11⟩) (fun w => (w l).r32 ⟨416⟩ = (w l).r32 ⟨408⟩ ||| (w l).r32 ⟨11⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k683] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e1570 (r : Run ar a s) (ha : 1570 < a ∧ a ≤ 1602) (l : Fin 32) :
    (s.warp l).r32 ⟨1187⟩ &&& 56 = 0 := by
  refine keep (lo:=1570) (hi:=1602) (fun i => i.wr32 ⟨1187⟩) (fun w => (w l).r32 ⟨1187⟩ &&& 56 = 0) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    have h0 := hw
    rw [fr32 _ _ _ h0];exact ht
  · intro t i _ hk;rw [k1570] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals exact shiftMask _
theorem e1571 (r : Run ar a s) (ha : 1571 < a ∧ a ≤ 1602) (l : Fin 32) :
    (s.warp l).r32 ⟨1188⟩ = (s.warp l).r32 ⟨1187⟩ ||| (s.warp l).r32 ⟨4⟩ := by
  refine keep (lo:=1571) (hi:=1602) (fun i => i.wr32 ⟨1188⟩ || i.wr32 ⟨1187⟩ || i.wr32 ⟨4⟩) (fun w => (w l).r32 ⟨1188⟩ = (w l).r32 ⟨1187⟩ ||| (w l).r32 ⟨4⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k1571] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e1572 (r : Run ar a s) (ha : 1572 < a ∧ a ≤ 1602) (l : Fin 32) :
    (s.warp l).r32 ⟨1189⟩ = (s.warp l).r32 ⟨1187⟩ ||| (s.warp l).r32 ⟨5⟩ := by
  refine keep (lo:=1572) (hi:=1602) (fun i => i.wr32 ⟨1189⟩ || i.wr32 ⟨1187⟩ || i.wr32 ⟨5⟩) (fun w => (w l).r32 ⟨1189⟩ = (w l).r32 ⟨1187⟩ ||| (w l).r32 ⟨5⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k1572] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e1573 (r : Run ar a s) (ha : 1573 < a ∧ a ≤ 1602) (l : Fin 32) :
    (s.warp l).r32 ⟨1190⟩ = (s.warp l).r32 ⟨1187⟩ ||| (s.warp l).r32 ⟨6⟩ := by
  refine keep (lo:=1573) (hi:=1602) (fun i => i.wr32 ⟨1190⟩ || i.wr32 ⟨1187⟩ || i.wr32 ⟨6⟩) (fun w => (w l).r32 ⟨1190⟩ = (w l).r32 ⟨1187⟩ ||| (w l).r32 ⟨6⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k1573] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e1574 (r : Run ar a s) (ha : 1574 < a ∧ a ≤ 1602) (l : Fin 32) :
    (s.warp l).r32 ⟨1191⟩ = (s.warp l).r32 ⟨1187⟩ ||| (s.warp l).r32 ⟨7⟩ := by
  refine keep (lo:=1574) (hi:=1602) (fun i => i.wr32 ⟨1191⟩ || i.wr32 ⟨1187⟩ || i.wr32 ⟨7⟩) (fun w => (w l).r32 ⟨1191⟩ = (w l).r32 ⟨1187⟩ ||| (w l).r32 ⟨7⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k1574] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e1575 (r : Run ar a s) (ha : 1575 < a ∧ a ≤ 1602) (l : Fin 32) :
    (s.warp l).r32 ⟨1192⟩ = (s.warp l).r32 ⟨1187⟩ ||| (s.warp l).r32 ⟨8⟩ := by
  refine keep (lo:=1575) (hi:=1602) (fun i => i.wr32 ⟨1192⟩ || i.wr32 ⟨1187⟩ || i.wr32 ⟨8⟩) (fun w => (w l).r32 ⟨1192⟩ = (w l).r32 ⟨1187⟩ ||| (w l).r32 ⟨8⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k1575] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e1576 (r : Run ar a s) (ha : 1576 < a ∧ a ≤ 1602) (l : Fin 32) :
    (s.warp l).r32 ⟨1193⟩ = (s.warp l).r32 ⟨1187⟩ ||| (s.warp l).r32 ⟨9⟩ := by
  refine keep (lo:=1576) (hi:=1602) (fun i => i.wr32 ⟨1193⟩ || i.wr32 ⟨1187⟩ || i.wr32 ⟨9⟩) (fun w => (w l).r32 ⟨1193⟩ = (w l).r32 ⟨1187⟩ ||| (w l).r32 ⟨9⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k1576] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e1577 (r : Run ar a s) (ha : 1577 < a ∧ a ≤ 1602) (l : Fin 32) :
    (s.warp l).r32 ⟨1194⟩ = (s.warp l).r32 ⟨1187⟩ ||| (s.warp l).r32 ⟨10⟩ := by
  refine keep (lo:=1577) (hi:=1602) (fun i => i.wr32 ⟨1194⟩ || i.wr32 ⟨1187⟩ || i.wr32 ⟨10⟩) (fun w => (w l).r32 ⟨1194⟩ = (w l).r32 ⟨1187⟩ ||| (w l).r32 ⟨10⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k1577] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e1578 (r : Run ar a s) (ha : 1578 < a ∧ a ≤ 1602) (l : Fin 32) :
    (s.warp l).r32 ⟨1195⟩ = (s.warp l).r32 ⟨1187⟩ ||| (s.warp l).r32 ⟨11⟩ := by
  refine keep (lo:=1578) (hi:=1602) (fun i => i.wr32 ⟨1195⟩ || i.wr32 ⟨1187⟩ || i.wr32 ⟨11⟩) (fun w => (w l).r32 ⟨1195⟩ = (w l).r32 ⟨1187⟩ ||| (w l).r32 ⟨11⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k1578] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e1650 (r : Run ar a s) (ha : 1650 < a ∧ a ≤ 1730) (l : Fin 32) :
    (s.warp l).r32 ⟨1246⟩ &&& 56 = 0 := by
  refine keep (lo:=1650) (hi:=1730) (fun i => i.wr32 ⟨1246⟩) (fun w => (w l).r32 ⟨1246⟩ &&& 56 = 0) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    have h0 := hw
    rw [fr32 _ _ _ h0];exact ht
  · intro t i _ hk;rw [k1650] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals exact shiftMask _
theorem e1651 (r : Run ar a s) (ha : 1651 < a ∧ a ≤ 1730) (l : Fin 32) :
    (s.warp l).r32 ⟨1247⟩ = (s.warp l).r32 ⟨1246⟩ ||| (s.warp l).r32 ⟨4⟩ := by
  refine keep (lo:=1651) (hi:=1730) (fun i => i.wr32 ⟨1247⟩ || i.wr32 ⟨1246⟩ || i.wr32 ⟨4⟩) (fun w => (w l).r32 ⟨1247⟩ = (w l).r32 ⟨1246⟩ ||| (w l).r32 ⟨4⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k1651] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e1652 (r : Run ar a s) (ha : 1652 < a ∧ a ≤ 1730) (l : Fin 32) :
    (s.warp l).r32 ⟨1248⟩ = (s.warp l).r32 ⟨1246⟩ ||| (s.warp l).r32 ⟨5⟩ := by
  refine keep (lo:=1652) (hi:=1730) (fun i => i.wr32 ⟨1248⟩ || i.wr32 ⟨1246⟩ || i.wr32 ⟨5⟩) (fun w => (w l).r32 ⟨1248⟩ = (w l).r32 ⟨1246⟩ ||| (w l).r32 ⟨5⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k1652] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e1653 (r : Run ar a s) (ha : 1653 < a ∧ a ≤ 1730) (l : Fin 32) :
    (s.warp l).r32 ⟨1249⟩ = (s.warp l).r32 ⟨1246⟩ ||| (s.warp l).r32 ⟨6⟩ := by
  refine keep (lo:=1653) (hi:=1730) (fun i => i.wr32 ⟨1249⟩ || i.wr32 ⟨1246⟩ || i.wr32 ⟨6⟩) (fun w => (w l).r32 ⟨1249⟩ = (w l).r32 ⟨1246⟩ ||| (w l).r32 ⟨6⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k1653] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e1654 (r : Run ar a s) (ha : 1654 < a ∧ a ≤ 1730) (l : Fin 32) :
    (s.warp l).r32 ⟨1250⟩ = (s.warp l).r32 ⟨1246⟩ ||| (s.warp l).r32 ⟨7⟩ := by
  refine keep (lo:=1654) (hi:=1730) (fun i => i.wr32 ⟨1250⟩ || i.wr32 ⟨1246⟩ || i.wr32 ⟨7⟩) (fun w => (w l).r32 ⟨1250⟩ = (w l).r32 ⟨1246⟩ ||| (w l).r32 ⟨7⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k1654] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e1655 (r : Run ar a s) (ha : 1655 < a ∧ a ≤ 1730) (l : Fin 32) :
    (s.warp l).r32 ⟨1251⟩ = (s.warp l).r32 ⟨1246⟩ ||| (s.warp l).r32 ⟨8⟩ := by
  refine keep (lo:=1655) (hi:=1730) (fun i => i.wr32 ⟨1251⟩ || i.wr32 ⟨1246⟩ || i.wr32 ⟨8⟩) (fun w => (w l).r32 ⟨1251⟩ = (w l).r32 ⟨1246⟩ ||| (w l).r32 ⟨8⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k1655] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e1656 (r : Run ar a s) (ha : 1656 < a ∧ a ≤ 1730) (l : Fin 32) :
    (s.warp l).r32 ⟨1252⟩ = (s.warp l).r32 ⟨1246⟩ ||| (s.warp l).r32 ⟨9⟩ := by
  refine keep (lo:=1656) (hi:=1730) (fun i => i.wr32 ⟨1252⟩ || i.wr32 ⟨1246⟩ || i.wr32 ⟨9⟩) (fun w => (w l).r32 ⟨1252⟩ = (w l).r32 ⟨1246⟩ ||| (w l).r32 ⟨9⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k1656] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e1657 (r : Run ar a s) (ha : 1657 < a ∧ a ≤ 1730) (l : Fin 32) :
    (s.warp l).r32 ⟨1253⟩ = (s.warp l).r32 ⟨1246⟩ ||| (s.warp l).r32 ⟨10⟩ := by
  refine keep (lo:=1657) (hi:=1730) (fun i => i.wr32 ⟨1253⟩ || i.wr32 ⟨1246⟩ || i.wr32 ⟨10⟩) (fun w => (w l).r32 ⟨1253⟩ = (w l).r32 ⟨1246⟩ ||| (w l).r32 ⟨10⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k1657] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e1658 (r : Run ar a s) (ha : 1658 < a ∧ a ≤ 1730) (l : Fin 32) :
    (s.warp l).r32 ⟨1254⟩ = (s.warp l).r32 ⟨1246⟩ ||| (s.warp l).r32 ⟨11⟩ := by
  refine keep (lo:=1658) (hi:=1730) (fun i => i.wr32 ⟨1254⟩ || i.wr32 ⟨1246⟩ || i.wr32 ⟨11⟩) (fun w => (w l).r32 ⟨1254⟩ = (w l).r32 ⟨1246⟩ ||| (w l).r32 ⟨11⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k1658] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem e203 (r : Run ar a s) (ha : 203 < a ∧ a ≤ 210) (l : Fin 32) :
    (s.warp l).r32 ⟨230⟩ = (s.warp l).r32 ⟨222⟩ * (s.warp l).r32 ⟨91⟩ := by
  refine keep (lo:=203) (hi:=210) (fun i => i.wr32 ⟨230⟩ || i.wr32 ⟨222⟩ || i.wr32 ⟨91⟩) (fun w => (w l).r32 ⟨230⟩ = (w l).r32 ⟨222⟩ * (w l).r32 ⟨91⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k203] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem mad204 (r : Run ar 204 s) (l : Fin 32) :
    (s.warp l).r32 ⟨223⟩ * (s.warp l).r32 ⟨91⟩ =
    (s.warp l).r32 ⟨91⟩ * 8 + (s.warp l).r32 ⟨230⟩ := by
  rw [e203 r (by decide),e196 r (by decide),e195 r (by decide),e35 r (by decide)]
  exact combine _ _ _ _ (e194 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad205 (r : Run ar 205 s) (l : Fin 32) :
    (s.warp l).r32 ⟨224⟩ * (s.warp l).r32 ⟨91⟩ =
    (s.warp l).r32 ⟨91⟩ * 16 + (s.warp l).r32 ⟨230⟩ := by
  rw [e203 r (by decide),e197 r (by decide),e195 r (by decide),e36 r (by decide)]
  exact combine _ _ _ _ (e194 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad206 (r : Run ar 206 s) (l : Fin 32) :
    (s.warp l).r32 ⟨225⟩ * (s.warp l).r32 ⟨91⟩ =
    (s.warp l).r32 ⟨91⟩ * 24 + (s.warp l).r32 ⟨230⟩ := by
  rw [e203 r (by decide),e198 r (by decide),e195 r (by decide),e37 r (by decide)]
  exact combine _ _ _ _ (e194 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad207 (r : Run ar 207 s) (l : Fin 32) :
    (s.warp l).r32 ⟨226⟩ * (s.warp l).r32 ⟨91⟩ =
    (s.warp l).r32 ⟨91⟩ * 32 + (s.warp l).r32 ⟨230⟩ := by
  rw [e203 r (by decide),e199 r (by decide),e195 r (by decide),e38 r (by decide)]
  exact combine _ _ _ _ (e194 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad208 (r : Run ar 208 s) (l : Fin 32) :
    (s.warp l).r32 ⟨227⟩ * (s.warp l).r32 ⟨91⟩ =
    (s.warp l).r32 ⟨91⟩ * 40 + (s.warp l).r32 ⟨230⟩ := by
  rw [e203 r (by decide),e200 r (by decide),e195 r (by decide),e39 r (by decide)]
  exact combine _ _ _ _ (e194 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad209 (r : Run ar 209 s) (l : Fin 32) :
    (s.warp l).r32 ⟨228⟩ * (s.warp l).r32 ⟨91⟩ =
    (s.warp l).r32 ⟨91⟩ * 48 + (s.warp l).r32 ⟨230⟩ := by
  rw [e203 r (by decide),e201 r (by decide),e195 r (by decide),e40 r (by decide)]
  exact combine _ _ _ _ (e194 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad210 (r : Run ar 210 s) (l : Fin 32) :
    (s.warp l).r32 ⟨229⟩ * (s.warp l).r32 ⟨91⟩ =
    (s.warp l).r32 ⟨91⟩ * 56 + (s.warp l).r32 ⟨230⟩ := by
  rw [e203 r (by decide),e202 r (by decide),e195 r (by decide),e41 r (by decide)]
  exact combine _ _ _ _ (e194 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem e219 (r : Run ar a s) (ha : 219 < a ∧ a ≤ 226) (l : Fin 32) :
    (s.warp l).r32 ⟨238⟩ = (s.warp l).r32 ⟨222⟩ * (s.warp l).r32 ⟨92⟩ := by
  refine keep (lo:=219) (hi:=226) (fun i => i.wr32 ⟨238⟩ || i.wr32 ⟨222⟩ || i.wr32 ⟨92⟩) (fun w => (w l).r32 ⟨238⟩ = (w l).r32 ⟨222⟩ * (w l).r32 ⟨92⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k219] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem mad220 (r : Run ar 220 s) (l : Fin 32) :
    (s.warp l).r32 ⟨223⟩ * (s.warp l).r32 ⟨92⟩ =
    (s.warp l).r32 ⟨92⟩ * 8 + (s.warp l).r32 ⟨238⟩ := by
  rw [e219 r (by decide),e196 r (by decide),e195 r (by decide),e35 r (by decide)]
  exact combine _ _ _ _ (e194 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad221 (r : Run ar 221 s) (l : Fin 32) :
    (s.warp l).r32 ⟨224⟩ * (s.warp l).r32 ⟨92⟩ =
    (s.warp l).r32 ⟨92⟩ * 16 + (s.warp l).r32 ⟨238⟩ := by
  rw [e219 r (by decide),e197 r (by decide),e195 r (by decide),e36 r (by decide)]
  exact combine _ _ _ _ (e194 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad222 (r : Run ar 222 s) (l : Fin 32) :
    (s.warp l).r32 ⟨225⟩ * (s.warp l).r32 ⟨92⟩ =
    (s.warp l).r32 ⟨92⟩ * 24 + (s.warp l).r32 ⟨238⟩ := by
  rw [e219 r (by decide),e198 r (by decide),e195 r (by decide),e37 r (by decide)]
  exact combine _ _ _ _ (e194 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad223 (r : Run ar 223 s) (l : Fin 32) :
    (s.warp l).r32 ⟨226⟩ * (s.warp l).r32 ⟨92⟩ =
    (s.warp l).r32 ⟨92⟩ * 32 + (s.warp l).r32 ⟨238⟩ := by
  rw [e219 r (by decide),e199 r (by decide),e195 r (by decide),e38 r (by decide)]
  exact combine _ _ _ _ (e194 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad224 (r : Run ar 224 s) (l : Fin 32) :
    (s.warp l).r32 ⟨227⟩ * (s.warp l).r32 ⟨92⟩ =
    (s.warp l).r32 ⟨92⟩ * 40 + (s.warp l).r32 ⟨238⟩ := by
  rw [e219 r (by decide),e200 r (by decide),e195 r (by decide),e39 r (by decide)]
  exact combine _ _ _ _ (e194 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad225 (r : Run ar 225 s) (l : Fin 32) :
    (s.warp l).r32 ⟨228⟩ * (s.warp l).r32 ⟨92⟩ =
    (s.warp l).r32 ⟨92⟩ * 48 + (s.warp l).r32 ⟨238⟩ := by
  rw [e219 r (by decide),e201 r (by decide),e195 r (by decide),e40 r (by decide)]
  exact combine _ _ _ _ (e194 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad226 (r : Run ar 226 s) (l : Fin 32) :
    (s.warp l).r32 ⟨229⟩ * (s.warp l).r32 ⟨92⟩ =
    (s.warp l).r32 ⟨92⟩ * 56 + (s.warp l).r32 ⟨238⟩ := by
  rw [e219 r (by decide),e202 r (by decide),e195 r (by decide),e41 r (by decide)]
  exact combine _ _ _ _ (e194 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem e684 (r : Run ar a s) (ha : 684 < a ∧ a ≤ 691) (l : Fin 32) :
    (s.warp l).r32 ⟨417⟩ = (s.warp l).r32 ⟨409⟩ * (s.warp l).r32 ⟨90⟩ := by
  refine keep (lo:=684) (hi:=691) (fun i => i.wr32 ⟨417⟩ || i.wr32 ⟨409⟩ || i.wr32 ⟨90⟩) (fun w => (w l).r32 ⟨417⟩ = (w l).r32 ⟨409⟩ * (w l).r32 ⟨90⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k684] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem mad685 (r : Run ar 685 s) (l : Fin 32) :
    (s.warp l).r32 ⟨410⟩ * (s.warp l).r32 ⟨90⟩ =
    (s.warp l).r32 ⟨90⟩ * 8 + (s.warp l).r32 ⟨417⟩ := by
  rw [e684 r (by decide),e677 r (by decide),e676 r (by decide),e35 r (by decide)]
  exact combine _ _ _ _ (e675 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad686 (r : Run ar 686 s) (l : Fin 32) :
    (s.warp l).r32 ⟨411⟩ * (s.warp l).r32 ⟨90⟩ =
    (s.warp l).r32 ⟨90⟩ * 16 + (s.warp l).r32 ⟨417⟩ := by
  rw [e684 r (by decide),e678 r (by decide),e676 r (by decide),e36 r (by decide)]
  exact combine _ _ _ _ (e675 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad687 (r : Run ar 687 s) (l : Fin 32) :
    (s.warp l).r32 ⟨412⟩ * (s.warp l).r32 ⟨90⟩ =
    (s.warp l).r32 ⟨90⟩ * 24 + (s.warp l).r32 ⟨417⟩ := by
  rw [e684 r (by decide),e679 r (by decide),e676 r (by decide),e37 r (by decide)]
  exact combine _ _ _ _ (e675 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad688 (r : Run ar 688 s) (l : Fin 32) :
    (s.warp l).r32 ⟨413⟩ * (s.warp l).r32 ⟨90⟩ =
    (s.warp l).r32 ⟨90⟩ * 32 + (s.warp l).r32 ⟨417⟩ := by
  rw [e684 r (by decide),e680 r (by decide),e676 r (by decide),e38 r (by decide)]
  exact combine _ _ _ _ (e675 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad689 (r : Run ar 689 s) (l : Fin 32) :
    (s.warp l).r32 ⟨414⟩ * (s.warp l).r32 ⟨90⟩ =
    (s.warp l).r32 ⟨90⟩ * 40 + (s.warp l).r32 ⟨417⟩ := by
  rw [e684 r (by decide),e681 r (by decide),e676 r (by decide),e39 r (by decide)]
  exact combine _ _ _ _ (e675 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad690 (r : Run ar 690 s) (l : Fin 32) :
    (s.warp l).r32 ⟨415⟩ * (s.warp l).r32 ⟨90⟩ =
    (s.warp l).r32 ⟨90⟩ * 48 + (s.warp l).r32 ⟨417⟩ := by
  rw [e684 r (by decide),e682 r (by decide),e676 r (by decide),e40 r (by decide)]
  exact combine _ _ _ _ (e675 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad691 (r : Run ar 691 s) (l : Fin 32) :
    (s.warp l).r32 ⟨416⟩ * (s.warp l).r32 ⟨90⟩ =
    (s.warp l).r32 ⟨90⟩ * 56 + (s.warp l).r32 ⟨417⟩ := by
  rw [e684 r (by decide),e683 r (by decide),e676 r (by decide),e41 r (by decide)]
  exact combine _ _ _ _ (e675 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem e1579 (r : Run ar a s) (ha : 1579 < a ∧ a ≤ 1586) (l : Fin 32) :
    (s.warp l).r32 ⟨1196⟩ = (s.warp l).r32 ⟨1188⟩ * (s.warp l).r32 ⟨91⟩ := by
  refine keep (lo:=1579) (hi:=1586) (fun i => i.wr32 ⟨1196⟩ || i.wr32 ⟨1188⟩ || i.wr32 ⟨91⟩) (fun w => (w l).r32 ⟨1196⟩ = (w l).r32 ⟨1188⟩ * (w l).r32 ⟨91⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k1579] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem mad1580 (r : Run ar 1580 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1189⟩ * (s.warp l).r32 ⟨91⟩ =
    (s.warp l).r32 ⟨91⟩ * 8 + (s.warp l).r32 ⟨1196⟩ := by
  rw [e1579 r (by decide),e1572 r (by decide),e1571 r (by decide),e35 r (by decide)]
  exact combine _ _ _ _ (e1570 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad1581 (r : Run ar 1581 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1190⟩ * (s.warp l).r32 ⟨91⟩ =
    (s.warp l).r32 ⟨91⟩ * 16 + (s.warp l).r32 ⟨1196⟩ := by
  rw [e1579 r (by decide),e1573 r (by decide),e1571 r (by decide),e36 r (by decide)]
  exact combine _ _ _ _ (e1570 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad1582 (r : Run ar 1582 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1191⟩ * (s.warp l).r32 ⟨91⟩ =
    (s.warp l).r32 ⟨91⟩ * 24 + (s.warp l).r32 ⟨1196⟩ := by
  rw [e1579 r (by decide),e1574 r (by decide),e1571 r (by decide),e37 r (by decide)]
  exact combine _ _ _ _ (e1570 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad1583 (r : Run ar 1583 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1192⟩ * (s.warp l).r32 ⟨91⟩ =
    (s.warp l).r32 ⟨91⟩ * 32 + (s.warp l).r32 ⟨1196⟩ := by
  rw [e1579 r (by decide),e1575 r (by decide),e1571 r (by decide),e38 r (by decide)]
  exact combine _ _ _ _ (e1570 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad1584 (r : Run ar 1584 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1193⟩ * (s.warp l).r32 ⟨91⟩ =
    (s.warp l).r32 ⟨91⟩ * 40 + (s.warp l).r32 ⟨1196⟩ := by
  rw [e1579 r (by decide),e1576 r (by decide),e1571 r (by decide),e39 r (by decide)]
  exact combine _ _ _ _ (e1570 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad1585 (r : Run ar 1585 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1194⟩ * (s.warp l).r32 ⟨91⟩ =
    (s.warp l).r32 ⟨91⟩ * 48 + (s.warp l).r32 ⟨1196⟩ := by
  rw [e1579 r (by decide),e1577 r (by decide),e1571 r (by decide),e40 r (by decide)]
  exact combine _ _ _ _ (e1570 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad1586 (r : Run ar 1586 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1195⟩ * (s.warp l).r32 ⟨91⟩ =
    (s.warp l).r32 ⟨91⟩ * 56 + (s.warp l).r32 ⟨1196⟩ := by
  rw [e1579 r (by decide),e1578 r (by decide),e1571 r (by decide),e41 r (by decide)]
  exact combine _ _ _ _ (e1570 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem e1595 (r : Run ar a s) (ha : 1595 < a ∧ a ≤ 1602) (l : Fin 32) :
    (s.warp l).r32 ⟨1204⟩ = (s.warp l).r32 ⟨1188⟩ * (s.warp l).r32 ⟨92⟩ := by
  refine keep (lo:=1595) (hi:=1602) (fun i => i.wr32 ⟨1204⟩ || i.wr32 ⟨1188⟩ || i.wr32 ⟨92⟩) (fun w => (w l).r32 ⟨1204⟩ = (w l).r32 ⟨1188⟩ * (w l).r32 ⟨92⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k1595] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem mad1596 (r : Run ar 1596 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1189⟩ * (s.warp l).r32 ⟨92⟩ =
    (s.warp l).r32 ⟨92⟩ * 8 + (s.warp l).r32 ⟨1204⟩ := by
  rw [e1595 r (by decide),e1572 r (by decide),e1571 r (by decide),e35 r (by decide)]
  exact combine _ _ _ _ (e1570 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad1597 (r : Run ar 1597 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1190⟩ * (s.warp l).r32 ⟨92⟩ =
    (s.warp l).r32 ⟨92⟩ * 16 + (s.warp l).r32 ⟨1204⟩ := by
  rw [e1595 r (by decide),e1573 r (by decide),e1571 r (by decide),e36 r (by decide)]
  exact combine _ _ _ _ (e1570 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad1598 (r : Run ar 1598 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1191⟩ * (s.warp l).r32 ⟨92⟩ =
    (s.warp l).r32 ⟨92⟩ * 24 + (s.warp l).r32 ⟨1204⟩ := by
  rw [e1595 r (by decide),e1574 r (by decide),e1571 r (by decide),e37 r (by decide)]
  exact combine _ _ _ _ (e1570 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad1599 (r : Run ar 1599 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1192⟩ * (s.warp l).r32 ⟨92⟩ =
    (s.warp l).r32 ⟨92⟩ * 32 + (s.warp l).r32 ⟨1204⟩ := by
  rw [e1595 r (by decide),e1575 r (by decide),e1571 r (by decide),e38 r (by decide)]
  exact combine _ _ _ _ (e1570 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad1600 (r : Run ar 1600 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1193⟩ * (s.warp l).r32 ⟨92⟩ =
    (s.warp l).r32 ⟨92⟩ * 40 + (s.warp l).r32 ⟨1204⟩ := by
  rw [e1595 r (by decide),e1576 r (by decide),e1571 r (by decide),e39 r (by decide)]
  exact combine _ _ _ _ (e1570 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad1601 (r : Run ar 1601 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1194⟩ * (s.warp l).r32 ⟨92⟩ =
    (s.warp l).r32 ⟨92⟩ * 48 + (s.warp l).r32 ⟨1204⟩ := by
  rw [e1595 r (by decide),e1577 r (by decide),e1571 r (by decide),e40 r (by decide)]
  exact combine _ _ _ _ (e1570 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad1602 (r : Run ar 1602 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1195⟩ * (s.warp l).r32 ⟨92⟩ =
    (s.warp l).r32 ⟨92⟩ * 56 + (s.warp l).r32 ⟨1204⟩ := by
  rw [e1595 r (by decide),e1578 r (by decide),e1571 r (by decide),e41 r (by decide)]
  exact combine _ _ _ _ (e1570 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem e1723 (r : Run ar a s) (ha : 1723 < a ∧ a ≤ 1730) (l : Fin 32) :
    (s.warp l).r32 ⟨1319⟩ = (s.warp l).r32 ⟨1247⟩ * (s.warp l).r32 ⟨93⟩ := by
  refine keep (lo:=1723) (hi:=1730) (fun i => i.wr32 ⟨1319⟩ || i.wr32 ⟨1247⟩ || i.wr32 ⟨93⟩) (fun w => (w l).r32 ⟨1319⟩ = (w l).r32 ⟨1247⟩ * (w l).r32 ⟨93⟩) ?_ (by decide +kernel) ?_ r ha
  · intro i t hw ht
    simp only [Bool.or_eq_false_iff] at hw
    obtain ⟨⟨h0,h1⟩,h2⟩ := hw
    rw [fr32 _ _ _ h0, fr32 _ _ _ h1, fr32 _ _ _ h2];exact ht
  · intro t i _ hk;rw [k1723] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read]
    all_goals rfl
theorem mad1724 (r : Run ar 1724 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1248⟩ * (s.warp l).r32 ⟨93⟩ =
    (s.warp l).r32 ⟨93⟩ * 8 + (s.warp l).r32 ⟨1319⟩ := by
  rw [e1723 r (by decide),e1652 r (by decide),e1651 r (by decide),e35 r (by decide)]
  exact combine _ _ _ _ (e1650 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad1725 (r : Run ar 1725 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1249⟩ * (s.warp l).r32 ⟨93⟩ =
    (s.warp l).r32 ⟨93⟩ * 16 + (s.warp l).r32 ⟨1319⟩ := by
  rw [e1723 r (by decide),e1653 r (by decide),e1651 r (by decide),e36 r (by decide)]
  exact combine _ _ _ _ (e1650 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad1726 (r : Run ar 1726 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1250⟩ * (s.warp l).r32 ⟨93⟩ =
    (s.warp l).r32 ⟨93⟩ * 24 + (s.warp l).r32 ⟨1319⟩ := by
  rw [e1723 r (by decide),e1654 r (by decide),e1651 r (by decide),e37 r (by decide)]
  exact combine _ _ _ _ (e1650 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad1727 (r : Run ar 1727 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1251⟩ * (s.warp l).r32 ⟨93⟩ =
    (s.warp l).r32 ⟨93⟩ * 32 + (s.warp l).r32 ⟨1319⟩ := by
  rw [e1723 r (by decide),e1655 r (by decide),e1651 r (by decide),e38 r (by decide)]
  exact combine _ _ _ _ (e1650 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad1728 (r : Run ar 1728 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1252⟩ * (s.warp l).r32 ⟨93⟩ =
    (s.warp l).r32 ⟨93⟩ * 40 + (s.warp l).r32 ⟨1319⟩ := by
  rw [e1723 r (by decide),e1656 r (by decide),e1651 r (by decide),e39 r (by decide)]
  exact combine _ _ _ _ (e1650 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad1729 (r : Run ar 1729 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1253⟩ * (s.warp l).r32 ⟨93⟩ =
    (s.warp l).r32 ⟨93⟩ * 48 + (s.warp l).r32 ⟨1319⟩ := by
  rw [e1723 r (by decide),e1657 r (by decide),e1651 r (by decide),e40 r (by decide)]
  exact combine _ _ _ _ (e1650 r (by decide) _) (e34 r (by decide) _) (by decide)
theorem mad1730 (r : Run ar 1730 s) (l : Fin 32) :
    (s.warp l).r32 ⟨1254⟩ * (s.warp l).r32 ⟨93⟩ =
    (s.warp l).r32 ⟨93⟩ * 56 + (s.warp l).r32 ⟨1319⟩ := by
  rw [e1723 r (by decide),e1658 r (by decide),e1651 r (by decide),e41 r (by decide)]
  exact combine _ _ _ _ (e1650 r (by decide) _) (e34 r (by decide) _) (by decide)
end FA.Replay
--- AGENT
