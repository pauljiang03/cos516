import Agent.FlashAttention.KernelB
import Agent.FlashAttention.Helper.Congruence

--- AGENT
namespace Pack
open Instr
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option autoImplicit false

-- Expanded trace with both the refresh-time and the original conversions.
def D (k : Nat) : Reg32 := ⟨863+k⟩
def X (k : Nat) : Reg32 := ⟨1388+8*(k/4)-2*(k%4)⟩
def Y (k : Nat) : Reg32 := ⟨(X k).id-1⟩
def pack (k : Nat) := cvt_rn_f16x2_f32 (D k) (.reg (X k)) (.reg (Y k))
def V := flashAttentionB.take 868 ++ ((List.range 8).flatMap fun j =>
  ((List.range 4).map fun m => pack (4*j+m)) ++ ((flashAttentionB.drop (868+j)).take 1)) ++ flashAttentionB.drop 876

def cold (a : Nat) := (820 ≤ a && a < 852)
def hot (a : Nat) := 868 ≤ a && a < 908 && (a-868)%5 < 4
def cut (b : Bool) (a : Nat) := if b then hot a else cold a
def pos (b : Bool) : Nat → Nat
 | 0 => 0
 | a+1 => pos b a + if cut b a then 0 else 1

def trim (b : Bool) : Nat → List Instr → List Instr
 | _, [] => []
 | a, i::is => if cut b a then trim b (a+1) is else i :: trim b (a+1) is

def K (b : Bool) := trim b 0 V
theorem packed : K true = flashAttentionB := by rfl
theorem vl : V.length = 1767 := by decide +kernel

variable {a d : Nat} {b : Bool} {i : Instr}
theorem pm (b : Bool) (a d : Nat) (h : a ≤ d) : pos b a ≤ pos b d := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [pos];omega

theorem up (h : cut b a = false) : pos b (a+1) = pos b a+1 := by rw [pos,h]; rfl
theorem flat (h : cut b a = true) : pos b (a+1) = pos b a := by rw [pos,h]; rfl

theorem look (hk : V[a]? = some i) (hc : cut b a = false) : (K b)[pos b a]? = some i := by
  suffices ∀ (L : List Instr) (j n : Nat), L[n]? = some i → cut b (j+n) = false →
      (trim b j L)[pos b (j+n)-pos b j]? = some i by
    simpa [K,show pos b 0 = 0 from rfl] using this V 0 a hk (by simpa using hc)
  intro L
  induction L with
  | nil => simp
  | cons x xs ih =>
    intro j n he h
    cases n with
    | zero => rw [Nat.add_zero] at h;simpa [trim,h] using he
    | succ n =>
      rw [show j+n.succ = j+1+n by omega] at h ⊢
      have ht := ih (j+1) n (by simpa using he) h
      have := pm b (j+1) (j+1+n) (by omega)
      rw [trim];split
      · next e => rw [flat e] at ht;exact ht
      · next e =>
        have hp := up (Bool.eq_false_iff.mpr e)
        rw [show pos b (j+1+n)-pos b j = (pos b (j+1+n)-pos b (j+1))+1 by omega]
        exact ht

-- The cache is valid on all paths into the common inner body.
def active (a k : Nat) : Bool := (616 ≤ a && a ≤ 632) || (820+k < a && a ≤ 1762)
def cache (ar : Arith) (a : Nat) (s : State) := ∀ k, k < 32 → active a k = true →
  ∀ l, (s.warp l).r32 (D k) = ar.cvtF16 ((s.warp l).r32 (X k)) ++ ar.cvtF16 ((s.warp l).r32 (Y k))
def isPack (k : Nat) : Instr → Bool
 | .cvt_rn_f16x2_f32 d (.reg x) (.reg y) => d == D k && x == X k && y == Y k
 | _ => false
theorem isPack_eq {k : Nat} (h : isPack k i = true) : i = pack k := by
  unfold isPack at h;split at h
  · simp at h;obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h;rfl
  · contradiction

def validity (a : Nat) (i : Instr) := a == 615 || (List.range 32).all fun k =>
  !active (a+1) k || (!i.wr32 (X k) && !i.wr32 (Y k) &&
    (isPack k i || (active a k && !i.wr32 (D k))))

theorem valid : allIdx validity 0 V = true := by decide +kernel
variable {ar : Arith} {s t : State}
theorem cache_next (hne : a ≠ 615) (h : cache ar a s) (hk : V[a]? = some i) : cache ar (a+1) (step ar i s) := by
  intro k hl ha l
  have hv := allIdx_get _ _ valid _ _ hk
  rw [Nat.zero_add] at hv
  simp only [validity,beq_iff_eq,Bool.or_eq_true,hne,false_or] at hv
  have he := List.all_eq_true.mp hv k (List.mem_range.mpr hl)
  simp only [ha,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at he
  rw [fr32 _ _ _ he.1.1,fr32 _ _ _ he.1.2]
  rcases he.2 with hp|⟨ho,hd⟩
  · rw [isPack_eq hp];simp [pack,step,stepActive,onActive,Src.read]
  · rw [fr32 _ _ _ hd];exact h k hl ho l

def zeroQ (s : State) := ∀ l, (s.warp l).r32 ⟨1359⟩ = 0
def Ready (ar : Arith) (a : Nat) (s : State) :=
  (535 ≤ a ∧ a ≤ 615 → zeroQ s) ∧
  (cache ar a s ∨ ((a = 630 ∨ a = 631) ∧ zeroQ s) ∨ (a = 632 ∧ ∀ l, (s.warp l).pred ⟨6⟩ = false))

theorem ready_step (h : Ready ar a s) (hk : V[a]? = some i)
    (hc : i.control s.warp = some .next ∨ i.control s.warp = some .sync) :
    Ready ar (a+1) (step ar i s) := by
  have hn : a ≠ 615 := by
    rintro rfl
    rw [show V[615]? = some (.bra_uni ⟨2⟩) from rfl] at hk;cases hk
    rw [control_bra_uni] at hc; simp at hc
  constructor
  · intro ha
    by_cases he : a = 534
    · subst a;rw [show V[534]? = some (.mov_b32 ⟨1359⟩ 0) from rfl] at hk;cases hk;intro l;rfl
    have hh : allIdx (fun n j => n < 535 || 615 ≤ n || !j.wr32 ⟨1359⟩) 0 V = true := by decide +kernel
    have hw := allIdx_get _ _ hh _ _ hk
    simp [show ¬ a < 535 by omega, show ¬ 615 ≤ a by omega] at hw
    intro l;rw [fr32 _ _ _ hw]; exact h.1 (by omega) l
  · rcases h.2 with h|⟨rfl|rfl,hz⟩|⟨rfl,hz⟩
    · exact .inl (cache_next hn h hk)
    · rw [show V[630]? = some (.label ⟨2⟩) from rfl] at hk;cases hk
      exact .inr (.inl ⟨.inr rfl,hz⟩)
    · rw [show V[631]? = some (.setp_ne_b32 ⟨6⟩ (.reg ⟨1359⟩) 0) from rfl] at hk;cases hk
      refine .inr (.inr ⟨rfl,fun l => ?_⟩)
      simp [step,stepActive,onActive,Src.read,hz l]
    · left;intro k _ ha;simp [active] at ha;omega

def edges : List (Nat × Label × Nat) :=
  [(231,⟨7⟩,1763),(615,⟨2⟩,630),(629,⟨7⟩,1763),(632,⟨4⟩,852),
   (1555,⟨6⟩,616),(1762,⟨6⟩,616)]
def edgeOK (a : Nat) (i : Instr) := match i.core with
  | bra l | bra_uni l => edges.any fun e => e.1 == a && decide (e.2.1 = l)
  | _ => true
theorem edgesOK : allIdx edgeOK 0 V = true := by decide +kernel
theorem edge {l : Label} (hk : V[a]? = some i) (hi : i.core = bra l ∨ i.core = bra_uni l) :
    ∃ d, (a,l,d) ∈ edges := by
  have h := allIdx_get _ _ edgesOK _ _ hk
  rcases hi with h'|h' <;> simp [edgeOK,h'] at h <;> exact h
theorem labels : ∀ e ∈ edges, findLabel V e.2.1 = some e.2.2 ∧
    ∀ b, findLabel (K b) e.2.1 = some (pos b e.2.2) := by
  simp [edges,List.forall_mem_cons,Bool.forall_bool]
  decide +kernel

theorem ready_jump {l : Label} (h : Ready ar a s) (hk : V[a]? = some i)
    (hc : i.control s.warp = some (.jump l)) (he : (a,l,d) ∈ edges) : Ready ar d s := by
  simp [edges] at he
  rcases he with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals refine ⟨by omega,?_⟩
  · left;intro k _ ha;simp [active] at ha
  · exact .inr (.inl ⟨.inl rfl,h.1 (by decide)⟩)
  · left;intro k _ ha;simp [active] at ha
  · rw [show V[632]? = some (.guard ⟨6⟩ (.bra ⟨4⟩)) from rfl] at hk;cases hk
    rcases h.2 with h|⟨h,_⟩|⟨_,h⟩
    · left;intro k hl _;apply h k hl;simp [active]
    · omega
    · rw [control_guard_bra _ _ _ false h] at hc;cases hc
  all_goals
    left;intro k hl _
    rcases h.2 with h|⟨h,_⟩|⟨h,_⟩
    · apply h k hl;simp [active];omega
    · omega
    · omega
end Pack
--- AGENT
