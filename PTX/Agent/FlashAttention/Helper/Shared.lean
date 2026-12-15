import Agent.FlashAttention.Helper.GlobalRule
import Agent.FlashAttention.Helper.QueueProof
--- AGENT
namespace FA
open TA
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 100000

def code (r : Nat) := if r = 12 ∨ r = 16 then 0 else r
def bankOf (j r : Nat) := if r = 1 ∨ r = 8 then j%2 else 0
def Stamp (p : Params) (e r j : Nat) :=
  ∃ t n, e = Ef (Mv p) t + n ∧ e ≤ Ef (Mv p) (t+1) ∧ r = code n ∧ j = bankOf t n

theorem stamp_same {p : Params} {e r j r' j' : Nat}
    (h : Stamp p e r j) (h' : Stamp p e r' j') : r = r' ∧ j = j' := by
  obtain ⟨t,n,h1,h2,rfl,rfl⟩ := h
  obtain ⟨t',m,h3,h4,rfl,rfl⟩ := h'
  have eqn (i : Nat) : Ef (Mv p) (i+1) = Ef (Mv p) i + 12 ∨
      Ef (Mv p) (i+1) = Ef (Mv p) i + 16 := by simp only [Ef,bars];split <;> simp
  rcases Nat.lt_trichotomy t t' with h|h|h
  · have := Ef_mono (Mv p) (t+1) t' h
    have := eqn t
    unfold code bankOf; (repeat' split) <;> omega
  · subst t';rw [show n = m by omega];exact ⟨rfl,rfl⟩
  · have := Ef_mono (Mv p) (t'+1) t h
    have := eqn t'
    unfold code bankOf; (repeat' split) <;> omega

def ds (a : Nat) := let x := a%2048; (x ^^^ ((x/16) &&& 112))/16
def dq (a : Nat) := a/16%2 + a/128%4*2 + a/32%4*8
def dp (a : Nat) := a/4%4 + a/128%8*4 + ((a/16%4) ^^^ (a/128%4))*32
def dout (a : Nat) :=
  a/2048%4 + a/1024%2*4 + a/128%4*8 + ((a/16%2) ^^^ (a/1024%2))*32 + ((a/32%2) ^^^ (a/2048%2))*64

def redPhase (r : Nat) := r = 3 ∨ r = 5 ∨ r = 9 ∨ r = 11
instance (r : Nat) : Decidable (redPhase r) := by unfold redPhase;infer_instance
def loadPhase (r : Nat) := r = 1 ∨ r = 8
instance (r : Nat) : Decidable (loadPhase r) := by unfold loadPhase;infer_instance

def topOK (r t x n : Nat) (w : Bool) : Prop :=
  if redPhase r then n = 16 ∧ w = true ∧ dq x = t / 4
  else if r = 1 then n = 16 ∧ ds x = t
  else if r = 7 then n = 4 ∧ dp x = t
  else if r = 13 ∨ r = 15 then n = 16 ∧ dout x = t
  else w = false
instance (r t x n : Nat) (w : Bool) : Decidable (topOK r t x n w) := by
  unfold topOK;infer_instance

def Fits (r j t x n : Nat) (w : Bool) :=
  x % n = 0 ∧ (n = 4 ∨ n = 16) ∧ x+n ≤ 81920 ∧
  ((x+n ≤ 65536 ∧ n = 16 ∧
    ((r = 0 ∧ ds x = t) ∨ (loadPhase r ∧ x/16384%2 = j ∧ w = false))) ∨
   (65536 ≤ x ∧ topOK r t x n w))

instance (r j t x n : Nat) (w : Bool) : Decidable (Fits r j t x n w) := by
  unfold Fits;infer_instance

def Shared (c : Ctx) (e : Nat) (l : Fin 32) (a : Access) (red : Bool) :=
  ∃ r j d n, Stamp c.p e r j ∧ a.range = Range.shared d n ∧ a.kind ≠ .copyLoad ∧
    Fits r j (tid c.w l) d.toNat n a.write ∧ (red = true ↔ redPhase r)

def Open (c : Ctx) (e : Nat) (l : Fin 32) (d : BitVec 32) :=
  d.toNat % 16 = 0 ∧ d.toNat + 16 ≤ 65536 ∧ ds d.toNat = tid c.w l ∧
  ∀ r j, Stamp c.p e r j → loadPhase r → d.toNat/16384%2 ≠ j

variable {c d : Ctx} {e : Nat} {l m : Fin 32} {a b' : Access} {u v : Bool}
theorem tid_eq (h : tid c.w l = tid d.w m) : c.w = d.w ∧ l = m := by
  unfold tid at h
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
theorem shared_nc (hp : c.p = d.p) (ha : Shared c e l a u) (hb : Shared d e m b' v)
    (ho : a.range.overlap b'.range) (hw : a.write = true ∨ b'.write = true) :
    c.w = d.w ∧ (l = m ∨ (u = true ∧ v = true ∧ l.val / 4 = m.val / 4 ∧ a.range = b'.range)) := by
  obtain ⟨r,j,x,n,h1,he1,_,⟨hx,_,hx',h⟩,hu⟩ := ha
  obtain ⟨r',j',y,k,h2,he2,_,⟨hy,_,hy',h'⟩,hv⟩ := hb
  rw [←hp] at h2
  obtain ⟨rfl,rfl⟩ := stamp_same h1 h2
  rw [he1,he2] at ho
  have := overlap_shared ho (by omega) (by omega)
  have same (ht : tid c.w l = tid d.w m) : c.w = d.w ∧ (l = m ∨ (u = true ∧ v = true ∧ l.val/4 = m.val/4 ∧ a.range = b'.range)) :=
    ⟨(tid_eq ht).1,.inl (tid_eq ht).2⟩
  rcases h with ⟨_,rfl,h⟩|⟨_,h⟩ <;> rcases h' with ⟨_,rfl,h'⟩|⟨_,h'⟩
  · have he : x.toNat = y.toNat := by omega
    rw [he] at h
    rcases h with ⟨rfl,h⟩|⟨h,_,hh⟩ <;> rcases h' with ⟨he',h'⟩|⟨h',_,hh'⟩
    · exact same (h.symm.trans h')
    · unfold loadPhase at h';omega
    · unfold loadPhase at h;omega
    · simp [hh,hh'] at hw
  · omega
  · omega
  · unfold topOK at h h'
    by_cases hr : redPhase r
    · rw [ite_eq_left hr] at h h'
      obtain ⟨rfl,_,h⟩ := h
      obtain ⟨rfl,_,h'⟩ := h'
      have he : x = y := BitVec.eq_of_toNat_eq (by omega)
      subst y
      unfold tid at h h'
      exact ⟨Fin.ext (by omega),.inr ⟨hu.mpr hr,hv.mpr hr,by omega,he1.trans he2.symm⟩⟩
    rw [ite_eq_right hr] at h h'
    split at h <;> rename_i hr1
    · rw [ite_eq_left hr1] at h'
      obtain ⟨rfl,h⟩ := h;obtain ⟨rfl,h'⟩ := h'
      rw [show x.toNat = y.toNat by omega] at h;exact same (h.symm.trans h')
    rw [ite_eq_right hr1] at h'
    split at h <;> rename_i hr2
    · rw [ite_eq_left hr2] at h'
      obtain ⟨rfl,h⟩ := h;obtain ⟨rfl,h'⟩ := h'
      rw [show x.toNat = y.toNat by omega] at h;exact same (h.symm.trans h')
    rw [ite_eq_right hr2] at h'
    split at h <;> rename_i hr3
    · rw [ite_eq_left hr3] at h'
      obtain ⟨rfl,h⟩ := h;obtain ⟨rfl,h'⟩ := h'
      rw [show x.toNat = y.toNat by omega] at h;exact same (h.symm.trans h')
    rw [ite_eq_right hr3] at h'
    simp [h,h'] at hw

theorem copy_nc (hp : c.p = d.p) (ha : Shared c e l a u) {y : BitVec 32} (hy : Open d e m y)
    (ho : a.range.overlap (Range.shared y 16)) : c.w = d.w ∧ l = m := by
  obtain ⟨r,j,x,n,h1,he1,_,⟨hx,_,hx',h⟩,_⟩ := ha
  obtain ⟨hy1,hy2,hy3,hy4⟩ := hy
  rw [he1] at ho
  have := overlap_shared ho (by omega) (by omega)
  rcases h with ⟨_,rfl,h⟩|⟨_,_⟩
  · rw [show x.toNat = y.toNat by omega] at h
    rcases h with ⟨_,h⟩|⟨h,h',_⟩
    · exact tid_eq (h.symm.trans hy3)
    · rw [hp] at h1; exact absurd h' (hy4 r j h1 h)
  · omega
end FA
--- AGENT
