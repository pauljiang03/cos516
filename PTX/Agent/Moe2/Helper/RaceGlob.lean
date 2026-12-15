import Agent.Moe2.Helper.RaceBV
import Agent.Moe2.Helper.RaceVals
import Agent.Moe2.Spec
set_option autoImplicit false
namespace M
open RaceLib
abbrev Nn (P : Inputs) := (P.b32 7).toNat
abbrev Kn (P : Inputs) := (P.b32 8).toNat
abbrev Em (P : Inputs) := (P.b32 9).toNat
abbrev Mn (P : Inputs) := (P.b32 10).toNat
abbrev Sa (P : Inputs) := (P.b32 11).toNat
abbrev Se (P : Inputs) := (P.b32 12).toNat
abbrev Sb (P : Inputs) := (P.b32 13).toNat
abbrev Sc (P : Inputs) := (P.b32 14).toNat
abbrev Aa (P : Inputs) := (P.b64 0).toNat
abbrev Ba (P : Inputs) := (P.b64 1).toNat
abbrev Ca (P : Inputs) := (P.b64 2).toNat
abbrev rows (P : Inputs) := Mn P
def gm (P : Inputs) := (Em P + 63) / 64
def gn (P : Inputs) := (Nn P + 63) / 64
def nit (P : Inputs) := (Kn P + 31) / 32
def pm (P : Inputs) (p : Nat) := p % gn P
def pn (P : Inputs) (p : Nat) := p / gm P
def np (P : Inputs) := (P.mem.read32 (P.b64 6)).toNat
def used (P : Inputs) := 64 * ((np P + 63) / 64)
def tok (P : Inputs) (i : Nat) := (P.mem.read32 (P.b64 4 + BitVec.ofNat 64 (4*i))).toNat
def ex (P : Inputs) (i : Nat) := (P.mem.read32 (P.b64 5 + BitVec.ofNat 64 (4*i))).toNat
def active (P : Inputs) (p : Nat) := 64 * pm P p < np P
def LP (e : Nat) (P : Inputs) := (moe2Rule e).launch 0 0 0 P.toParams
def bufA (P : Inputs) : Buffer := ⟨P.b64 0,2 * ((rows P - 1) * Sa P + Kn P),false⟩
def bufB (e : Nat) (P : Inputs) : Buffer := ⟨P.b64 1,2 * ((e-1)*Se P + (Nn P - 1) * Sb P + Kn P),false⟩
def bufC (P : Inputs) : Buffer := ⟨P.b64 2,2 * ((Mn P - 1) * Sc P + Nn P),true⟩
structure PR (e : Nat) (P : Inputs) : Prop where
  grid : gm P * gn P < 2^31
  shape : gm P ≤ gn P
  n1 : 0 < Nn P
  n8 : Nn P % 8 = 0
  n : Nn P + 63 < 2^31
  k1 : 0 < Kn P
  k8 : Kn P % 8 = 0
  k : Kn P + 31 < 2^31
  m1 : 0 < Em P
  m : Em P + 63 < 2^31
  v1 : 0 < Mn P
  e1 : 0 < e
  sa8 : Sa P % 8 = 0
  se8 : Se P % 8 = 0
  sb8 : Sb P % 8 = 0
  nsc : Nn P ≤ Sc P
  sc8 : Sc P % 8 = 0
  ba : (rows P - 1) * Sa P + Kn P < 2^31
  be : (e - 1) * Se P < 2^31
  bb : (Nn P - 1) * Sb P + Kn P < 2^31
  bc : (Mn P - 1) * Sc P < 2^31
  a16 : Aa P % 16 = 0
  b16 : Ba P % 16 = 0
  c16 : Ca P % 16 = 0
  w2 : (P.b64 3).toNat % 2 = 0
  t4 : (P.b64 4).toNat % 4 = 0
  x4 : (P.b64 5).toNat % 4 = 0
  p4 : (P.b64 6).toNat % 4 = 0
  u : used P ≤ Em P
  t : ∀ i, i < used P → tok P i < 2^31
  inj : ∀ i j, i < used P → j < used P → tok P i < Mn P → tok P i = tok P j → i = j
  x : ∀ j, 64*j < np P → ex P j < e

variable {e : Nat}
theorem pr_of (P : Inputs) (g : gm P * gn P < 2^31) (h : (moe2Rule e).params P.toParams)
    (m : (moe2Rule e).memory P.toParams P.mem) : PR e P := by
  obtain ⟨a,b,c,d,f,i,j,k,l,n,o,p,q,r,s,t,u,v,w,x,y,z,A,B,F,C,D⟩ := h
  exact ⟨g,a,b,c,d,f,i,j,k,l,n,o,p,q,r,s,t,u,v,w,x,y,z,A,B,F,C,D,m.1,m.2.1,m.2.2.1,m.2.2.2⟩

theorem PR.v {P : Inputs} (h : PR e P) : Mn P < 2^31 := by
  have hh := Nat.mul_le_mul_left (Mn P - 1) (show 8 ≤ Sc P by have := h.n8; have := h.n1; have := h.nsc; omega)
  have := h.bc
  omega

theorem nit_b (P : Inputs) (h : PR e P) : nit P < 2^26 ∧ 1 ≤ nit P := by
  have := h.k1; have := h.k; unfold nit; omega

theorem PR.gm1 {P : Inputs} (h : PR e P) : 0 < gm P := by have := h.m1; unfold gm; omega
theorem PR.gn1 {P : Inputs} (h : PR e P) : 0 < gn P := by have := h.n1; unfold gn; omega
theorem PR.pnlt {P : Inputs} (h : PR e P) {p : Nat} (hp : p < gm P * gn P) : pn P p < gn P :=
  (Nat.div_lt_iff_lt_mul h.gm1).mpr (by rwa [Nat.mul_comm])

theorem swz_inj (P : Inputs) (h : PR e P) (p p' : Nat) (hm : pm P p = pm P p')
    (hn : pn P p = pn P p') : p = p' := by
  have h1 := Nat.mod_add_div p (gn P)
  have h2 := Nat.mod_add_div p' (gn P)
  have h3 := Nat.mod_add_div p (gm P)
  have h4 := Nat.mod_add_div p' (gm P)
  have h5 := Nat.mod_lt p h.gm1
  have h6 := Nat.mod_lt p' h.gm1
  have h7 := h.shape
  unfold pm at hm; unfold pn at hn
  rw [hm] at h1; rw [hn] at h3
  rcases Nat.lt_trichotomy (p / gn P) (p' / gn P) with lt|eq|gt
  · have hh := Nat.mul_le_mul_left (gn P) (show p / gn P + 1 ≤ p' / gn P from lt)
    rw [Nat.mul_add,Nat.mul_one] at hh; omega
  · rw [eq] at h1;omega
  · have hh := Nat.mul_le_mul_left (gn P) (show p' / gn P + 1 ≤ p / gn P from gt)
    rw [Nat.mul_add,Nat.mul_one] at hh; omega

abbrev LV (e : Nat) (P : Inputs) := (LP e P).valid
theorem memA (e : Nat) (P : Inputs) : bufA P ∈ (LP e P).buffers := List.mem_cons_self
theorem memB (e : Nat) (P : Inputs) : bufB e P ∈ (LP e P).buffers := List.mem_cons_of_mem _ List.mem_cons_self
theorem memC (e : Nat) (P : Inputs) : bufC P ∈ (LP e P).buffers :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

def Rd (e : Nat) (P : Inputs) (q : BitVec 64) (sz : Nat) : Prop :=
  sz = 0 ∨ ∃ b ∈ (LP e P).buffers, b.write = false ∧ b.addr.toNat ≤ q.toNat ∧
    q.toNat + sz ≤ b.addr.toNat + b.size
def SrcOK (e : Nat) (P : Inputs) (q : BitVec 64) (z : BitVec 32) : Prop :=
  z.toNat ≤ 16 ∧ q.toNat % 16 = 0 ∧ Rd e P q z.toNat
def LoadOK (e : Nat) (P : Inputs) (q : BitVec 64) (sz : Nat) := q.toNat % sz = 0 ∧ Rd e P q sz
def ccol (P : Inputs) (p : Nat) (t : Fin 128) := 64 * pn P p + 8 * (t.val % 8)
def ci (P : Inputs) (p : Nat) (t : Fin 128) (i : Nat) := 64 * pm P p + t.val / 8 + 16 * i
def crow (P : Inputs) (p : Nat) (t : Fin 128) (i : Nat) := tok P (ci P p t i)
def StC (P : Inputs) (p : Nat) (t : Fin 128) (i : Nat) (q : BitVec 64) :=
  i < 4 ∧ q.toNat = Ca P + 2 * (crow P p t i * Sc P + ccol P p t) ∧
  crow P p t i < Mn P ∧ ccol P p t + 8 ≤ Nn P ∧ ci P p t i < used P

def GOKp (e : Nat) (P : Inputs) (p : Nat) (t : Fin 128) (a : Access) : Prop :=
  (a.write = false ∧ ∃ src sz, a.range = Range.global src sz ∧ Rd e P src sz) ∨
  (a.write = true ∧ a.kind ≠ AccessKind.copyLoad ∧ ∃ q i, a.range = Range.global q 16 ∧ StC P p t i q)
-- Global noninterference
theorem stC_safe (P : Inputs) (h : PR e P) (p : Nat) (t : Fin 128) (i : Nat) (q : BitVec 64)
    (s : StC P p t i q) : q.toNat % 16 = 0 ∧ Ca P ≤ q.toNat ∧
      q.toNat + 16 ≤ Ca P + 2 * ((Mn P - 1) * Sc P + Nn P) := by
  obtain ⟨_, hq, hr, hc, hu⟩ := s
  have c8 : ccol P p t % 8 = 0 := by unfold ccol; omega
  have m8 : (crow P p t i * Sc P) % 8 = 0 := BV.mul_mod_right 8 _ _ (by have := h.sc8; omega)
  have xs : crow P p t i * Sc P ≤ (Mn P - 1) * Sc P := Nat.mul_le_mul_right _ (by omega)
  have := h.c16
  omega

/-- stores of two different threads of the grid are 16 bytes apart -/
theorem stC_apart (P : Inputs) (h : PR e P) (p p' : Nat) (_hp : p < gm P * gn P)
    (_hp' : p' < gm P * gn P) (t t' : Fin 128) (hne : p ≠ p' ∨ t ≠ t') (i i' : Nat) (q q' : BitVec 64)
    (s : StC P p t i q) (s' : StC P p' t' i' q') :
    q.toNat + 16 ≤ q'.toNat ∨ q'.toNat + 16 ≤ q.toNat := by
  obtain ⟨hi, hq, hr, hc, hu⟩ := s
  obtain ⟨hi', hq', hr', hc', hu'⟩ := s'
  have tl := t.isLt; have tl' := t'.isLt
  have hnsc := h.nsc

  have key : crow P p t i ≠ crow P p' t' i' ∨ ccol P p t ≠ ccol P p' t' := by
    by_cases c1 : crow P p t i = crow P p' t' i'
    · right
      intro c2
      have ce := h.inj _ _ hu hu' hr c1
      unfold ci at ce; unfold ccol at c2
      have eq := swz_inj P h p p' (by omega) (by omega)
      have te : t = t' := Fin.ext (by omega)
      exact hne.elim (fun hh => hh eq) (fun hh => hh te)
    · exact .inl c1
  have c8 : ccol P p t % 8 = 0 := by unfold ccol; omega
  have c8' : ccol P p' t' % 8 = 0 := by unfold ccol; omega
  generalize crow P p t i = r at hq hr key
  generalize crow P p' t' i' = r' at hq' hr' key
  generalize ccol P p t = c at hq hc key c8
  generalize ccol P p' t' = c' at hq' hc' key c8'
  rcases Nat.lt_trichotomy r r' with lt | eq | gt
  · have x := Nat.mul_le_mul_right (Sc P) (show r + 1 ≤ r' from lt)
    rw [Nat.add_mul, Nat.one_mul] at x
    omega
  · subst eq; omega
  · have x := Nat.mul_le_mul_right (Sc P) (show r' + 1 ≤ r from gt)
    rw [Nat.add_mul, Nat.one_mul] at x
    omega

theorem overlap_symm {r s : Range} (h : r.overlap s) : s.overlap r := by
  rcases h with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
  · exact Or.inl ⟨a, h2, h1⟩
  · exact Or.inr ⟨a, h2, h1⟩

theorem no_overlap_zero (r : Range) (q : BitVec 64) : ¬ (Range.global q 0).overlap r := by
  rintro (⟨a, h, _⟩ | ⟨a, ⟨i, hi, _⟩, _⟩)
  · exact h
  · exact absurd hi (Nat.not_lt_zero _)

theorem rd_wr (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (t : Fin 128) (a a' : Access)
    (src : BitVec 64) (sz : Nat) (hr : a.range = Range.global src sz)

    (hsz : Rd e P src sz)
    (q : BitVec 64) (i : Nat) (hr' : a'.range = Range.global q 16) (s : StC P p t i q)
    (hov : a.range.overlap a'.range) : False := by
  rw [hr, hr'] at hov
  have sf := stC_safe P h p t i q s
  rcases hsz with z|⟨b,hb,hw,lo,hi⟩
  · subst z; exact no_overlap_zero _ _ hov
  have dis : ¬ (Range.global b.addr b.size).overlap (.global (bufC P).addr (bufC P).size) := by
    have pair := l.2.2
    have aux : ∀ (bs : List Buffer), bs.Pairwise (fun a b => a.write = true ∨ b.write = true →
        ¬ (Range.global a.addr a.size).overlap (.global b.addr b.size)) →
        b ∈ bs → bufC P ∈ bs → ¬ (Range.global b.addr b.size).overlap (.global (bufC P).addr (bufC P).size) := by
      intro bs
      induction bs with
      | nil => simp
      | cons x xs ih =>
        intro h hb hc
        obtain ⟨hx,hh⟩ := List.pairwise_cons.mp h
        rcases List.mem_cons.mp hb with rfl|hm <;> rcases List.mem_cons.mp hc with e|hhc
        · rw [← e] at hw;cases hw
        · exact hx _ hhc (.inr rfl)
        · subst x; exact fun hov => hx _ hm (.inl rfl) (overlap_symm hov)
        · exact ih hh hm hhc
    exact aux _ pair hb (memC e P)
  have lb := l.2.1 b hb
  have lc := l.2.1 _ (memC e P)
  by_cases empty : sz = 0
  · subst sz; exact no_overlap_zero _ _ hov
  have apart := apart_of_not_overlap dis lb lc (by omega) (by simp [bufC]; have := h.n1;omega)
  change Ca P + 2 * ((Mn P - 1) * Sc P + Nn P) ≤ 2^64 at lc
  change b.addr.toNat + b.size ≤ Ca P ∨ Ca P + 2 * ((Mn P - 1) * Sc P + Nn P) ≤ b.addr.toNat at apart
  have := overlap_global hov (by omega) (by omega)
  omega

theorem gok_nc (P : Inputs) (h : PR e P) (l : LV e P) (p p' : Nat) (hp : p < gm P * gn P)
    (hp' : p' < gm P * gn P) (t t' : Fin 128) (hne : p ≠ p' ∨ t ≠ t') (a a' : Access)
    (g : GOKp e P p t a) (g' : GOKp e P p' t' a') (hov : a.range.overlap a'.range)
    (hw : a.write = true ∨ a'.write = true) : False := by
  rcases g with ⟨w, src, sz, hr, hsz⟩ | ⟨w, _, q, i, hr, s⟩
  · rcases g' with ⟨w', _⟩ | ⟨w', _, q', i', hr', s'⟩
    · rcases hw with x | x
      · rw [w] at x; cases x
      · rw [w'] at x; cases x
    · exact rd_wr P h l p' t' a a' src sz hr hsz q' i' hr' s' hov
  · rcases g' with ⟨w', src', sz', hr', hsz'⟩ | ⟨w', _, q', i', hr', s'⟩
    · exact rd_wr P h l p t a' a src' sz' hr' hsz' q i hr s (overlap_symm hov)
    · rw [hr, hr'] at hov
      have sf := stC_safe P h p t i q s
      have sf' := stC_safe P h p' t' i' q' s'
      have lc : Ca P + 2 * ((Mn P - 1) * Sc P + Nn P) ≤ 2^64 := l.2.1 _ (memC e P)
      have := overlap_global hov (by omega) (by omega)
      have := stC_apart P h p p' hp hp' t t' hne i i' q q' s s'
      omega

theorem gok_self (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (t : Fin 128) (a a' : Access)
    (g : GOKp e P p t a) (g' : GOKp e P p t a') (hov : a.range.overlap a'.range)
    (hw : a.write = true ∨ a'.write = true) : a.kind ≠ AccessKind.copyLoad := by
  rcases g with ⟨w, src, sz, hr, hsz⟩ | ⟨_, c, _⟩
  · rcases g' with ⟨w', _⟩ | ⟨w', _, q', i', hr', s'⟩
    · rcases hw with x | x
      · rw [w] at x; cases x
      · rw [w'] at x; cases x
    · exact (rd_wr P h l p t a a' src sz hr hsz q' i' hr' s' hov).elim
  · exact c


theorem load_nc (P : Inputs) (h : PR e P) (l : LV e P) {p p' : Nat} {t t' : Fin 128} {d b : BitVec 64}
    (g : GOKp e P p t ⟨.load,.global d 4,4,[]⟩)
    (g' : GOKp e P p' t' (Access.store (.global b 16) 16 [])) :
    ¬ (Range.global d 4).overlap (.global b 16) := by
  rcases g with ⟨_, src, sz, hr, hsz⟩|⟨w,_⟩
  · rcases g' with ⟨w,_⟩|⟨_,_,q,i,hr',s⟩
    · cases w
    · exact rd_wr P h l p' t' _ _ src sz hr hsz q i hr' s
  · cases w
end M
