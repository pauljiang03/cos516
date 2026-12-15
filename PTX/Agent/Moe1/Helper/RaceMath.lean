--- AGENT
import Agent.Moe1.Helper.RaceVals

/-! Facts about the values of the registers of moeGemm1 (kernels A and B have the same values).
Part 1: shared memory. -/

set_option maxHeartbeats 8000000
set_option autoImplicit false
set_option maxRecDepth 100000

namespace M
open RaceLib

/-- `%tid.x` of thread `t` of a block with 128 threads -/
def tv (t : Fin 128) : BitVec 32 := BitVec.ofNat 32 t.val

/-- the 16 bytes at `x` are in the tiles of stage `s` (A tile or B tile) -/
abbrev Reg (s x : Nat) : Prop :=
  s < 2 ∧ ((8192 + 4096 * s ≤ x ∧ x + 16 ≤ 8192 + 4096 * s + 4096) ∨
    (4096 * s ≤ x ∧ x + 16 ≤ 4096 * s + 4096))

/-- `d` is a destination of `cp.async` that only thread `t` uses -/
abbrev OwnCp (t : Fin 128) (d : BitVec 32) : Prop :=
  d.toNat % 16 = 0 ∧
  ((d.toNat < 8192 ∧ d.toNat % 2048 = (V.r10 (tv t)).toNat) ∨
   (8192 ≤ d.toNat ∧ d.toNat < 16384 ∧ d.toNat % 2048 = (V.r10 (tv t)).toNat))

/-- the 8 addresses where thread `t` stores its part of the result before the copy to C -/
abbrev stSlots (t : Fin 128) : List (BitVec 32) :=
  [V.Lr225 (tv t) + 0, V.Lr225 (tv t) + 256, V.Lr227 (tv t) + 0, V.Lr227 (tv t) + 256, V.Lr229 (tv t) + 0, V.Lr229 (tv t) + 256, V.Lr231 (tv t) + 0, V.Lr231 (tv t) + 256]

abbrev OwnSt (t : Fin 128) (d : BitVec 32) : Prop := d ∈ stSlots t

/-- `s` is the stage that the block reads between barrier `E` and the next barrier
(`nb` barriers for each iteration of the loop) -/
abbrev RS (nb E s : Nat) : Prop := E % nb ≠ 0 ∧ s = ((E - 1) / nb) % 2

/-- the accesses to shared memory that thread `t` can do between barrier `E` and the next one -/
def AllowS (nb N : Nat) (t : Fin 128) (E : Nat) (a : Access) : Prop :=
  ∃ d, a.range = Range.shared d (if E < nb * N + 2 then 16 else 8) ∧ d.toNat + (if E < nb * N + 2 then 16 else 8) ≤ 16384 ∧
    ((E < nb * N + 2 ∧ ((a.write = false ∧ ∃ s, RS nb E s ∧ Reg s d.toNat) ∨
        (OwnCp t d ∧ ∀ s, RS nb E s → ¬ Reg s d.toNat))) ∨
     (E = nb * N + 2 ∧ OwnSt t d) ∨ (nb * N + 2 < E ∧ a.write = false))

/-- the destinations of the open copies of thread `t` between barrier `E` and the next one -/
def CopyOK (nb N : Nat) (t : Fin 128) (E : Nat) (d : BitVec 32) : Prop :=
  E < nb * N + 2 ∧ OwnCp t d ∧ ∀ s, RS nb E s → ¬ Reg s d.toNat

theorem slotA_inj : ∀ t t' : Fin 128, (V.r10 (tv t)).toNat = (V.r10 (tv t')).toNat → t = t' := by
  let f := fun x : Nat => (x / 16) ^^^ (x / 128 % 4)
  have h : ∀ t : Fin 128, f (V.r10 (tv t)).toNat = t.val := by unfold f; decide +kernel
  intro t u e
  have ht := h t; rw [e,h u] at ht
  exact Fin.ext ht.symm

theorem all64 {p : Fin 128 → Bool} (h : (List.finRange 128).all p = true) (t : Fin 128) : p t = true :=
  List.all_eq_true.1 h t (List.mem_finRange t)

theorem all4 {p : Fin 2 → Bool} (h : (List.finRange 2).all p = true) (t : Fin 2) : p t = true :=
  List.all_eq_true.1 h t (List.mem_finRange t)

theorem all5 {p : Fin 3 → Bool} (h : (List.finRange 3).all p = true) (t : Fin 3) : p t = true :=
  List.all_eq_true.1 h t (List.mem_finRange t)

def owner (x : Nat) :=
  x / 2048 + (x / 32 % 2) * 4 + (x / 1024 % 2) * 8 + (x / 128 % 2) * 16 +
    ((x / 64 + x / 1024) % 2) * 32 + (x / 512 % 2) * 64

theorem st_slot (t : Fin 128) (d : BitVec 32) (hd : d ∈ stSlots t) :
    d.toNat % 8 = 0 ∧ owner d.toNat = t.val := by
  have h : ((List.finRange 128).all fun t => (stSlots t).all fun d =>
      decide (d.toNat % 8 = 0 ∧ owner d.toNat = t.val)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.1 (all64 h t) d hd)

theorem st_disj (t t' : Fin 128) (ht : t ≠ t') (d : BitVec 32) (hd : d ∈ stSlots t) (d' : BitVec 32)
    (hd' : d' ∈ stSlots t') : d.toNat + 8 ≤ d'.toNat ∨ d'.toNat + 8 ≤ d.toNat := by
  obtain ⟨ha,he⟩ := st_slot t d hd
  obtain ⟨ha',he'⟩ := st_slot t' d' hd'
  by_cases e : d.toNat = d'.toNat
  · rw [e,he'] at he; exact False.elim (ht (Fin.ext he.symm))
  · omega

theorem st_safe (t : Fin 128) (d : BitVec 32) (hd : d ∈ stSlots t) :
    d.toNat % 8 = 0 ∧ d.toNat + 8 ≤ 16384 := by
  have h : ((List.finRange 128).all fun t => (stSlots t).all fun d =>
      decide (d.toNat % 8 = 0 ∧ d.toNat + 8 ≤ 16384)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.1 (all64 h t) d hd)

theorem ownCp_ne {t t' : Fin 128} {d d' : BitVec 32} (h : OwnCp t d) (h' : OwnCp t' d')
    (ht : t ≠ t') (h1 : d.toNat < d'.toNat + 16) (h2 : d'.toNat < d.toNat + 16) : False := by
  obtain ⟨ha, hb⟩ := h
  obtain ⟨ha', hb'⟩ := h'
  have heq : d.toNat = d'.toNat := by omega
  rcases hb with ⟨h3, h4⟩ | ⟨h3, h4, h5⟩ <;> rcases hb' with ⟨h3', h4'⟩ | ⟨h3', h4', h5'⟩
  · exact ht (slotA_inj t t' (by omega))
  · omega
  · omega
  · exact ht (slotA_inj t t' (by omega))

theorem allow_nc (nb N : Nat) {t t' : Fin 128} {E : Nat} {a a' : Access} (ht : t ≠ t')
    (h : AllowS nb N t E a) (h' : AllowS nb N t' E a') (hov : a.range.overlap a'.range)
    (hw : a.write = true ∨ a'.write = true) : False := by
  obtain ⟨d, hr, hd, hc⟩ := h
  obtain ⟨d', hr', hd', hc'⟩ := h'
  rw [hr, hr'] at hov
  obtain ⟨h1, h2⟩ := overlap_shared hov (by omega) (by omega)
  rcases hc with ⟨hE, hc⟩ | ⟨hE, hc⟩ | ⟨hE, hc⟩ <;>
    rcases hc' with ⟨hE', hc'⟩ | ⟨hE', hc'⟩ | ⟨hE', hc'⟩ <;> try omega
  · simp only [hE, ↓reduceIte] at h1 h2
    rcases hc with ⟨hwr, s, hs, hreg⟩ | ⟨hown, hno⟩ <;>
      rcases hc' with ⟨hwr', s', hs', hreg'⟩ | ⟨hown', hno'⟩
    · rcases hw with hw | hw
      · rw [hwr] at hw; cases hw
      · rw [hwr'] at hw; cases hw
    · have := hno' s hs
      obtain ⟨hal, -⟩ := hown'
      apply this
      obtain ⟨hs4, hreg⟩ := hreg
      refine ⟨hs4, ?_⟩
      omega
    · have := hno s' hs'
      obtain ⟨hal, -⟩ := hown
      apply this
      obtain ⟨hs4, hreg'⟩ := hreg'
      refine ⟨hs4, ?_⟩
      omega
    · exact ownCp_ne hown hown' ht h1 h2
  · simp only [hE, Nat.lt_irrefl, ↓reduceIte] at h1 h2
    have := st_disj t t' ht d hc d' hc'
    omega
  · rcases hw with hw | hw
    · rw [hc] at hw; cases hw
    · rw [hc'] at hw; cases hw

theorem copy_nc (nb N : Nat) {t t' : Fin 128} {E : Nat} {d : BitVec 32} {a : Access} (ht : t ≠ t')
    (h : CopyOK nb N t E d) (h' : AllowS nb N t' E a)
    (hov : a.range.overlap (Range.shared d 16)) : False := by
  obtain ⟨hE, hown, hno⟩ := h
  obtain ⟨d', hr', hd', hc'⟩ := h'
  rw [hr'] at hov
  simp only [hE, ↓reduceIte] at hov hd'
  have hd : d.toNat + 16 ≤ 16384 := by obtain ⟨_, h | h⟩ := hown <;> omega
  obtain ⟨h1, h2⟩ := overlap_shared hov (by omega) (by omega)
  rcases hc' with ⟨hE', hc'⟩ | ⟨hE', hc'⟩ | ⟨hE', hc'⟩ <;> try omega
  rcases hc' with ⟨hwr', s', hs', hreg'⟩ | ⟨hown', hno'⟩
  · have := hno s' hs'
    obtain ⟨hal, -⟩ := hown
    apply this
    obtain ⟨hs4, hreg'⟩ := hreg'
    refine ⟨hs4, ?_⟩
    omega
  · exact ownCp_ne hown' hown (Ne.symm ht) h1 h2

/-- an open copy of the thread is not where the thread reads -/
theorem copy_rd (nb N : Nat) {t : Fin 128} {E s : Nat} {d x : BitVec 32} (h : CopyOK nb N t E d)
    (hs : RS nb E s) (hx : Reg s x.toNat)
    (hov : (Range.shared x 16).overlap (Range.shared d 16)) : False := by
  obtain ⟨hE, hown, hno⟩ := h
  have hd : d.toNat + 16 ≤ 16384 := by obtain ⟨_, h | h⟩ := hown <;> omega
  obtain ⟨hs4, hx⟩ := hx
  obtain ⟨h1, h2⟩ := overlap_shared hov (by omega) (by omega)
  apply hno s hs
  obtain ⟨hal, -⟩ := hown
  refine ⟨hs4, ?_⟩
  omega

/-- two destinations of the same thread that overlap are equal -/
theorem copy_own {t : Fin 128} {d x : BitVec 32} (h : OwnCp t d) (hx : OwnCp t x)
    (hov : (Range.shared x 16).overlap (Range.shared d 16)) : x = d := by
  have hd : d.toNat + 16 ≤ 16384 := by obtain ⟨_, h | h⟩ := h <;> omega
  have hx' : x.toNat + 16 ≤ 16384 := by obtain ⟨_, h | h⟩ := hx <;> omega
  obtain ⟨h1, h2⟩ := overlap_shared hov (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  obtain ⟨ha, -⟩ := h
  obtain ⟨hb, -⟩ := hx
  omega

theorem ownCp_bound {t : Fin 128} {d : BitVec 32} (h : OwnCp t d) :
    d.toNat % 16 = 0 ∧ d.toNat + 16 ≤ 16384 := by
  obtain ⟨ha, h | h⟩ := h <;> exact ⟨ha, by omega⟩

/-! ### the destinations of `cp.async` by stage -/

/-- value of the stage register `%r247` before the `cp.async` instructions of stage `s` in the loop -/
def sg (s : Nat) : BitVec 32 := BitVec.ofNat 32 ((s + 1) % 2)

/-- destinations of the A tile of stage `s` -/
def gA (t : Fin 128) (s : Nat) : List (BitVec 32) :=
  [V.Lr144 (tv t) (sg s), V.Lr146 (tv t) (sg s)]

/-- destinations of the B tile of stage `s` -/
def gB (t : Fin 128) (s : Nat) : List (BitVec 32) :=
  [V.Lr148 (tv t) (sg s), V.Lr149 (tv t) (sg s)]

theorem sg_mod (s : Nat) : sg s = sg (s % 2) := by
  unfold sg; rw [show (s % 2 + 1) % 2 = (s + 1) % 2 by omega]

theorem gA_mod (t : Fin 128) (s : Nat) : gA t s = gA t (s % 2) := by unfold gA; rw [sg_mod]
theorem gB_mod (t : Fin 128) (s : Nat) : gB t s = gB t (s % 2) := by unfold gB; rw [sg_mod]

theorem g_ok4 (t : Fin 128) (c : Fin 2) (d : BitVec 32) (hd : d ∈ gA t c.val ++ gB t c.val) :
    OwnCp t d ∧ Reg c.val d.toNat := by
  have h : ((List.finRange 128).all fun t => (List.finRange 2).all fun c =>
      (gA t c.val ++ gB t c.val).all fun d => decide (OwnCp t d ∧ Reg c.val d.toNat)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.1 (all4 (all64 h t) c) d hd)

theorem g_nodup4 : ∀ t : Fin 128, ∀ c : Fin 2, (gA t c.val ++ gB t c.val).Nodup := by
  decide +kernel

theorem g_ok (t : Fin 128) (s : Nat) (d : BitVec 32) (h : d ∈ gA t s ++ gB t s) :
    OwnCp t d ∧ Reg (s % 2) d.toNat := by
  rw [gA_mod, gB_mod] at h
  exact g_ok4 t ⟨s % 2, Nat.mod_lt _ (by decide)⟩ d h

theorem g_nodup (t : Fin 128) (s : Nat) : (gA t s ++ gB t s).Nodup := by
  rw [gA_mod, gB_mod]
  exact g_nodup4 t ⟨s % 2, Nat.mod_lt _ (by decide)⟩

theorem nodup_stages (t : Fin 128) : ∀ l : List Nat, (l.map (· % 2)).Nodup →
    (l.flatMap fun s => gA t s ++ gB t s).Nodup
  | [], _ => by simp
  | s :: r, h => by
      rw [List.map_cons, List.nodup_cons] at h
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨g_nodup t s, nodup_stages t r h.2, ?_⟩
      intro a ha b hb hab
      subst hab
      rw [List.mem_flatMap] at hb
      obtain ⟨s', hs', hb⟩ := hb
      have h1 := (g_ok t s a ha).2
      have h2 := (g_ok t s' a hb).2
      have : s % 2 = s' % 2 := by
        obtain ⟨_, h1⟩ := h1
        obtain ⟨_, h2⟩ := h2
        omega
      exact h.1 (by rw [this]; exact List.mem_map_of_mem hs')

/-- The two groups remaining after a wait. -/
def G6 (t : Fin 128) (m : Nat) : List (List (BitVec 32)) :=
  [gA t (m + 1), gB t (m + 1)]

/-- Four groups before the wait. -/
def G8 (t : Fin 128) (m : Nat) : List (List (BitVec 32)) :=
  G6 t m ++ [gA t (m + 2), gB t (m + 2)]

theorem G8_drop (t : Fin 128) (m : Nat) : (G8 t m).drop 2 = G6 t (m + 1) := rfl

def Good (nb N : Nat) (t : Fin 128) (E : Nat) (l : List (BitVec 32)) : Prop :=
  l.Nodup ∧ ∀ d ∈ l, CopyOK nb N t E d

theorem Good.prefix {nb N : Nat} {t : Fin 128} {E : Nat} {l l' : List (BitVec 32)}
    (h : Good nb N t E l) (hp : l' <+: l) : Good nb N t E l' :=
  ⟨h.1.sublist hp.sublist, fun d hd => h.2 d (hp.subset hd)⟩

theorem Good.nil (nb N : Nat) (t : Fin 128) (E : Nat) : Good nb N t E [] :=
  ⟨List.nodup_nil, fun _ h => by simp at h⟩

theorem good6 (nb N : Nat) (t : Fin 128) (E m : Nat) (hE : E < nb * N + 2)
    (hs : ∀ s, RS nb E s → s = m % 2) : Good nb N t E (G6 t m).flatten := by
  have hfl : (G6 t m).flatten = [m + 1].flatMap fun s => gA t s ++ gB t s := by
    simp [G6, List.flatMap]
  rw [hfl]
  refine ⟨nodup_stages t _ ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil,
      List.nodup_nil, not_false_eq_true, and_true]
  · intro d hd
    rw [List.mem_flatMap] at hd
    obtain ⟨s, hs', hd⟩ := hd
    obtain ⟨hown, hreg⟩ := g_ok t s d hd
    refine ⟨hE, hown, fun s0 hs0 hreg0 => ?_⟩
    have := hs s0 hs0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    obtain ⟨_, hreg⟩ := hreg
    obtain ⟨_, hreg0⟩ := hreg0
    omega

theorem good8 (nb N : Nat) (t : Fin 128) (E m : Nat) (hE : E < nb * N + 2) (hs : E % nb = 0) :
    Good nb N t E (G8 t m).flatten := by
  have hfl : (G8 t m).flatten = [m + 1, m + 2].flatMap fun s => gA t s ++ gB t s := by
    simp [G8, G6, List.flatMap]
  rw [hfl]
  refine ⟨nodup_stages t _ ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      List.nodup_nil, or_false, not_false_eq_true, and_true]
    omega
  · intro d hd
    rw [List.mem_flatMap] at hd
    obtain ⟨s, -, hd⟩ := hd
    exact ⟨hE, (g_ok t s d hd).1, fun s0 hs0 => absurd hs hs0.1⟩

/-! ### Part 2: loop-carried registers, addresses of the reads -/

def c280 (j : Nat) : BitVec 32 := BitVec.ofNat 32 j

/-- index of the 3 values of `%r246` at the start of an iteration (2: the value -1 of iteration 0) -/
def ix (j : Nat) : Fin 3 := if j = 0 then 2 else ⟨(j + 1) % 2, by omega⟩

def e246 (e : Fin 3) : BitVec 32 := if e.val = 2 then 4294967295#32 else BitVec.ofNat 32 e.val

/-- the stage that the reads at the end of the iteration use -/
def nxt (e : Fin 3) : Nat := if e.val = 2 then 1 else (e.val + 2) % 2

def c246 (j : Nat) : BitVec 32 := e246 (ix j)
def c244 (j : Nat) : BitVec 32 := BitVec.ofNat 32 (8192 + 4096 * (j % 2))
def c245 (j : Nat) : BitVec 32 := BitVec.ofNat 32 (4096 * (j % 2))
def c243 (P : Inputs) (j : Nat) : BitVec 32 := V.r243 P + BitVec.ofNat 32 j * 4294967264#32
def c53 (t pid : BitVec 32) (P : Inputs) (j : Nat) : BitVec 64 :=
  V.q53 t pid P + BitVec.ofNat 64 j * 64#64
def c54 (t pid : BitVec 32) (P : Inputs) (j : Nat) : BitVec 64 :=
  V.q54 t pid P + BitVec.ofNat 64 j * 64#64
def c55 (t pid : BitVec 32) (P : Inputs) (j : Nat) : BitVec 64 :=
  V.q55 t pid P + BitVec.ofNat 64 j * 64#64
def c56 (t pid : BitVec 32) (P : Inputs) (j : Nat) : BitVec 64 :=
  V.q56 t pid P + BitVec.ofNat 64 j * 64#64
theorem nxt_ix (j : Nat) : nxt (ix j) = (j + 1) % 2 := by
  unfold nxt ix
  split
  · next h => subst h; rfl
  · simp only []
    split
    · next h => omega
    · omega

/-- the registers that the loop changes, at the start of iteration `j` -/
structure Car (P : Inputs) (t pid : BitVec 32) (j : Nat) (y : LaneState) : Prop where
  r280 : y.r32 ⟨280⟩ = c280 j
  r246 : y.r32 ⟨246⟩ = c246 j
  r244 : y.r32 ⟨244⟩ = c244 j
  r245 : y.r32 ⟨245⟩ = c245 j
  r247 : y.r32 ⟨247⟩ = sg j
  r243 : y.r32 ⟨243⟩ = c243 P j
  q53 : y.r64 ⟨53⟩ = c53 t pid P j
  q54 : y.r64 ⟨54⟩ = c54 t pid P j
  q55 : y.r64 ⟨55⟩ = c55 t pid P j
  q56 : y.r64 ⟨56⟩ = c56 t pid P j

theorem z280 : V.r280 = c280 0 := by decide +kernel
theorem z246 : V.r246 = c246 0 := by decide +kernel
theorem z244 : V.r244 = c244 0 := by decide +kernel
theorem z245 : V.r245 = c245 0 := by decide +kernel
theorem z247 : V.r247 = sg 0 := by decide +kernel
theorem z243 (P : Inputs) : V.r243 P = c243 P 0 := by simp [c243]
theorem z53 (t pid : BitVec 32) (P : Inputs) : V.q53 t pid P = c53 t pid P 0 := by simp [c53]
theorem z54 (t pid : BitVec 32) (P : Inputs) : V.q54 t pid P = c54 t pid P 0 := by simp [c54]
theorem z55 (t pid : BitVec 32) (P : Inputs) : V.q55 t pid P = c55 t pid P 0 := by simp [c55]
theorem z56 (t pid : BitVec 32) (P : Inputs) : V.q56 t pid P = c56 t pid P 0 := by simp [c56]
theorem n280 (j : Nat) : V.Lr280 (c280 j) = c280 (j + 1) := by
  simp [V.Lr280, c280, BitVec.ofNat_add]

theorem sg_step4 : ∀ c : Fin 2, V.Lr247 (sg c.val) = sg (c.val + 1) := by decide +kernel

theorem n247 (j : Nat) : V.Lr247 (sg j) = sg (j + 1) := by
  rw [sg_mod j, sg_mod (j + 1)]
  have := sg_step4 ⟨j % 2, Nat.mod_lt _ (by decide)⟩
  rw [this, sg_mod (j % 2 + 1)]
  rw [show (j % 2 + 1) % 2 = (j + 1) % 2 by omega]

theorem e_step5 : ∀ e : Fin 3, V.Lr246 (e246 e) = BitVec.ofNat 32 ((nxt e + 1) % 2) ∧
    V.Lr244 (e246 e) = BitVec.ofNat 32 (8192 + 4096 * nxt e) ∧
    V.Lr245 (e246 e) = BitVec.ofNat 32 (4096 * nxt e) := by decide +kernel

theorem n246 (j : Nat) : V.Lr246 (c246 j) = c246 (j + 1) := by
  unfold c246
  rw [(e_step5 (ix j)).1, nxt_ix]
  unfold ix e246
  simp only [Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, ↓reduceIte]
  split
  · omega
  · rw [show (j + 1 + 1) % 2 = ((j + 1) % 2 + 1) % 2 by omega]

theorem n244 (j : Nat) : V.Lr244 (c246 j) = c244 (j + 1) := by
  unfold c246 c244
  rw [(e_step5 (ix j)).2.1, nxt_ix]

theorem n245 (j : Nat) : V.Lr245 (c246 j) = c245 (j + 1) := by
  unfold c246 c245
  rw [(e_step5 (ix j)).2.2, nxt_ix]

theorem n243 (P : Inputs) (j : Nat) : V.Lr243 (c243 P j) = c243 P (j + 1) := by
  unfold V.Lr243 c243
  rw [BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc]
  congr 1

theorem n53 (t pid : BitVec 32) (P : Inputs) (j : Nat) :
    V.Lq53 (c53 t pid P j) = c53 t pid P (j + 1) := by
  unfold V.Lq53 c53
  rw [BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc]
  congr 1

theorem n54 (t pid : BitVec 32) (P : Inputs) (j : Nat) :
    V.Lq54 (c54 t pid P j) = c54 t pid P (j + 1) := by
  unfold V.Lq54 c54
  rw [BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc]
  congr 1

theorem n55 (t pid : BitVec 32) (P : Inputs) (j : Nat) :
    V.Lq55 (c55 t pid P j) = c55 t pid P (j + 1) := by
  unfold V.Lq55 c55
  rw [BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc]
  congr 1

theorem n56 (t pid : BitVec 32) (P : Inputs) (j : Nat) :
    V.Lq56 (c56 t pid P j) = c56 t pid P (j + 1) := by
  unfold V.Lq56 c56
  rw [BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc]
  congr 1

def proGrps (t : BitVec 32) : List (List (BitVec 32)) :=
  [[V.r56 t, V.r58 t], [V.r60 t, V.r61 t], [V.r63 t, V.r65 t], [V.r67 t, V.r68 t]]

theorem pro_eq : ∀ t : Fin 128, proGrps (tv t) = G8 t 1 := by decide +kernel

theorem g_new (t : Fin 128) (j : Nat) :
    [gA t j, gB t j] = [gA t (j + 2 + 2), gB t (j + 2 + 2)] := by
  rw [gA_mod t (j + 2 + 2), gB_mod t (j + 2 + 2), gA_mod t j, gB_mod t j,
    show (j + 2 + 2) % 2 = j % 2 by omega]

/-- a read of 16 bytes at `d` in the tiles of stage `s` -/
abbrev RdOK (s : Nat) (d : BitVec 32) : Prop := d.toNat % 16 = 0 ∧ Reg s d.toNat

def rdPro (t : Fin 128) : List (BitVec 32) :=
  [V.r121 (tv t) + 0, V.r121 (tv t) + 2048, V.r127 (tv t) + 8192, V.r127 (tv t) + 10240]

def rdTop (t : Fin 128) (j : Nat) : List (BitVec 32) :=
  [V.Lr168 (tv t) (c245 j) + 0, V.Lr168 (tv t) (c245 j) + 2048,
   V.Lr169 (tv t) (c244 j) + 0, V.Lr169 (tv t) (c244 j) + 2048]

def rdBotE (t : Fin 128) (e : Fin 3) : List (BitVec 32) :=
  [V.Lr180 (tv t) (e246 e) + 0, V.Lr180 (tv t) (e246 e) + 2048,
   V.Lr189 (tv t) (e246 e) + 8192, V.Lr189 (tv t) (e246 e) + 10240]

def rdBot (t : Fin 128) (j : Nat) : List (BitVec 32) := rdBotE t (ix j)

def ldSlots (t : Fin 128) : List (BitVec 32) :=
  [V.Lr236 (tv t) + 0, V.Lr236 (tv t) + 512, V.Lr238 (tv t) + 2048, V.Lr238 (tv t) + 2560, V.Lr240 (tv t) + 4096, V.Lr240 (tv t) + 4608, V.Lr242 (tv t) + 6144, V.Lr242 (tv t) + 6656]

theorem rd_pro (t : Fin 128) (d : BitVec 32) (hd : d ∈ rdPro t) : RdOK 0 d := by
  have h : ((List.finRange 128).all fun t => (rdPro t).all fun d => decide (RdOK 0 d)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.1 (all64 h t) d hd)

theorem rd_top (t : Fin 128) (j : Nat) (d : BitVec 32) (hd : d ∈ rdTop t j) : RdOK (j % 2) d := by
  have h : ((List.finRange 128).all fun t => (List.finRange 2).all fun c =>
      (rdTop t c.val).all fun d => decide (RdOK c.val d)) = true := by decide +kernel
  have hj : rdTop t j = rdTop t (j % 2) := by
    unfold rdTop c244 c245; rw [Nat.mod_mod]
  rw [hj] at hd
  exact of_decide_eq_true
    (List.all_eq_true.1 (all4 (all64 h t) ⟨j % 2, Nat.mod_lt _ (by decide)⟩) d hd)

theorem rd_bot (t : Fin 128) (j : Nat) (d : BitVec 32) (hd : d ∈ rdBot t j) :
    RdOK ((j + 1) % 2) d := by
  have h : ((List.finRange 128).all fun t => (List.finRange 3).all fun e =>
      (rdBotE t e).all fun d => decide (RdOK (nxt e) d)) = true := by decide +kernel
  rw [← nxt_ix]
  exact of_decide_eq_true (List.all_eq_true.1 (all5 (all64 h t) (ix j)) d hd)

theorem ld_ok (t : Fin 128) (d : BitVec 32) (hd : d ∈ ldSlots t) :
    d.toNat % 8 = 0 ∧ d.toNat + 8 ≤ 16384 := by
  have h : ((List.finRange 128).all fun t => (ldSlots t).all fun d =>
      decide (d.toNat % 8 = 0 ∧ d.toNat + 8 ≤ 16384)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.1 (all64 h t) d hd)

end M
--- AGENT
