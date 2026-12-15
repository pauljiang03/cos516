--- AGENT
import Agent.Plain.Helper.RaceVals

/-! Facts about the values of the registers of plainGemm (kernels A and B have the same values).
Part 1: shared memory. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace M
open RaceLib

/-- `%tid.x` of thread `t` of a block with 64 threads -/
def tv (t : Fin 64) : BitVec 32 := BitVec.ofNat 32 t.val

/-- the 16 bytes at `x` are in the tiles of stage `s` (A tile or B tile) -/
abbrev Reg (s x : Nat) : Prop :=
  s < 4 ∧ ((16384 + 2048 * s ≤ x ∧ x + 16 ≤ 16384 + 2048 * s + 2048) ∨
    (4096 * s ≤ x ∧ x + 16 ≤ 4096 * s + 4096))

/-- `d` is a destination of `cp.async` that only thread `t` uses -/
abbrev OwnCp (t : Fin 64) (d : BitVec 32) : Prop :=
  d.toNat % 16 = 0 ∧
  ((d.toNat < 16384 ∧ d.toNat % 1024 = (V.r134 (tv t)).toNat) ∨
   (16384 ≤ d.toNat ∧ d.toNat < 24576 ∧ d.toNat % 1024 = (V.r130 (tv t)).toNat))

/-- the 4 addresses where thread `t` stores its part of the result before the copy to C -/
abbrev stSlots (t : Fin 64) : List (BitVec 32) :=
  [V.Lr263 (tv t), V.Lr269 (tv t), V.Lr275 (tv t), V.Lr281 (tv t)]

abbrev OwnSt (t : Fin 64) (d : BitVec 32) : Prop := d ∈ stSlots t

/-- `s` is the stage that the block reads between barrier `E` and the next barrier
(`nb` barriers for each iteration of the loop) -/
abbrev RS (nb E s : Nat) : Prop := E % nb ≠ 0 ∧ s = ((E - 1) / nb) % 4

/-- the accesses to shared memory that thread `t` can do between barrier `E` and the next one -/
def AllowS (nb N : Nat) (t : Fin 64) (E : Nat) (a : Access) : Prop :=
  ∃ d, a.range = Range.shared d 16 ∧ d.toNat + 16 ≤ 24576 ∧
    ((E < nb * N + 2 ∧ ((a.write = false ∧ ∃ s, RS nb E s ∧ Reg s d.toNat) ∨
        (OwnCp t d ∧ ∀ s, RS nb E s → ¬ Reg s d.toNat))) ∨
     (E = nb * N + 2 ∧ OwnSt t d) ∨ (nb * N + 2 < E ∧ a.write = false))

/-- the destinations of the open copies of thread `t` between barrier `E` and the next one -/
def CopyOK (nb N : Nat) (t : Fin 64) (E : Nat) (d : BitVec 32) : Prop :=
  E < nb * N + 2 ∧ OwnCp t d ∧ ∀ s, RS nb E s → ¬ Reg s d.toNat

theorem slotA_inj : ∀ t t' : Fin 64, (V.r130 (tv t)).toNat = (V.r130 (tv t')).toNat → t = t' := by
  decide +kernel

theorem slotB_inj : ∀ t t' : Fin 64, (V.r134 (tv t)).toNat = (V.r134 (tv t')).toNat → t = t' := by
  decide +kernel

theorem all64 {p : Fin 64 → Bool} (h : (List.finRange 64).all p = true) (t : Fin 64) : p t = true :=
  List.all_eq_true.1 h t (List.mem_finRange t)

theorem all4 {p : Fin 4 → Bool} (h : (List.finRange 4).all p = true) (t : Fin 4) : p t = true :=
  List.all_eq_true.1 h t (List.mem_finRange t)

theorem all5 {p : Fin 5 → Bool} (h : (List.finRange 5).all p = true) (t : Fin 5) : p t = true :=
  List.all_eq_true.1 h t (List.mem_finRange t)

theorem st_disj (t t' : Fin 64) (ht : t ≠ t') (d : BitVec 32) (hd : d ∈ stSlots t) (d' : BitVec 32)
    (hd' : d' ∈ stSlots t') : d.toNat + 16 ≤ d'.toNat ∨ d'.toNat + 16 ≤ d.toNat := by
  have h : ((List.finRange 64).all fun t => (List.finRange 64).all fun t' => t == t' ||
      (stSlots t).all fun d => (stSlots t').all fun d' =>
        decide (d.toNat + 16 ≤ d'.toNat ∨ d'.toNat + 16 ≤ d.toNat)) = true := by decide +kernel
  have h1 := all64 (all64 h t) t'
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 ht
  · exact of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h1 d hd) d' hd')

theorem st_safe (t : Fin 64) (d : BitVec 32) (hd : d ∈ stSlots t) :
    d.toNat % 16 = 0 ∧ d.toNat + 16 ≤ 24576 := by
  have h : ((List.finRange 64).all fun t => (stSlots t).all fun d =>
      decide (d.toNat % 16 = 0 ∧ d.toNat + 16 ≤ 24576)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.1 (all64 h t) d hd)

theorem ownCp_ne {t t' : Fin 64} {d d' : BitVec 32} (h : OwnCp t d) (h' : OwnCp t' d')
    (ht : t ≠ t') (h1 : d.toNat < d'.toNat + 16) (h2 : d'.toNat < d.toNat + 16) : False := by
  obtain ⟨ha, hb⟩ := h
  obtain ⟨ha', hb'⟩ := h'
  have heq : d.toNat = d'.toNat := by omega
  rcases hb with ⟨h3, h4⟩ | ⟨h3, h4, h5⟩ <;> rcases hb' with ⟨h3', h4'⟩ | ⟨h3', h4', h5'⟩
  · exact ht (slotB_inj t t' (by omega))
  · omega
  · omega
  · exact ht (slotA_inj t t' (by omega))

theorem allow_nc (nb N : Nat) {t t' : Fin 64} {E : Nat} {a a' : Access} (ht : t ≠ t')
    (h : AllowS nb N t E a) (h' : AllowS nb N t' E a') (hov : a.range.overlap a'.range)
    (hw : a.write = true ∨ a'.write = true) : False := by
  obtain ⟨d, hr, hd, hc⟩ := h
  obtain ⟨d', hr', hd', hc'⟩ := h'
  rw [hr, hr'] at hov
  obtain ⟨h1, h2⟩ := overlap_shared hov (by omega) (by omega)
  rcases hc with ⟨hE, hc⟩ | ⟨hE, hc⟩ | ⟨hE, hc⟩ <;>
    rcases hc' with ⟨hE', hc'⟩ | ⟨hE', hc'⟩ | ⟨hE', hc'⟩ <;> try omega
  · rcases hc with ⟨hwr, s, hs, hreg⟩ | ⟨hown, hno⟩ <;>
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
  · have := st_disj t t' ht d hc d' hc'
    omega
  · rcases hw with hw | hw
    · rw [hc] at hw; cases hw
    · rw [hc'] at hw; cases hw

theorem copy_nc (nb N : Nat) {t t' : Fin 64} {E : Nat} {d : BitVec 32} {a : Access} (ht : t ≠ t')
    (h : CopyOK nb N t E d) (h' : AllowS nb N t' E a)
    (hov : a.range.overlap (Range.shared d 16)) : False := by
  obtain ⟨hE, hown, hno⟩ := h
  obtain ⟨d', hr', hd', hc'⟩ := h'
  rw [hr'] at hov
  have hd : d.toNat + 16 ≤ 24576 := by obtain ⟨_, h | h⟩ := hown <;> omega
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
theorem copy_rd (nb N : Nat) {t : Fin 64} {E s : Nat} {d x : BitVec 32} (h : CopyOK nb N t E d)
    (hs : RS nb E s) (hx : Reg s x.toNat)
    (hov : (Range.shared x 16).overlap (Range.shared d 16)) : False := by
  obtain ⟨hE, hown, hno⟩ := h
  have hd : d.toNat + 16 ≤ 24576 := by obtain ⟨_, h | h⟩ := hown <;> omega
  obtain ⟨hs4, hx⟩ := hx
  obtain ⟨h1, h2⟩ := overlap_shared hov (by omega) (by omega)
  apply hno s hs
  obtain ⟨hal, -⟩ := hown
  refine ⟨hs4, ?_⟩
  omega

/-- two destinations of the same thread that overlap are equal -/
theorem copy_own {t : Fin 64} {d x : BitVec 32} (h : OwnCp t d) (hx : OwnCp t x)
    (hov : (Range.shared x 16).overlap (Range.shared d 16)) : x = d := by
  have hd : d.toNat + 16 ≤ 24576 := by obtain ⟨_, h | h⟩ := h <;> omega
  have hx' : x.toNat + 16 ≤ 24576 := by obtain ⟨_, h | h⟩ := hx <;> omega
  obtain ⟨h1, h2⟩ := overlap_shared hov (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  obtain ⟨ha, -⟩ := h
  obtain ⟨hb, -⟩ := hx
  omega

theorem ownCp_bound {t : Fin 64} {d : BitVec 32} (h : OwnCp t d) :
    d.toNat % 16 = 0 ∧ d.toNat + 16 ≤ 24576 := by
  obtain ⟨ha, h | h⟩ := h <;> exact ⟨ha, by omega⟩

/-! ### the destinations of `cp.async` by stage -/

/-- value of the stage register `%r302` before the `cp.async` instructions of stage `s` in the loop -/
def sg (s : Nat) : BitVec 32 := BitVec.ofNat 32 ((s + 3) % 4)

/-- destinations of the A tile of stage `s` -/
def gA (t : Fin 64) (s : Nat) : List (BitVec 32) :=
  [V.Lr173 (tv t) (sg s), V.Lr174 (tv t) (sg s)]

/-- destinations of the B tile of stage `s` -/
def gB (t : Fin 64) (s : Nat) : List (BitVec 32) :=
  [V.Lr176 (tv t) (sg s), V.Lr177 (tv t) (sg s), V.Lr179 (tv t) (sg s), V.Lr180 (tv t) (sg s)]

theorem sg_mod (s : Nat) : sg s = sg (s % 4) := by
  unfold sg; rw [show (s % 4 + 3) % 4 = (s + 3) % 4 by omega]

theorem gA_mod (t : Fin 64) (s : Nat) : gA t s = gA t (s % 4) := by unfold gA; rw [sg_mod]
theorem gB_mod (t : Fin 64) (s : Nat) : gB t s = gB t (s % 4) := by unfold gB; rw [sg_mod]

theorem g_ok4 (t : Fin 64) (c : Fin 4) (d : BitVec 32) (hd : d ∈ gA t c.val ++ gB t c.val) :
    OwnCp t d ∧ Reg c.val d.toNat := by
  have h : ((List.finRange 64).all fun t => (List.finRange 4).all fun c =>
      (gA t c.val ++ gB t c.val).all fun d => decide (OwnCp t d ∧ Reg c.val d.toNat)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.1 (all4 (all64 h t) c) d hd)

theorem g_nodup4 : ∀ t : Fin 64, ∀ c : Fin 4, (gA t c.val ++ gB t c.val).Nodup := by
  decide +kernel

theorem g_ok (t : Fin 64) (s : Nat) (d : BitVec 32) (h : d ∈ gA t s ++ gB t s) :
    OwnCp t d ∧ Reg (s % 4) d.toNat := by
  rw [gA_mod, gB_mod] at h
  exact g_ok4 t ⟨s % 4, Nat.mod_lt _ (by decide)⟩ d h

theorem g_nodup (t : Fin 64) (s : Nat) : (gA t s ++ gB t s).Nodup := by
  rw [gA_mod, gB_mod]
  exact g_nodup4 t ⟨s % 4, Nat.mod_lt _ (by decide)⟩

theorem nodup_stages (t : Fin 64) : ∀ l : List Nat, (l.map (· % 4)).Nodup →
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
      have : s % 4 = s' % 4 := by
        obtain ⟨_, h1⟩ := h1
        obtain ⟨_, h2⟩ := h2
        omega
      exact h.1 (by rw [this]; exact List.mem_map_of_mem hs')

/-- the 6 open groups at the start of an iteration (stages `m+1`, `m+2`, `m+3`) -/
def G6 (t : Fin 64) (m : Nat) : List (List (BitVec 32)) :=
  [gA t (m + 1), gB t (m + 1), gA t (m + 2), gB t (m + 2), gA t (m + 3), gB t (m + 3)]

/-- the 8 open groups before a `wait_group 6` completes two of them -/
def G8 (t : Fin 64) (m : Nat) : List (List (BitVec 32)) :=
  G6 t m ++ [gA t (m + 4), gB t (m + 4)]

theorem G8_drop (t : Fin 64) (m : Nat) : (G8 t m).drop 2 = G6 t (m + 1) := rfl

def Good (nb N : Nat) (t : Fin 64) (E : Nat) (l : List (BitVec 32)) : Prop :=
  l.Nodup ∧ ∀ d ∈ l, CopyOK nb N t E d

theorem Good.prefix {nb N : Nat} {t : Fin 64} {E : Nat} {l l' : List (BitVec 32)}
    (h : Good nb N t E l) (hp : l' <+: l) : Good nb N t E l' :=
  ⟨h.1.sublist hp.sublist, fun d hd => h.2 d (hp.subset hd)⟩

theorem Good.nil (nb N : Nat) (t : Fin 64) (E : Nat) : Good nb N t E [] :=
  ⟨List.nodup_nil, fun _ h => by simp at h⟩

theorem good6 (nb N : Nat) (t : Fin 64) (E m : Nat) (hE : E < nb * N + 2)
    (hs : ∀ s, RS nb E s → s = m % 4) : Good nb N t E (G6 t m).flatten := by
  have hfl : (G6 t m).flatten = [m + 1, m + 2, m + 3].flatMap fun s => gA t s ++ gB t s := by
    simp [G6, List.flatMap]
  rw [hfl]
  refine ⟨nodup_stages t _ ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      List.nodup_nil, or_false, not_false_eq_true, and_true]
    omega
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

theorem good8 (nb N : Nat) (t : Fin 64) (E m : Nat) (hE : E < nb * N + 2) (hs : E % nb = 0) :
    Good nb N t E (G8 t m).flatten := by
  have hfl : (G8 t m).flatten = [m + 1, m + 2, m + 3, m + 4].flatMap fun s => gA t s ++ gB t s := by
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

def c335 (j : Nat) : BitVec 32 := BitVec.ofNat 32 j

/-- index of the 5 values of `%r301` at the start of an iteration (4: the value -1 of iteration 0) -/
def ix (j : Nat) : Fin 5 := if j = 0 then 4 else ⟨(j + 3) % 4, by omega⟩

def e301 (e : Fin 5) : BitVec 32 := if e.val = 4 then 4294967295#32 else BitVec.ofNat 32 e.val

/-- the stage that the reads at the end of the iteration use -/
def nxt (e : Fin 5) : Nat := if e.val = 4 then 1 else (e.val + 2) % 4

def c301 (j : Nat) : BitVec 32 := e301 (ix j)
def c300 (j : Nat) : BitVec 32 := BitVec.ofNat 32 (16384 + 2048 * (j % 4))
def c299 (j : Nat) : BitVec 32 := BitVec.ofNat 32 (4096 * (j % 4))
def c298 (P : Params) (j : Nat) : BitVec 32 := V.r298 P + BitVec.ofNat 32 j * 4294967264#32
def c59 (t pid : BitVec 32) (P : Params) (j : Nat) : BitVec 64 :=
  V.q59 t pid P + BitVec.ofNat 64 j * 64#64
def c60 (t pid : BitVec 32) (P : Params) (j : Nat) : BitVec 64 :=
  V.q60 t pid P + BitVec.ofNat 64 j * 64#64
def c61 (P : Params) (j : Nat) : BitVec 64 := V.q61 P + BitVec.ofNat 64 j * V.q9 P

theorem nxt_ix (j : Nat) : nxt (ix j) = (j + 1) % 4 := by
  unfold nxt ix
  split
  · next h => subst h; rfl
  · simp only []
    split
    · next h => omega
    · omega

/-- the registers that the loop changes, at the start of iteration `j` -/
structure Car (P : Params) (t pid : BitVec 32) (j : Nat) (y : LaneState) : Prop where
  r335 : y.r32 ⟨335⟩ = c335 j
  r301 : y.r32 ⟨301⟩ = c301 j
  r300 : y.r32 ⟨300⟩ = c300 j
  r299 : y.r32 ⟨299⟩ = c299 j
  q61 : y.r64 ⟨61⟩ = c61 P j
  r302 : y.r32 ⟨302⟩ = sg j
  r298 : y.r32 ⟨298⟩ = c298 P j
  q60 : y.r64 ⟨60⟩ = c60 t pid P j
  q59 : y.r64 ⟨59⟩ = c59 t pid P j

theorem z335 : V.r335 = c335 0 := by decide +kernel
theorem z301 : V.r301 = c301 0 := by decide +kernel
theorem z300 : V.r300 = c300 0 := by decide +kernel
theorem z299 : V.r299 = c299 0 := by decide +kernel
theorem z302 : V.r302 = sg 0 := by decide +kernel
theorem z298 (P : Params) : V.r298 P = c298 P 0 := by simp [c298]
theorem z59 (t pid : BitVec 32) (P : Params) : V.q59 t pid P = c59 t pid P 0 := by simp [c59]
theorem z60 (t pid : BitVec 32) (P : Params) : V.q60 t pid P = c60 t pid P 0 := by simp [c60]
theorem z61 (P : Params) : V.q61 P = c61 P 0 := by simp [c61]

theorem n335 (j : Nat) : V.Lr335 (c335 j) = c335 (j + 1) := by
  simp [V.Lr335, c335, BitVec.ofNat_add]

theorem sg_step4 : ∀ c : Fin 4, V.Lr302 (sg c.val) = sg (c.val + 1) := by decide +kernel

theorem n302 (j : Nat) : V.Lr302 (sg j) = sg (j + 1) := by
  rw [sg_mod j, sg_mod (j + 1)]
  have := sg_step4 ⟨j % 4, Nat.mod_lt _ (by decide)⟩
  rw [this, sg_mod (j % 4 + 1)]
  rw [show (j % 4 + 1) % 4 = (j + 1) % 4 by omega]

theorem e_step5 : ∀ e : Fin 5, V.Lr301 (e301 e) = BitVec.ofNat 32 ((nxt e + 3) % 4) ∧
    V.Lr300 (e301 e) = BitVec.ofNat 32 (16384 + 2048 * nxt e) ∧
    V.Lr299 (e301 e) = BitVec.ofNat 32 (4096 * nxt e) := by decide +kernel

theorem n301 (j : Nat) : V.Lr301 (c301 j) = c301 (j + 1) := by
  unfold c301
  rw [(e_step5 (ix j)).1, nxt_ix]
  unfold ix e301
  simp only [Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, ↓reduceIte]
  split
  · omega
  · rw [show (j + 1 + 3) % 4 = ((j + 1) % 4 + 3) % 4 by omega]

theorem n300 (j : Nat) : V.Lr300 (c301 j) = c300 (j + 1) := by
  unfold c301 c300
  rw [(e_step5 (ix j)).2.1, nxt_ix]

theorem n299 (j : Nat) : V.Lr299 (c301 j) = c299 (j + 1) := by
  unfold c301 c299
  rw [(e_step5 (ix j)).2.2, nxt_ix]

theorem n298 (P : Params) (j : Nat) : V.Lr298 (c298 P j) = c298 P (j + 1) := by
  unfold V.Lr298 c298
  rw [BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc]
  congr 1

theorem n59 (t pid : BitVec 32) (P : Params) (j : Nat) :
    V.Lq59 (c59 t pid P j) = c59 t pid P (j + 1) := by
  unfold V.Lq59 c59
  rw [BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc]
  congr 1

theorem n60 (t pid : BitVec 32) (P : Params) (j : Nat) :
    V.Lq60 (c60 t pid P j) = c60 t pid P (j + 1) := by
  unfold V.Lq60 c60
  rw [BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc]
  congr 1

theorem n61 (P : Params) (j : Nat) : V.Lq61 P (c61 P j) = c61 P (j + 1) := by
  unfold V.Lq61 c61
  rw [BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc]
  congr 1
  simp

/-- the groups of the 24 `cp.async` instructions before the loop -/
def proGrps (t : BitVec 32) : List (List (BitVec 32)) :=
  [[V.r44 t, V.r45 t], [V.r47 t, V.r48 t, V.r50 t, V.r51 t],
   [V.r53 t, V.r54 t], [V.r56 t, V.r57 t, V.r59 t, V.r60 t],
   [V.r62 t, V.r63 t], [V.r65 t, V.r66 t, V.r68 t, V.r69 t],
   [V.r71 t, V.r72 t], [V.r74 t, V.r75 t, V.r77 t, V.r78 t]]

theorem pro_eq : ∀ t : Fin 64, proGrps (tv t) = G8 t 3 := by decide +kernel

theorem g_new (t : Fin 64) (j : Nat) :
    [gA t j, gB t j] = [gA t (j + 4 + 4), gB t (j + 4 + 4)] := by
  rw [gA_mod t (j + 4 + 4), gB_mod t (j + 4 + 4), gA_mod t j, gB_mod t j,
    show (j + 4 + 4) % 4 = j % 4 by omega]

/-- a read of 16 bytes at `d` in the tiles of stage `s` -/
abbrev RdOK (s : Nat) (d : BitVec 32) : Prop := d.toNat % 16 = 0 ∧ Reg s d.toNat

def rdPro (t : Fin 64) : List (BitVec 32) :=
  [V.r15 (tv t) + 16384, V.r15 (tv t) + 17408, V.r27 (tv t) + 0, V.r33 (tv t) + 0]

def rdTop (t : Fin 64) (j : Nat) : List (BitVec 32) :=
  [V.Lr199 (tv t) (c300 j) + 0, V.Lr199 (tv t) (c300 j) + 1024,
   V.Lr200 (tv t) (c299 j) + 2048, V.Lr201 (tv t) (c299 j) + 2048]

def rdBotE (t : Fin 64) (e : Fin 5) : List (BitVec 32) :=
  [V.Lr214 (tv t) (e301 e) + 16384, V.Lr214 (tv t) (e301 e) + 17408,
   V.Lr223 (tv t) (e301 e) + 0, V.Lr228 (tv t) (e301 e) + 0]

def rdBot (t : Fin 64) (j : Nat) : List (BitVec 32) :=
  [V.Lr214 (tv t) (c301 j) + 16384, V.Lr214 (tv t) (c301 j) + 17408,
   V.Lr223 (tv t) (c301 j) + 0, V.Lr228 (tv t) (c301 j) + 0]

def ldSlots (t : Fin 64) : List (BitVec 32) :=
  [V.Lr291 (tv t) + 0, V.Lr293 (tv t) + 1024, V.Lr295 (tv t) + 2048, V.Lr297 (tv t) + 3072]

theorem rd_pro (t : Fin 64) (d : BitVec 32) (hd : d ∈ rdPro t) : RdOK 0 d := by
  have h : ((List.finRange 64).all fun t => (rdPro t).all fun d => decide (RdOK 0 d)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.1 (all64 h t) d hd)

theorem rd_top (t : Fin 64) (j : Nat) (d : BitVec 32) (hd : d ∈ rdTop t j) : RdOK (j % 4) d := by
  have h : ((List.finRange 64).all fun t => (List.finRange 4).all fun c =>
      (rdTop t c.val).all fun d => decide (RdOK c.val d)) = true := by decide +kernel
  have hj : rdTop t j = rdTop t (j % 4) := by
    unfold rdTop c300 c299; rw [Nat.mod_mod]
  rw [hj] at hd
  exact of_decide_eq_true
    (List.all_eq_true.1 (all4 (all64 h t) ⟨j % 4, Nat.mod_lt _ (by decide)⟩) d hd)

theorem rd_bot (t : Fin 64) (j : Nat) (d : BitVec 32) (hd : d ∈ rdBot t j) :
    RdOK ((j + 1) % 4) d := by
  have h : ((List.finRange 64).all fun t => (List.finRange 5).all fun e =>
      (rdBotE t e).all fun d => decide (RdOK (nxt e) d)) = true := by decide +kernel
  rw [← nxt_ix]
  exact of_decide_eq_true (List.all_eq_true.1 (all5 (all64 h t) (ix j)) d hd)

theorem ld_ok (t : Fin 64) (d : BitVec 32) (hd : d ∈ ldSlots t) :
    d.toNat % 16 = 0 ∧ d.toNat + 16 ≤ 24576 := by
  have h : ((List.finRange 64).all fun t => (ldSlots t).all fun d =>
      decide (d.toNat % 16 = 0 ∧ d.toNat + 16 ≤ 24576)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.1 (all64 h t) d hd)

end M
--- AGENT
