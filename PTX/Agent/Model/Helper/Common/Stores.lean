import Agent.Model.Spec

/-! The effect of the store accesses of a step (`Mem.writeBytes`, `State.apply`, `stepStores`):
`Upd`, `applyStores_upd`, `stepStores_rest`. -/

namespace Model

/-- the registers, the copies and the parameters are the same in two states -/
def SameRest (s t : State) : Prop :=
  s.warp = t.warp ∧ s.async = t.async ∧ s.params = t.params

/-- `f` changes only memory: it writes the bytes of `S` and `G` with values that do not depend on
the memory before, and it changes no other byte -/
def Upd (f : State → State) (S : BitVec 32 → Prop) (G : BitVec 64 → Prop) : Prop :=
  ∀ s, SameRest (f s) s ∧
    (∀ a, (S a → ∀ t, (f s).shared a = (f t).shared a) ∧ (¬ S a → (f s).shared a = s.shared a)) ∧
    (∀ a, (G a → ∀ t, (f s).global a = (f t).global a) ∧ (¬ G a → (f s).global a = s.global a))

theorem Upd.id : Upd (fun s => s) (fun _ => False) (fun _ => False) :=
  fun _ => ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨fun h => h.elim, fun _ => rfl⟩,
    fun _ => ⟨fun h => h.elim, fun _ => rfl⟩⟩

theorem Upd.comp {f g : State → State} {S S' : BitVec 32 → Prop} {G G' : BitVec 64 → Prop}
    (hf : Upd f S G) (hg : Upd g S' G') :
    Upd (fun s => g (f s)) (fun a => S a ∨ S' a) (fun a => G a ∨ G' a) := by
  intro s
  obtain ⟨⟨f1, f2, f3⟩, fs, fg⟩ := hf s
  obtain ⟨⟨g1, g2, g3⟩, gs, gg⟩ := hg (f s)
  refine ⟨⟨g1.trans f1, g2.trans f2, g3.trans f3⟩, fun a => ⟨fun h t => ?_, fun h => ?_⟩,
    fun a => ⟨fun h t => ?_, fun h => ?_⟩⟩
  · by_cases h' : S' a
    · exact (gs a).1 h' (f t)
    · rw [(gs a).2 h', ((hg (f t)).2.1 a).2 h']
      exact (fs a).1 (h.resolve_right h') t
  · rw [(gs a).2 (fun x => h (Or.inr x)), (fs a).2 (fun x => h (Or.inl x))]
  · by_cases h' : G' a
    · exact (gg a).1 h' (f t)
    · rw [(gg a).2 h', ((hg (f t)).2.2 a).2 h']
      exact (fg a).1 (h.resolve_right h') t
  · rw [(gg a).2 (fun x => h (Or.inr x)), (fg a).2 (fun x => h (Or.inl x))]

theorem Upd.congr {f : State → State} {S S' : BitVec 32 → Prop} {G G' : BitVec 64 → Prop}
    (hf : Upd f S G) (hS : ∀ a, S a ↔ S' a) (hG : ∀ a, G a ↔ G' a) : Upd f S' G' := by
  have e1 : S = S' := funext fun a => propext (hS a)
  have e2 : G = G' := funext fun a => propext (hG a)
  rw [← e1, ← e2]
  exact hf

theorem Upd.ite {f : State → State} {S : BitVec 32 → Prop} {G : BitVec 64 → Prop} (b : Bool)
    (hf : Upd f S G) :
    Upd (fun s => if b = true then f s else s) (fun a => b = true ∧ S a) (fun a => b = true ∧ G a) := by
  cases b
  · exact Upd.id.congr (by simp) (by simp)
  · exact hf.congr (by simp) (by simp)

theorem Upd.foldl {ι : Type} (f : ι → State → State) (S : ι → BitVec 32 → Prop)
    (G : ι → BitVec 64 → Prop) (l : List ι) (h : ∀ i, i ∈ l → Upd (f i) (S i) (G i)) :
    Upd (fun s => l.foldl (fun s i => f i s) s) (fun a => ∃ i, i ∈ l ∧ S i a)
      (fun a => ∃ i, i ∈ l ∧ G i a) := by
  induction l with
  | nil => exact Upd.id.congr (by simp) (by simp)
  | cons i l ih =>
    exact ((h i List.mem_cons_self).comp (ih fun j hj => h j (List.mem_cons_of_mem _ hj))).congr
      (by simp) (by simp)

/-! ### One access -/

/-- the bytes of a list of writes of one byte: the same value from each memory; no other byte
changes -/
theorem foldl_write8 {w : Nat} (addr : BitVec w) (l : List (BitVec 8 × Nat)) :
    ∀ (m : Mem w) (a : BitVec w),
      ((∃ b, b ∈ l ∧ addr + BitVec.ofNat w b.2 = a) → ∀ m' : Mem w,
        l.foldl (fun m b => m.write8 (addr + BitVec.ofNat w b.2) b.1) m a =
          l.foldl (fun m b => m.write8 (addr + BitVec.ofNat w b.2) b.1) m' a) ∧
      (¬ (∃ b, b ∈ l ∧ addr + BitVec.ofNat w b.2 = a) →
        l.foldl (fun m b => m.write8 (addr + BitVec.ofNat w b.2) b.1) m a = m a) := by
  induction l with
  | nil => exact fun m a => ⟨fun ⟨_, h, _⟩ => absurd h List.not_mem_nil, fun _ => rfl⟩
  | cons b l ih =>
    intro m a
    simp only [List.foldl_cons]
    refine ⟨fun h m' => ?_, fun h => ?_⟩
    · by_cases hl : ∃ b, b ∈ l ∧ addr + BitVec.ofNat w b.2 = a
      · exact (ih _ a).1 hl _
      · rw [(ih _ a).2 hl, (ih _ a).2 hl]
        obtain ⟨b', hb', ha⟩ := h
        rcases List.mem_cons.1 hb' with rfl | hb'
        · simp [Mem.write8, ha]
        · exact absurd ⟨b', hb', ha⟩ hl
    · rw [(ih _ a).2 fun ⟨b', hb', ha⟩ => h ⟨b', List.mem_cons_of_mem _ hb', ha⟩]
      have hne : ¬ a = addr + BitVec.ofNat w b.2 := fun e => h ⟨b, List.mem_cons_self, e.symm⟩
      simp [Mem.write8, hne]

theorem writeBytes_upd {w : Nat} (addr : BitVec w) (data : List (BitVec 8)) (m : Mem w)
    (a : BitVec w) :
    ((∃ i, i < data.length ∧ addr + BitVec.ofNat w i = a) →
      ∀ m' : Mem w, m.writeBytes addr data a = m'.writeBytes addr data a) ∧
    (¬ (∃ i, i < data.length ∧ addr + BitVec.ofNat w i = a) → m.writeBytes addr data a = m a) := by
  have e : (∃ b, b ∈ data.zipIdx ∧ addr + BitVec.ofNat w b.2 = a) ↔
      ∃ i, i < data.length ∧ addr + BitVec.ofNat w i = a := by
    constructor
    · rintro ⟨⟨x, i⟩, hb, ha⟩
      rw [List.mem_zipIdx_iff_getElem?] at hb
      exact ⟨i, (List.getElem?_eq_some_iff.1 hb).1, ha⟩
    · rintro ⟨i, hi, ha⟩
      exact ⟨(data[i], i), List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi), ha⟩
  rw [← e]
  exact foldl_write8 addr data.zipIdx m a

/-- the data of the access have the size of its range -/
def Sized (acc : Access) : Prop :=
  match acc.range with
  | Range.shared _ n => acc.data.length = n
  | Range.global _ n => acc.data.length = n

/-- byte `a` of shared memory is in the range of the access, and the access is a store -/
def StoresS (acc : Access) (a : BitVec 32) : Prop :=
  acc.kind = AccessKind.store ∧ acc.range.hasShared a

/-- byte `a` of global memory is in the range of the access, and the access is a store -/
def StoresG (acc : Access) (a : BitVec 64) : Prop :=
  acc.kind = AccessKind.store ∧ acc.range.hasGlobal a

theorem Upd.apply (acc : Access) (h : Sized acc) :
    Upd (fun s => s.apply acc) (StoresS acc) (StoresG acc) := by
  obtain ⟨kind, range, align, data⟩ := acc
  have hno : kind ≠ AccessKind.store → Upd (fun s => s)
      (StoresS ⟨kind, range, align, data⟩)
      (StoresG ⟨kind, range, align, data⟩) := fun hk =>
    Upd.id.congr (fun a => ⟨fun x => x.elim, fun x => hk x.1⟩)
      (fun a => ⟨fun x => x.elim, fun x => hk x.1⟩)
  cases kind
  case store =>
    cases range with
    | shared addr n =>
      have h : data.length = n := h
      subst h
      refine fun s => ⟨⟨rfl, rfl, rfl⟩, fun a => ?_, fun a => ⟨fun x => x.2.elim, fun _ => rfl⟩⟩
      have hu := writeBytes_upd addr data s.shared a
      exact ⟨fun x t => hu.1 x.2 _, fun x => hu.2 fun y => x ⟨rfl, y⟩⟩
    | global addr n =>
      have h : data.length = n := h
      subst h
      refine fun s => ⟨⟨rfl, rfl, rfl⟩, fun a => ⟨fun x => x.2.elim, fun _ => rfl⟩, fun a => ?_⟩
      have hu := writeBytes_upd addr data s.global a
      exact ⟨fun x t => hu.1 x.2 _, fun x => hu.2 fun y => x ⟨rfl, y⟩⟩
  all_goals exact hno (by decide)

theorem flatMap_length {α β : Type} (f : α → List β) (k : Nat) (hf : ∀ x, (f x).length = k)
    (l : List α) : (l.flatMap f).length = k * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, List.length_append, hf, ih, List.length_cons, Nat.mul_succ,
      Nat.add_comm]

theorem accesses_sized {arith : Arith} {K : Instr} {s : State} {lane : Fin 32} {acc : Access}
    (h : acc ∈ K.accesses arith s lane) : Sized acc := by
  have h32 : ∀ {n : Nat} (v : Vector Reg32 n) (g : Reg32 → BitVec 32),
      (v.toList.flatMap fun r => bytes32 (g r)).length = 4 * n := fun v g => by
    rw [flatMap_length _ 4 (fun _ => rfl), Vector.length_toList]
  have h16 : ∀ {n : Nat} (v : Vector Reg16 n) (g : Reg16 → BitVec 16),
      (v.toList.flatMap fun r => bytes16 (g r)).length = 2 * n := fun v g => by
    rw [flatMap_length _ 2 (fun _ => rfl), Vector.length_toList]
  cases K <;>
    simp only [Instr.accesses, ldmatrixAccesses, List.mem_cons, List.not_mem_nil,
      List.mem_flatMap, List.mem_map, or_false] at h
  all_goals first
    | exact h.elim
    | (subst h
       first
         | exact h32 _ _
         | exact h16 _ _
         | (simp [Sized, State.load, State.read, Mem.readBytes, Access.store, bytes32]; done))
    | (rcases h with rfl | rfl <;>
        simp [Sized, State.load, State.read, Mem.readBytes, Access.store, bytes32, copySource,
          AsyncCopy.issue] <;> done)
    | (obtain ⟨c, _, rfl⟩ := h
       simp [Sized, AsyncCopy.complete, Access.store]
       done)
    | (obtain ⟨_, _, _, _, rfl⟩ := h
       simp [Sized, State.load, State.read, Mem.readBytes]
       done)

/-! ### The stores of a step -/

/-- byte `a` of shared memory is in a store access of the lane -/
def WrS (arith : Arith) (K : Instr) (s : State) (l : Fin 32) (a : BitVec 32) : Prop :=
  ∃ acc, acc ∈ K.accesses arith s l ∧ StoresS acc a

/-- byte `a` of global memory is in a store access of the lane -/
def WrG (arith : Arith) (K : Instr) (s : State) (l : Fin 32) (a : BitVec 64) : Prop :=
  ∃ acc, acc ∈ K.accesses arith s l ∧ StoresG acc a

/-- the stores of the step of `s0` on the state `s` (`stepStores` is `applyStores` with `s0 = s`) -/
def applyStores (arith : Arith) (L : Fin 32 → Bool) (K : Instr) (s0 s : State) : State :=
  (List.finRange 32).foldl
    (fun s lane => if L lane then (K.accesses arith s0 lane).foldl State.apply s else s) s

theorem applyStores_upd (arith : Arith) (L : Fin 32 → Bool) (K : Instr) (s0 : State) :
    Upd (applyStores arith L K s0) (fun a => ∃ l, L l = true ∧ WrS arith K s0 l a)
      (fun a => ∃ l, L l = true ∧ WrG arith K s0 l a) := by
  have h := Upd.foldl
    (fun lane s => if L lane = true then (K.accesses arith s0 lane).foldl State.apply s else s)
    (fun lane a => L lane = true ∧ ∃ acc, acc ∈ K.accesses arith s0 lane ∧ StoresS acc a)
    (fun lane a => L lane = true ∧ ∃ acc, acc ∈ K.accesses arith s0 lane ∧ StoresG acc a)
    (List.finRange 32) fun lane _ => Upd.ite (L lane)
      (Upd.foldl (fun acc s => s.apply acc) StoresS StoresG
        (K.accesses arith s0 lane) fun acc hacc => Upd.apply acc (accesses_sized hacc))
  exact h.congr (fun a => by simp [WrS, List.mem_finRange])
    (fun a => by simp [WrG, List.mem_finRange])

/-- the stores of a step depend on the first state only through the accesses of the active lanes -/
theorem applyStores_congr {arith : Arith} {L : Fin 32 → Bool} {K : Instr} {s t : State}
    (h : ∀ l, L l = true → K.accesses arith s l = K.accesses arith t l) :
    applyStores arith L K s = applyStores arith L K t := by
  funext x
  unfold applyStores
  congr 1
  funext y lane
  cases hl : L lane
  · rfl
  · simp only [h lane hl]

/-- the memory after the stores of a step depends on the second state only through its memory -/
theorem applyStores_mem (arith : Arith) (L : Fin 32 → Bool) (K : Instr) (s0 : State) {s t : State}
    (hs : s.shared = t.shared) (hg : s.global = t.global) :
    (applyStores arith L K s0 s).shared = (applyStores arith L K s0 t).shared ∧
    (applyStores arith L K s0 s).global = (applyStores arith L K s0 t).global := by
  obtain ⟨_, us, ug⟩ := applyStores_upd arith L K s0 s
  obtain ⟨_, us', ug'⟩ := applyStores_upd arith L K s0 t
  refine ⟨funext fun a => ?_, funext fun a => ?_⟩
  · exact Classical.byCases (fun h => (us a).1 h t)
      (fun h => by rw [(us a).2 h, (us' a).2 h, hs])
  · exact Classical.byCases (fun h => (ug a).1 h t)
      (fun h => by rw [(ug a).2 h, (ug' a).2 h, hg])

/-- the stores of a step change only the memory -/
theorem stepStores_rest (arith : Arith) (L : Fin 32 → Bool) (K : Instr) (s : State) :
    SameRest (stepStores arith L K s) s :=
  (applyStores_upd arith L K s s).1

end Model
