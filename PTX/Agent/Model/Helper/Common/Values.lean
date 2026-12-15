import Agent.Model.Helper.Lanes.Steps

namespace Model

def ByteAt {w : Nat} (base a : BitVec w) (data : List (BitVec 8)) : BitVec 8 :=
  data.getD (a - base).toNat 0

theorem write_at {w : Nat} (m : Mem w) (base a : BitVec w) (data : List (BitVec 8))
    (hl : data.length ≤ 2 ^ w) (h : ∃ i, i < data.length ∧ base + BitVec.ofNat w i = a) :
    m.writeBytes base data a = ByteAt base a data := by
  have eq : ∀ b ∈ data.zipIdx, base + BitVec.ofNat w b.2 = a → b.1 = ByteAt base a data := by
    rintro ⟨x, i⟩ hi rfl
    have hi' := List.mem_zipIdx_iff_getElem?.1 hi
    have lt := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hi').1 hl
    unfold ByteAt
    have e : base + BitVec.ofNat w i - base = BitVec.ofNat w i := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, List.getD, hi']
    rfl
  have aux (l : List (BitVec 8 × Nat)) (hl' : ∀ b ∈ l, b ∈ data.zipIdx) (m : Mem w)
      (ha : (∃ b ∈ l, base + BitVec.ofNat w b.2 = a) ∨ m a = ByteAt base a data) :
      l.foldl (fun m b => m.write8 (base + BitVec.ofNat w b.2) b.1) m a = ByteAt base a data := by
    induction l generalizing m with
    | nil => simpa using ha
    | cons b l ih =>
      apply ih (fun x hx => hl' x (List.mem_cons_of_mem _ hx))
      by_cases e : base + BitVec.ofNat w b.2 = a
      · exact Or.inr (by simp [Mem.write8, e, eq b (hl' _ List.mem_cons_self) e])
      · rcases ha with ⟨x, hx, hxa⟩ | hm
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact absurd hxa e
          · exact Or.inl ⟨x, hx, hxa⟩
        · exact Or.inr (by simp [Mem.write8, Ne.symm e, hm])
  obtain ⟨i, hi, ha⟩ := h
  exact aux _ (fun _ h => h) m (Or.inl ⟨(data[i], i),
    List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi), ha⟩)

theorem access_shape {arith : Arith} {K : Instr} {s : State} {lane : Fin 32} {acc : Access}
    (h : acc ∈ K.accesses arith s lane) :
    0 < acc.align ∧ (acc.kind = .store → (match acc.range with
      | .shared _ n | .global _ n => n ≤ 16)) ∧
      (acc.write = false → acc.data = s.read acc.range) := by
  cases K <;> simp only [Instr.accesses, ldmatrixAccesses, List.mem_cons, List.not_mem_nil,
      List.mem_flatMap, List.mem_map, or_false] at h
  all_goals first
    | exact h.elim
    | (subst h; simp [State.load, Access.store, Access.write])
    | (rcases h with rfl | rfl <;> simp [State.load, Access.store, Access.write, copySource, AsyncCopy.issue, State.read])
    | (obtain ⟨c, _, rfl⟩ := h; simp [AsyncCopy.complete, Access.store, Access.write]; done)
    | (obtain ⟨_, _, _, _, rfl⟩ := h; simp [State.load, Access.write])

def LastStore (P : Access → Prop) (xs : List Access) (i : Nat) (u : Access) : Prop :=
  xs[i]? = some u ∧ P u ∧ ∀ j v, i < j → xs[j]? = some v → ¬ P v

theorem last_exists {P : Access → Prop} {xs : List Access} (h : ∃ u ∈ xs, P u) :
    ∃ i u, LastStore P xs i u := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases he : ∃ u ∈ xs, P u
    · obtain ⟨i, u, hi, hp, hm⟩ := ih he
      refine ⟨i+1, u, hi, hp, ?_⟩
      rintro (_|j) v hj hv
      · omega
      · exact hm j v (by omega) hv
    · obtain ⟨u, hu, hp⟩ := h
      rcases List.mem_cons.mp hu with rfl | hu
      · refine ⟨0, u, rfl, hp, ?_⟩
        rintro (_|j) v hj hv hP
        · omega
        · exact he ⟨v, List.mem_of_getElem? (show xs[j]? = some v from hv),hP⟩
      · exact absurd ⟨u, hu, hp⟩ he

theorem fold_last (P : Access → Prop) (get : State → BitVec 8) (val : Access → BitVec 8)
    {xs : List Access} {i : Nat} {u : Access} (last : LastStore P xs i u)
    (spec : ∀ v ∈ xs, ∀ s : State, (P v → get (s.apply v) = val v) ∧
      (¬ P v → get (s.apply v) = get s)) (s : State) :
    get (xs.foldl State.apply s) = val u := by
  induction xs generalizing i s with
  | nil => simp [LastStore] at last
  | cons v xs ih =>
    obtain ⟨hi, hp, hm⟩ := last
    have hs := fun x hx => spec x (List.mem_cons_of_mem v (l := xs) hx)
    cases i with
    | succ i =>
      exact ih ⟨hi, hp, fun j x hj hx => hm (j+1) x (by omega) hx⟩ hs (s.apply v)
    | zero =>
      cases Option.some.inj hi
      have no : ∀ x ∈ xs, ¬ P x := by
        intro x hx
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
        exact hm (j+1) x (by omega) hj
      have start := (spec _ List.mem_cons_self s).1 hp
      rw [List.foldl_cons]
      generalize s.apply _ = t at start ⊢
      clear hm hi ih spec
      induction xs generalizing t with
      | nil => exact start
      | cons x xs ih =>
        exact ih (fun a h => hs a (List.mem_cons_of_mem _ h))
          (fun a h => no a (List.mem_cons_of_mem _ h)) _
          (((hs _ List.mem_cons_self _).2 (no _ List.mem_cons_self)).trans start)

theorem single_mem (arith : Arith) (instr : Instr) (s : State) (x : Fin 32)
    (hg : goL instr (s.warp x) = true) :
    let t := (instr.core.accesses arith s x).foldl State.apply s
    (S1 arith x instr s).shared = t.shared ∧ (S1 arith x instr s).global = t.global := by
  rw [S1_go arith instr x s hg]
  have hpl := core_plain instr
  generalize instr.core = K at *
  by_cases ht : isAtom K = false
  · have h := stepActive_mem arith (fun y => decide (y = x)) K hpl ht s
    unfold applyStores at h
    rw [foldl_single (fun l m => (K.accesses arith s l).foldl State.apply m)] at h
    exact h
  · cases K <;> first | exact absurd rfl ht | skip
    simp only [S1, stepActive, atomAddWarp]
    rw [foldl_single]
    exact ⟨rfl, rfl⟩

def valS (a : BitVec 32) (r : Range) (d : List (BitVec 8)) : BitVec 8 :=
  match r with
  | .shared base _ => ByteAt base a d
  | _ => 0

theorem single_shared {arith : Arith} {instr : Instr} {s : State} {x : Fin 32}
    (hg : goL instr (s.warp x) = true) {a : BitVec 32} {i : Nat} {u : Access}
    (last : LastStore (fun v => StoresS v a) (instr.core.accesses arith s x) i u) :
    (S1 arith x instr s).shared a = valS a u.range u.data := by
  rw [(single_mem arith instr s x hg).1]
  refine fold_last _ (fun t => t.shared a) (fun v => valS a v.range v.data) last ?_ s
  intro v hv t
  have sz := accesses_sized hv
  refine ⟨?_, ((Upd.apply v sz t).2.1 a).2⟩
  rintro ⟨hk, ha⟩
  have small := (access_shape hv).2.1 hk
  unfold Sized at sz
  cases v with
  | mk kind r al data =>
    simp only at hk
    subst kind
    cases r <;> first
      | exact ha.elim
      | (simp only [Range.hasShared] at ha
         simp only at sz small
         rw [← sz] at small ha
         exact write_at _ _ _ data (Nat.le_trans small (by decide)) ha)

def valG (a : BitVec 64) (r : Range) (d : List (BitVec 8)) : BitVec 8 :=
  match r with
  | .global base _ => ByteAt base a d
  | _ => 0

theorem single_global {arith : Arith} {instr : Instr} {s : State} {x : Fin 32}
    (hg : goL instr (s.warp x) = true) {a : BitVec 64} {i : Nat} {u : Access}
    (last : LastStore (fun v => StoresG v a) (instr.core.accesses arith s x) i u) :
    (S1 arith x instr s).global a = valG a u.range u.data := by
  rw [(single_mem arith instr s x hg).2]
  refine fold_last _ (fun t => t.global a) (fun v => valG a v.range v.data) last ?_ s
  intro v hv t
  have sz := accesses_sized hv
  refine ⟨?_, ((Upd.apply v sz t).2.2 a).2⟩
  rintro ⟨hk, ha⟩
  have small := (access_shape hv).2.1 hk
  unfold Sized at sz
  cases v with
  | mk kind r al data =>
    simp only at hk
    subst kind
    cases r <;> first
      | exact ha.elim
      | (simp only [Range.hasGlobal] at ha
         simp only at sz small
         rw [← sz] at small ha
         exact write_at _ _ _ data (Nat.le_trans small (by decide)) ha)

end Model
