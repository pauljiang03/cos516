import Agent.Model.Helper.Lanes.Basic

/-! The frame of one step (`core_step`): the result of `stepActive` depends on memory only through the
bytes that the active lanes read, and it changes memory only in their store accesses.
`writesAgree`, `readsAgree`. -/

namespace Model

/-! ### Reads -/

theorem read_congr {s t : State} {r : Range} (hS : ∀ a, r.hasShared a → s.shared a = t.shared a)
    (hG : ∀ a, r.hasGlobal a → s.global a = t.global a) : s.read r = t.read r := by
  cases r with
  | shared addr n =>
    exact List.map_congr_left fun i hi => hS _ ⟨i, List.mem_range.1 hi, rfl⟩
  | global addr n =>
    exact List.map_congr_left fun i hi => hG _ ⟨i, List.mem_range.1 hi, rfl⟩

/-- the accesses of a lane are the same in two states that agree on the registers and copies of the
lane and on the bytes that the lane reads -/
theorem accesses_congr (arith : Arith) (K : Instr) (l : Fin 32) (s t : State)
    (hw : s.warp l = t.warp l) (ha : s.async l = t.async l)
    (hc : K.collective = true → s.warp = t.warp)
    (hrs : ∀ a, RdS arith K s l a → s.shared a = t.shared a)
    (hrg : ∀ a, RdG arith K s l a → s.global a = t.global a) :
    K.accesses arith s l = K.accesses arith t l := by
  have hread : ∀ acc, acc ∈ K.accesses arith s l → acc.write = false →
      s.read acc.range = t.read acc.range := fun acc hm hwr =>
    read_congr (fun a h => hrs a ⟨acc, hm, hwr, h⟩) (fun a h => hrg a ⟨acc, hm, hwr, h⟩)
  have hload : ∀ r al, s.load r al ∈ K.accesses arith s l → s.load r al = t.load r al :=
    fun r al hm => by
      have e : s.read r = t.read r := hread _ hm rfl
      simp only [State.load, e]
  cases K
  case ldmatrix_sync_aligned_m8n8_x4_shared_b16 dst addr =>
    simp only [Instr.accesses, ldmatrixAccesses, ← hc rfl, List.flatMap_def] at hload ⊢
    exact congrArg List.flatten (List.map_congr_left fun k hk => List.map_congr_left fun i hi =>
      hload _ _ (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨k, hk, rfl⟩, List.mem_map.2 ⟨i, hi, rfl⟩⟩))
  case ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 dst addr =>
    simp only [Instr.accesses, ldmatrixAccesses, ← hc rfl, List.flatMap_def] at hload ⊢
    exact congrArg List.flatten (List.map_congr_left fun k hk => List.map_congr_left fun i hi =>
      hload _ _ (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨k, hk, rfl⟩, List.mem_map.2 ⟨i, hi, rfl⟩⟩))
  case atom_global_gpu_acq_rel_add_noftz_f16x2 dst addr src =>
    have e0 : s.global.readBytes (addr.read (s.warp l).r64) 4 =
        t.global.readBytes (addr.read (s.warp l).r64) 4 :=
      hread (s.load (Range.global (addr.read (s.warp l).r64) 4) 4) List.mem_cons_self rfl
    simp only [Instr.accesses, State.load, State.read, Mem.read32, e0, ← hw]
  case cp_async_cg_shared_global dst src srcSize =>
    have e : copySource src srcSize s l = copySource src srcSize t l := by
      have e := hread (copySource src srcSize s l) List.mem_cons_self rfl
      simp only [copySource] at e ⊢
      rw [e, hw]
    simp only [Instr.accesses, startCopy, e, hw]
  all_goals first
    | rfl
    | (simp only [Instr.accesses, ha, hw]; done)
    | (simp only [Instr.accesses] at hload ⊢
       rw [hload _ _ List.mem_cons_self, hw])

/-! ### The atomic add (the lanes run in lane order) -/

/-- the step of one lane in `atomAddWarp` -/
def atomStep (arith : Arith) (active : Fin 32 → Bool) (dst : Reg32) (addr : Addr 64) (src : Src32)
    (before : WarpState) (acc : WarpState × GlobalMem) (lane : Fin 32) : WarpState × GlobalMem :=
  if active lane then
    let a := addr.read (before lane).r64
    let old := acc.2.read32 a
    (fun l => if l = lane then (acc.1 l).set32 dst old else acc.1 l,
      acc.2.writeBytes a (bytes32 (arith.addF16x2 old (src.read (before lane).r32))))
  else acc

/-- the atomic add on two states that agree on the registers of the active lanes and on the
bytes `U` (all bytes of the active lanes): the same registers and the same bytes of `U` after it;
a byte that is in no range of an active lane of the list does not change -/
theorem atom_fold (arith : Arith) (L : Fin 32 → Bool) (dst : Reg32) (addr : Addr 64) (src : Src32)
    (before before' : WarpState) (hb : ∀ lane, L lane = true → before lane = before' lane)
    (U : BitVec 64 → Prop)
    (hU : ∀ lane, L lane = true → ∀ x, (Range.global (addr.read (before lane).r64) 4).hasGlobal x →
      U x)
    (l : List (Fin 32)) :
    ∀ (acc acc' : WarpState × GlobalMem), (∀ lane, L lane = true → acc.1 lane = acc'.1 lane) →
      (∀ x, U x → acc.2 x = acc'.2 x) →
      (∀ lane, L lane = true → (l.foldl (atomStep arith L dst addr src before) acc).1 lane =
        (l.foldl (atomStep arith L dst addr src before') acc').1 lane) ∧
      (∀ x, U x → (l.foldl (atomStep arith L dst addr src before) acc).2 x =
        (l.foldl (atomStep arith L dst addr src before') acc').2 x) ∧
      (∀ x, (¬ ∃ lane, lane ∈ l ∧ L lane = true ∧
          (Range.global (addr.read (before lane).r64) 4).hasGlobal x) →
        (l.foldl (atomStep arith L dst addr src before) acc).2 x = acc.2 x ∧
        (l.foldl (atomStep arith L dst addr src before') acc').2 x = acc'.2 x) := by
  induction l with
  | nil => exact fun acc acc' h1 h2 => ⟨h1, h2, fun _ _ => ⟨rfl, rfl⟩⟩
  | cons lane l ih =>
    intro acc acc' h1 h2
    rw [List.foldl_cons, List.foldl_cons]
    cases hl : L lane
    · have e : ∀ b acc, atomStep arith L dst addr src b acc lane = acc := by
        intro b acc; simp [atomStep, hl]
      rw [e, e]
      obtain ⟨i1, i2, i3⟩ := ih acc acc' h1 h2
      exact ⟨i1, i2, fun x hx => i3 x fun ⟨y, hy, h⟩ => hx ⟨y, List.mem_cons_of_mem _ hy, h⟩⟩
    · have e : ∀ (b : WarpState) (acc : WarpState × GlobalMem),
          atomStep arith L dst addr src b acc lane =
          (fun l => if l = lane then (acc.1 l).set32 dst (acc.2.read32 (addr.read (b lane).r64))
              else acc.1 l,
            acc.2.writeBytes (addr.read (b lane).r64)
              (bytes32 (arith.addF16x2 (acc.2.read32 (addr.read (b lane).r64))
                (src.read (b lane).r32)))) := by
        intro b acc; simp [atomStep, hl]
      have hold : acc.2.read32 (addr.read (before lane).r64) =
          acc'.2.read32 (addr.read (before lane).r64) :=
        congrArg (fun d => word32 d 0) (List.map_congr_left fun i hi =>
          h2 _ (hU lane hl _ ⟨i, List.mem_range.1 hi, rfl⟩))
      have hwr := fun m x => writeBytes_upd (addr.read (before lane).r64)
        (bytes32 (arith.addF16x2 (acc.2.read32 (addr.read (before lane).r64))
          (src.read (before lane).r32))) m x
      have e' : atomStep arith L dst addr src before' acc' lane =
          (fun l => if l = lane then (acc'.1 l).set32 dst (acc.2.read32 (addr.read (before lane).r64))
              else acc'.1 l,
            acc'.2.writeBytes (addr.read (before lane).r64)
              (bytes32 (arith.addF16x2 (acc.2.read32 (addr.read (before lane).r64))
                (src.read (before lane).r32)))) := by
        rw [e, ← hb lane hl, ← hold]
      obtain ⟨i1, i2, i3⟩ := ih (atomStep arith L dst addr src before acc lane)
        (atomStep arith L dst addr src before' acc' lane)
        (fun y hy => by
          rw [e, e']
          show (if y = lane then _ else _) = (if y = lane then _ else _)
          rw [h1 y hy])
        (fun x hx => by
          rw [e, e']
          by_cases hr : ∃ i, i < 4 ∧ addr.read (before lane).r64 + BitVec.ofNat 64 i = x
          · exact (hwr acc.2 x).1 hr acc'.2
          · show Mem.writeBytes _ _ _ x = Mem.writeBytes _ _ _ x
            rw [(hwr acc.2 x).2 hr, (hwr acc'.2 x).2 hr]
            exact h2 x hx)
      refine ⟨i1, i2, fun x hx => ?_⟩
      obtain ⟨j1, j2⟩ := i3 x fun ⟨y, hy, h⟩ => hx ⟨y, List.mem_cons_of_mem _ hy, h⟩
      have hr : ¬ ∃ i, i < 4 ∧ addr.read (before lane).r64 + BitVec.ofNat 64 i = x :=
        fun h => hx ⟨lane, List.mem_cons_self, hl, h⟩
      have k1 : (atomStep arith L dst addr src before acc lane).2 x = acc.2 x := by
        rw [e]
        exact (hwr acc.2 x).2 hr
      have k2 : (atomStep arith L dst addr src before' acc' lane).2 x = acc'.2 x := by
        rw [e']
        exact (hwr acc'.2 x).2 hr
      exact ⟨j1.trans k1, j2.trans k2⟩

/-! ### One step of an instruction without guards -/

/-- true for the atomic add -/
def isAtom (K : Instr) : Bool :=
  match K with
  | Instr.atom_global_gpu_acq_rel_add_noftz_f16x2 _ _ _ => true
  | _ => false

/-- a list of accesses without a store does not change the state -/
theorem foldl_apply_noop (l : List Access) (h : ∀ acc, acc ∈ l → acc.kind ≠ AccessKind.store)
    (s : State) : l.foldl State.apply s = s := by
  induction l generalizing s with
  | nil => rfl
  | cons acc l ih =>
    have e : s.apply acc = s := by
      have hk := h acc List.mem_cons_self
      unfold State.apply
      split <;> first | rfl | exact absurd (by assumption) hk
    rw [List.foldl_cons, e]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) s

/-- the memory after a step is the memory after the stores of the step (not for the atomic add) -/
theorem stepActive_mem (arith : Arith) (L : Fin 32 → Bool) (K : Instr) (hK : plain K = true)
    (hat : isAtom K = false) (s : State) :
    (stepActive arith L K s).shared = (applyStores arith L K s s).shared ∧
    (stepActive arith L K s).global = (applyStores arith L K s s).global := by
  have hno : (∀ lane acc, acc ∈ K.accesses arith s lane → acc.kind ≠ AccessKind.store) →
      applyStores arith L K s s = s := fun h => by
    unfold applyStores
    refine foldl_inv (fun x => x = s) _ _ (fun x lane hx => ?_) s rfl
    rw [hx]
    split
    · exact foldl_apply_noop _ (h lane) s
    · rfl
  cases K <;> first
    | exact ⟨rfl, rfl⟩
    | exact Bool.noConfusion hK
    | exact Bool.noConfusion hat
    | (rw [hno fun lane acc h => by
          simp only [Instr.accesses, ldmatrixAccesses, List.mem_cons,
            List.not_mem_nil, List.mem_flatMap, List.mem_map, or_false] at h <;>
          first
            | (subst h; exact fun x => AccessKind.noConfusion x)
            | (rcases h with rfl | rfl <;> exact fun x => AccessKind.noConfusion x)
            | (obtain ⟨_, _, _, _, rfl⟩ := h; exact fun x => AccessKind.noConfusion x)]
       exact ⟨rfl, rfl⟩)

/-- the registers and the copies of an active lane after a step depend only on the registers and
the copies of the lane, the parameters and the accesses of the lane (not for the atomic add) -/
theorem core_regs (arith : Arith) (L : Fin 32 → Bool) (K : Instr) (hK : plain K = true)
    (hat : isAtom K = false) (s t : State) (l : Fin 32) (hl : L l = true)
    (hwl : s.warp l = t.warp l) (hal : s.async l = t.async l)
    (hc : K.collective = true → s.warp = t.warp) (hp : s.params = t.params)
    (hacc : K.accesses arith s l = K.accesses arith t l) :
    (stepActive arith L K s).warp l = (stepActive arith L K t).warp l ∧
    (stepActive arith L K s).async l = (stepActive arith L K t).async l := by
  have hld : K.loaded arith s l = K.loaded arith t l := by
    unfold Instr.loaded
    rw [hacc]
  cases K <;> first
    | exact Bool.noConfusion hK
    | exact Bool.noConfusion hat
    | (have hwp := hc rfl
       simp only [stepActive, onActive, hl, ite_true, hwp, hal, stepLdmatrix, hld, and_self]
       done)
    | (have e := (List.cons.inj hacc).1
       simp only [stepActive, onActive, hl, ite_true, hwl, hal, startCopy, e, and_self]
       done)
    | (simp only [stepActive, onActive, hl, ite_true, hwl, hal, hp, hld, and_self,
        (stepStores_rest arith L _ s).1, (stepStores_rest arith L _ t).1,
        (stepStores_rest arith L _ s).2.1, (stepStores_rest arith L _ t).2.1]
       done)

/-- the frame of one step for two states `s` and `t` that agree on the registers and copies of the
active lanes, on the parameters, and on the bytes that the active lanes read -/
theorem core_step (arith : Arith) (L : Fin 32 → Bool) (K : Instr) (hK : plain K = true)
    (s t : State) (hw : ∀ l, L l = true → s.warp l = t.warp l ∧ s.async l = t.async l)
    (hc : K.collective = true → s.warp = t.warp) (hp : s.params = t.params)
    (hrs : ∀ l, L l = true → ∀ a, RdS arith K s l a → s.shared a = t.shared a)
    (hrg : ∀ l, L l = true → ∀ a, RdG arith K s l a → s.global a = t.global a) :
    (∀ l, L l = true → (stepActive arith L K s).warp l = (stepActive arith L K t).warp l ∧
      (stepActive arith L K s).async l = (stepActive arith L K t).async l) ∧
    (∀ a, ((∃ l, L l = true ∧ WrS arith K s l a) →
        (stepActive arith L K s).shared a = (stepActive arith L K t).shared a) ∧
      (¬ (∃ l, L l = true ∧ WrS arith K s l a) →
        (stepActive arith L K s).shared a = s.shared a ∧
        (stepActive arith L K t).shared a = t.shared a)) ∧
    (∀ a, ((∃ l, L l = true ∧ WrG arith K s l a) →
        (stepActive arith L K s).global a = (stepActive arith L K t).global a) ∧
      (¬ (∃ l, L l = true ∧ WrG arith K s l a) →
        (stepActive arith L K s).global a = s.global a ∧
        (stepActive arith L K t).global a = t.global a)) := by
  have hacc : ∀ l, L l = true → K.accesses arith s l = K.accesses arith t l := fun l hl =>
    accesses_congr arith K l s t (hw l hl).1 (hw l hl).2 hc (hrs l hl) (hrg l hl)
  cases hat : isAtom K
  · -- the memory
    have hst : applyStores arith L K t = applyStores arith L K s :=
      applyStores_congr fun l hl => (hacc l hl).symm
    obtain ⟨ms, mg⟩ := stepActive_mem arith L K hK hat s
    obtain ⟨ms', mg'⟩ := stepActive_mem arith L K hK hat t
    rw [hst] at ms' mg'
    obtain ⟨_, us, ug⟩ := applyStores_upd arith L K s s
    obtain ⟨_, us', ug'⟩ := applyStores_upd arith L K s t
    refine ⟨fun l hl => ?_, fun a => ?_, fun a => ?_⟩
    · exact core_regs arith L K hK hat s t l hl (hw l hl).1 (hw l hl).2 hc hp (hacc l hl)
    · rw [ms, ms']
      exact ⟨fun h => (us a).1 h t, fun h => ⟨(us a).2 h, (us' a).2 h⟩⟩
    · rw [mg, mg']
      exact ⟨fun h => (ug a).1 h t, fun h => ⟨(ug a).2 h, (ug' a).2 h⟩⟩
  · cases K <;> first | exact Bool.noConfusion hat | skip
    case atom_global_gpu_acq_rel_add_noftz_f16x2 dst addr src =>
      have hG : ∀ l a, WrG arith (Instr.atom_global_gpu_acq_rel_add_noftz_f16x2 dst addr src) s l a ↔
          (Range.global (addr.read (s.warp l).r64) 4).hasGlobal a := by
        intro l a
        constructor
        · rintro ⟨acc, hm, hk, hr⟩
          rcases List.mem_cons.1 hm with rfl | hm
          · cases hk
          · cases List.mem_singleton.1 hm
            exact hr
        · exact fun h => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, h⟩
      obtain ⟨f1, f2, f3⟩ := atom_fold arith L dst addr src s.warp t.warp (fun l hl => (hw l hl).1)
        (fun a => ∃ l, L l = true ∧ (Range.global (addr.read (s.warp l).r64) 4).hasGlobal a)
        (fun l hl x hx => ⟨l, hl, hx⟩) (List.finRange 32) (s.warp, s.global) (t.warp, t.global)
        (fun l hl => (hw l hl).1)
        (fun x ⟨l, hl, hx⟩ => hrg l hl x ⟨_, List.mem_cons_self, rfl, hx⟩)
      refine ⟨fun l hl => ⟨f1 l hl, (hw l hl).2⟩,
        fun a => ⟨fun ⟨l, _, acc, hm, hk, hr⟩ => ?_, fun _ => ⟨rfl, rfl⟩⟩,
        fun a => ⟨fun ⟨l, hl, h⟩ => f2 a ⟨l, hl, (hG l a).1 h⟩,
          fun h => f3 a fun ⟨l, _, hl, hx⟩ => h ⟨l, hl, (hG l a).2 hx⟩⟩⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · cases hk
      · cases List.mem_singleton.1 hm
        exact hr.elim

/-! ### One step of a warp on a state -/

/-- the three results of one warp step on two states with the same registers -/
theorem warpStep_rel (arith : Arith) (kernel : List Instr) (pc : Nat) (s t : State)
    (hw : s.warp = t.warp) :
    (warpStep arith kernel pc s = none ∧ warpStep arith kernel pc t = none) ∨
    (∃ p, warpStep arith kernel pc s = some (p, s) ∧ warpStep arith kernel pc t = some (p, t)) ∨
    (∃ instr, kernel[pc]? = some instr ∧
      warpStep arith kernel pc s = some ({ pc := pc + 1, status := Status.running },
        stepActive arith (instr.lanes s.warp fun _ => true) instr.core s) ∧
      warpStep arith kernel pc t = some ({ pc := pc + 1, status := Status.running },
        stepActive arith (instr.lanes s.warp fun _ => true) instr.core t)) := by
  cases hk : kernel[pc]? with
  | none => exact Or.inl ⟨by simp only [warpStep, hk], by simp only [warpStep, hk]⟩
  | some instr =>
    cases hc : instr.control s.warp with
    | none =>
      have hc' : instr.control t.warp = none := hw ▸ hc
      exact Or.inl ⟨by simp only [warpStep, hk, hc], by simp only [warpStep, hk, hc']⟩
    | some ctl =>
      have hc' : instr.control t.warp = some ctl := hw ▸ hc
      cases ctl with
      | next =>
        refine Or.inr (Or.inr ⟨instr, rfl, ?_, ?_⟩)
        · simp only [warpStep, hk, hc, step]
          rw [stepActive_unguard arith instr (fun _ => true) s]
        · simp only [warpStep, hk, hc', step]
          rw [stepActive_unguard arith instr (fun _ => true) t, hw]
      | jump target =>
        cases hf : findLabel kernel target with
        | none =>
          exact Or.inl ⟨by simp only [warpStep, hk, hc, hf, Option.map_none],
            by simp only [warpStep, hk, hc', hf, Option.map_none]⟩
        | some pc' =>
          exact Or.inr (Or.inl ⟨{ pc := pc', status := Status.running },
            by simp only [warpStep, hk, hc, hf, Option.map_some],
            by simp only [warpStep, hk, hc', hf, Option.map_some]⟩)
      | stop =>
        exact Or.inr (Or.inl ⟨{ pc := pc, status := Status.done },
          by simp only [warpStep, hk, hc], by simp only [warpStep, hk, hc']⟩)
      | sync =>
        exact Or.inr (Or.inl ⟨{ pc := pc, status := Status.waiting },
          by simp only [warpStep, hk, hc], by simp only [warpStep, hk, hc']⟩)

/-! ### `WritesAgree` and `ReadsAgree` -/

theorem writesAgree : WritesAgree := by
  intro arith kernel n w c c' h
  by_cases hst : (c.pos w).status = Status.running
  · rw [stepWarp_running arith kernel w c hst] at h
    rcases warpStep_rel arith kernel (c.pos w).pc (c.block.view w) (c.block.view w) rfl with
      ⟨h1, _⟩ | ⟨p, h1, _⟩ | ⟨instr, hk, h1, _⟩
    · rw [h1] at h
      cases h
    · rw [h1] at h
      cases h
      exact ⟨fun a ha => absurd rfl ha, fun a ha => absurd rfl ha⟩
    · rw [h1] at h
      cases h
      obtain ⟨_, hS, hG⟩ := core_step arith (instr.lanes (c.block.view w).warp fun _ => true)
        instr.core (core_plain instr) (c.block.view w) (c.block.view w) (fun _ _ => ⟨rfl, rfl⟩)
        (fun _ => rfl) rfl (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      refine ⟨fun a ha => ?_, fun a ha => ?_⟩
      · obtain ⟨lane, hl, acc, hacc, hkd, hr⟩ :=
          Classical.byContradiction fun hn => ha ((hS a).2 hn).1
        exact ⟨{ warp := w, lane := lane, access := acc, closed := false },
          (mem_warpEvents arith kernel w c _).2 ⟨hst, instr, hk, lane, hl, acc, hacc, rfl⟩, hkd, hr⟩
      · obtain ⟨lane, hl, acc, hacc, hkd, hr⟩ :=
          Classical.byContradiction fun hn => ha ((hG a).2 hn).1
        exact ⟨{ warp := w, lane := lane, access := acc, closed := false },
          (mem_warpEvents arith kernel w c _).2 ⟨hst, instr, hk, lane, hl, acc, hacc, rfl⟩, hkd, hr⟩
  · rw [stepWarp_not_running arith kernel w c hst] at h
    cases h
    exact ⟨fun a ha => absurd rfl ha, fun a ha => absurd rfl ha⟩

theorem readsAgree : ReadsAgree := by
  intro arith kernel n w c d hpos hwarp hasync hparams hread
  obtain ⟨⟨dw, da, ds, dg, dp⟩, dpos⟩ := d
  dsimp only at hpos hwarp hasync hparams hread
  subst hpos hwarp hasync hparams
  by_cases hst : (c.pos w).status = Status.running
  · rcases warpStep_rel arith kernel (c.pos w).pc (c.block.view w)
        (Block.view ⟨c.block.warp, c.block.async, ds, dg, c.block.params⟩ w) rfl with
      ⟨h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨instr, hk, h1, h2⟩
    · rw [stepWarp_running arith kernel w c hst,
        stepWarp_running arith kernel w ⟨⟨c.block.warp, c.block.async, ds, dg, c.block.params⟩, c.pos⟩ hst,
        h1, h2]
      trivial
    · -- jump, stop, sync: the state is unchanged
      rw [stepWarp_running arith kernel w c hst,
        stepWarp_running arith kernel w ⟨⟨c.block.warp, c.block.async, ds, dg, c.block.params⟩, c.pos⟩ hst,
        h1, h2]
      exact ⟨rfl, rfl, rfl, fun a => Or.inr ⟨rfl, rfl⟩, fun a => Or.inr ⟨rfl, rfl⟩⟩
    · rw [stepWarp_running arith kernel w c hst,
        stepWarp_running arith kernel w ⟨⟨c.block.warp, c.block.async, ds, dg, c.block.params⟩, c.pos⟩ hst,
        h1, h2]
      have hev : ∀ lane, instr.lanes (c.block.warp w) (fun _ => true) lane = true →
          ∀ acc, acc ∈ instr.core.accesses arith (c.block.view w) lane → acc.write = false →
            (∀ a, acc.range.hasShared a → c.block.shared a = ds a) ∧
            (∀ a, acc.range.hasGlobal a → c.block.global a = dg a) := fun lane hl acc hacc hwr =>
        hread _ ((mem_warpEvents arith kernel w c _).2 ⟨hst, instr, hk, lane, hl, acc, hacc, rfl⟩) hwr
      obtain ⟨hreg, hS, hG⟩ := core_step arith (instr.lanes (c.block.warp w) fun _ => true)
        instr.core (core_plain instr) (c.block.view w)
        (Block.view ⟨c.block.warp, c.block.async, ds, dg, c.block.params⟩ w)
        (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) rfl
        (fun l hl a ⟨acc, hacc, hwr, ha⟩ => (hev l hl acc hacc hwr).1 a ha)
        (fun l hl a ⟨acc, hacc, hwr, ha⟩ => (hev l hl acc hacc hwr).2 a ha)
      have hreg' : ∀ lane,
          (stepActive arith (instr.lanes (c.block.warp w) fun _ => true) instr.core
            (c.block.view w)).warp lane =
          (stepActive arith (instr.lanes (c.block.warp w) fun _ => true) instr.core
            (Block.view ⟨c.block.warp, c.block.async, ds, dg, c.block.params⟩ w)).warp lane ∧
          (stepActive arith (instr.lanes (c.block.warp w) fun _ => true) instr.core
            (c.block.view w)).async lane =
          (stepActive arith (instr.lanes (c.block.warp w) fun _ => true) instr.core
            (Block.view ⟨c.block.warp, c.block.async, ds, dg, c.block.params⟩ w)).async lane := by
        intro lane
        cases hl : instr.lanes (c.block.warp w) (fun _ => true) lane
        · obtain ⟨a1, a2⟩ := stepActive_inactive arith instr.core _ (c.block.view w) lane hl
          obtain ⟨b1, b2⟩ := stepActive_inactive arith instr.core _
            (Block.view ⟨c.block.warp, c.block.async, ds, dg, c.block.params⟩ w) lane hl
          exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
        · exact hreg lane hl
      refine ⟨rfl, ?_, ?_, fun a => ?_, fun a => ?_⟩
      · show (fun v => if v = w then _ else _) = (fun v => if v = w then _ else _)
        exact congrArg (fun x v => if v = w then x else c.block.warp v)
          (funext fun lane => (hreg' lane).1)
      · show (fun v => if v = w then _ else _) = (fun v => if v = w then _ else _)
        exact congrArg (fun x v => if v = w then x else c.block.async v)
          (funext fun lane => (hreg' lane).2)
      · exact Classical.byCases (fun h => Or.inl ((hS a).1 h)) (fun h => Or.inr ((hS a).2 h))
      · exact Classical.byCases (fun h => Or.inl ((hG a).1 h)) (fun h => Or.inr ((hG a).2 h))
  · rw [stepWarp_not_running arith kernel w c hst,
      stepWarp_not_running arith kernel w ⟨⟨c.block.warp, c.block.async, ds, dg, c.block.params⟩, c.pos⟩ hst]
    exact ⟨rfl, rfl, rfl, fun a => Or.inr ⟨rfl, rfl⟩, fun a => Or.inr ⟨rfl, rfl⟩⟩

end Model
