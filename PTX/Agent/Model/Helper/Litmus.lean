import Agent.Model.Helper.Common.Warp

/-! The five tests of the race rule on small kernels (grid of one block with one warp). -/

namespace Model

/-! ### Traces -/

/-- a property of the configuration and the log that each trace step keeps holds after each trace -/
theorem trace_inv {gx gy gz n : Nat} (arith : Arith) (kernel : List Instr)
    (I : GridConfig gx gy gz n → (BlockId gx gy gz → List (Event n)) → Prop)
    (hstep : ∀ c log k w b, I c log → stepWarp arith kernel w (c.view k) = some b →
      I (c.setBlock k b.release) (fun j =>
        if j = k then
          (if b.atBarrier then closeLog b (log k ++ warpEvents arith kernel w (c.view k))
           else log k ++ warpEvents arith kernel w (c.view k))
        else log j)) :
    ∀ sched c log c' log', I c log → traceGrid arith kernel sched c log = some (c', log') →
      I c' log' := by
  intro sched
  induction sched with
  | nil =>
    intro c log c' log' hI h
    cases h
    exact hI
  | cons kw rest ih =>
    intro c log c' log' hI h
    obtain ⟨k, w⟩ := kw
    simp only [traceGrid] at h
    cases hb : stepWarp arith kernel w (c.view k) with
    | none => rw [hb] at h; cases h
    | some b => rw [hb] at h; exact ih _ _ _ _ (hstep c log k w b hI hb) h

/-! ### Steps of the warp -/

theorem stepWarp_next {arith : Arith} {kernel : List Instr} {n : Nat} {w : Fin n} {c : Config n}
    {pc : Nat} {instr : Instr} (hpos : c.pos w = ⟨pc, Status.running⟩)
    (hk : kernel[pc]? = some instr) (hc : instr.control (c.block.view w).warp = some Control.next) :
    stepWarp arith kernel w c =
      some (c.setWarp w ⟨pc + 1, Status.running⟩ (step arith instr (c.block.view w))) := by
  rw [stepWarp_running arith kernel w c (by rw [hpos]), hpos]
  simp only [warpStep, hk, hc, Option.map_some]

/-- the events of a warp that runs -/
theorem events_at {arith : Arith} {kernel : List Instr} {n : Nat} {w : Fin n} {c : Config n}
    {pc : Nat} {instr : Instr} (hpos : c.pos w = ⟨pc, Status.running⟩)
    (hk : kernel[pc]? = some instr) (e : Event n) :
    e ∈ warpEvents arith kernel w c ↔
      ∃ lane, instr.lanes (c.block.view w).warp (fun _ => true) lane = true ∧
        ∃ acc, acc ∈ instr.core.accesses arith (c.block.view w) lane ∧
          e = { warp := w, lane := lane, access := acc, closed := false } := by
  rw [mem_warpEvents, hpos]
  constructor
  · rintro ⟨_, instr', hk', h⟩
    cases Option.some.inj (hk.symm.trans hk')
    exact h
  · exact fun h => ⟨rfl, instr, hk, h⟩

/-- a block with one warp is at the barrier if and only if the warp waits -/
theorem atBarrier_one (b : Config 1) (w : Fin 1) :
    b.atBarrier = decide ((b.pos w).status = Status.waiting) := by
  obtain rfl : w = 0 := Subsingleton.elim _ _
  cases h : (b.pos 0).status <;> simp [Config.atBarrier, List.finRange_succ, h]

/-- the fields of the next configuration of a trace after a step that does not stop at a barrier -/
theorem setWarp_fields (c : GridConfig 1 1 1 1) (k : BlockId 1 1 1) (w : Fin 1) (p : Pos)
    (s : State) (hp : p.status ≠ Status.waiting) :
    ((c.view k).setWarp w p s).atBarrier = false ∧
    (c.setBlock k ((c.view k).setWarp w p s).release).pos k w = p ∧
    (c.setBlock k ((c.view k).setWarp w p s).release).grid.warp k w = s.warp ∧
    (c.setBlock k ((c.view k).setWarp w p s).release).grid.async k w = s.async := by
  have hnb : ((c.view k).setWarp w p s).atBarrier = false := by
    rw [atBarrier_one _ w]
    simpa [Config.setWarp] using hp
  refine ⟨hnb, ?_⟩
  rw [release_not hnb]
  simp [GridConfig.setBlock, Grid.update, Config.setWarp, Block.update]

/-- a step from `ret`, or of a warp that is done: the warp stays there and the step has no event -/
theorem ret_step {arith : Arith} {kernel : List Instr} {c : GridConfig 1 1 1 1} {k : BlockId 1 1 1}
    {w : Fin 1} {b : Config 1} {pc : Nat} (hk : kernel[pc]? = some Instr.ret)
    (hpc : (c.pos k w).pc = pc) (hs : (c.pos k w).status ≠ Status.waiting)
    (hb : stepWarp arith kernel w (c.view k) = some b) :
    b.atBarrier = false ∧ ((c.setBlock k b.release).pos k w).pc = pc ∧
    ((c.setBlock k b.release).pos k w).status ≠ Status.waiting ∧
    ∀ f, f ∉ warpEvents arith kernel w (c.view k) := by
  by_cases hrun : (c.pos k w).status = Status.running
  · have hr : warpStep arith kernel ((c.view k).pos w).pc ((c.view k).block.view w) =
        some (⟨pc, Status.done⟩, (c.view k).block.view w) := by
      show warpStep arith kernel (c.pos k w).pc _ = _
      rw [hpc]
      simp only [warpStep, hk]
      rfl
    rw [stepWarp_running arith kernel w (c.view k) hrun, hr] at hb
    cases hb
    obtain ⟨h1, h2, _⟩ := setWarp_fields c k w ⟨pc, Status.done⟩ ((c.view k).block.view w)
      (by simp)
    refine ⟨h1, by rw [h2], by rw [h2]; simp, fun f hf => ?_⟩
    obtain ⟨_, instr, hk', lane, _, acc, hacc, _⟩ := (mem_warpEvents arith kernel w _ f).1 hf
    have hk'' : kernel[pc]? = some instr := by rw [← hpc]; exact hk'
    cases Option.some.inj (hk.symm.trans hk'')
    exact absurd hacc List.not_mem_nil
  · rw [stepWarp_not_running arith kernel w (c.view k) hrun] at hb
    cases hb
    have hnb : (c.view k).atBarrier = false := by
      rw [atBarrier_one _ w]
      exact decide_eq_false hs
    rw [release_not hnb]
    refine ⟨hnb, ?_, ?_, fun f hf => hrun ((mem_warpEvents arith kernel w _ f).1 hf).1⟩
    · simpa [GridConfig.setBlock, GridConfig.view] using hpc
    · simpa [GridConfig.setBlock, GridConfig.view] using hs

/-- a step to the next instruction: the fields of the next configuration of the trace -/
theorem next_step {arith : Arith} {kernel : List Instr} {c : GridConfig 1 1 1 1}
    {k : BlockId 1 1 1} {w : Fin 1} {b : Config 1} {pc : Nat} {instr : Instr}
    (hk : kernel[pc]? = some instr) (hpos : c.pos k w = ⟨pc, Status.running⟩)
    (hc : instr.control (c.grid.warp k w) = some Control.next)
    (hb : stepWarp arith kernel w (c.view k) = some b) :
    b.atBarrier = false ∧
    (c.setBlock k b.release).pos k w = ⟨pc + 1, Status.running⟩ ∧
    (c.setBlock k b.release).grid.warp k w = (step arith instr ((c.view k).block.view w)).warp ∧
    (c.setBlock k b.release).grid.async k w = (step arith instr ((c.view k).block.view w)).async := by
  rw [stepWarp_next (c := c.view k) hpos hk hc] at hb
  cases hb
  exact setWarp_fields c k w _ _ (by simp)

/-- a step to a barrier in a block with one warp: the barrier opens -/
theorem sync_step {arith : Arith} {kernel : List Instr} {c : GridConfig 1 1 1 1}
    {k : BlockId 1 1 1} {w : Fin 1} {b : Config 1} {pc : Nat} {instr : Instr}
    (hk : kernel[pc]? = some instr) (hpos : c.pos k w = ⟨pc, Status.running⟩)
    (hc : instr.control (c.grid.warp k w) = some Control.sync)
    (hb : stepWarp arith kernel w (c.view k) = some b) :
    b.atBarrier = true ∧ (b.pos w).status = Status.waiting ∧
    (c.setBlock k b.release).pos k w = ⟨pc + 1, Status.running⟩ ∧
    (c.setBlock k b.release).grid.async k w = c.grid.async k w := by
  have hr : warpStep arith kernel ((c.view k).pos w).pc ((c.view k).block.view w) =
      some (⟨pc, Status.waiting⟩, (c.view k).block.view w) := by
    show warpStep arith kernel (c.pos k w).pc _ = _
    rw [hpos]
    have hc' : instr.control ((c.view k).block.view w).warp = some Control.sync := hc
    simp only [warpStep, hk, hc']
  rw [stepWarp_running arith kernel w (c.view k) (by show (c.pos k w).status = _; rw [hpos]), hr] at hb
  cases hb
  have hab : ((c.view k).setWarp w ⟨pc, Status.waiting⟩ ((c.view k).block.view w)).atBarrier = true := by
    rw [atBarrier_one _ w]
    simp [Config.setWarp]
  refine ⟨hab, by simp [Config.setWarp], ?_, ?_⟩
  · unfold Config.release
    simp only [hab, ↓reduceIte]
    simp [GridConfig.setBlock, Config.setWarp]
  · simp [GridConfig.setBlock, Grid.update, release_block, Config.setWarp, Block.update,
      GridConfig.view, Grid.view, Block.view]

/-- the trace of one step to the next instruction -/
theorem trace_next {arith : Arith} {kernel : List Instr} {c : GridConfig 1 1 1 1}
    {k : BlockId 1 1 1} {w : Fin 1} {pc : Nat} {instr : Instr}
    (hk : kernel[pc]? = some instr) (hpos : c.pos k w = ⟨pc, Status.running⟩)
    (hc : instr.control (c.grid.warp k w) = some Control.next) :
    ∃ c1, traceGrid arith kernel [(k, w)] c (fun _ => []) = some (c1,
        fun j => if j = k then [] ++ warpEvents arith kernel w (c.view k) else []) ∧
      c1.pos k w = ⟨pc + 1, Status.running⟩ ∧
      c1.grid.warp k w = (step arith instr ((c.view k).block.view w)).warp := by
  have hb := stepWarp_next (arith := arith) (c := c.view k) hpos hk hc
  obtain ⟨hnb, h2, h3, _⟩ := next_step hk hpos hc hb
  refine ⟨_, ?_, h2, h3⟩
  simp only [traceGrid, hb, Option.bind_some, hnb]
  rfl

/-! ### The race rule -/

theorem no_raceBlocks {arith : Arith} {kernel : List Instr} {n : Nat} {k : BlockId 1 1 1}
    {w : Fin n} {c : GridConfig 1 1 1 n} {log : BlockId 1 1 1 → List (Event n)} :
    ¬ raceBlocks arith kernel k w c log := by
  rintro ⟨j, _, _, hj, _⟩
  exact hj (Subsingleton.elim _ _)

theorem no_race_of_no_events {arith : Arith} {kernel : List Instr} {n : Nat} {w : Fin n}
    {before after : Config n} {log : List (Event n)}
    (h : ∀ f, f ∉ warpEvents arith kernel w before) :
    ¬ raceStep arith kernel w before after log := by
  rintro (⟨_, f, _, hf, _⟩ | ⟨f, _, hf, _⟩ | ⟨f, _, _, _, _, hf, _⟩) <;> exact h f hf

/-- a lane without copies has no open copy -/
theorem no_copyOpen {n : Nat} {b : Block n} {w : Fin n} {lane : Fin 32} {number : Nat}
    {copy : AsyncCopy} (h : b.async w lane = { pending := [], groups := [], completed := 0 }) :
    ¬ b.copyOpen w lane number copy := by
  simp [Block.copyOpen, AsyncState.open, h]

/-- two ranges of shared memory with the same first byte have a common byte -/
theorem overlap_same (a : BitVec 32) (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    (Range.shared a m).overlap (Range.shared a n) :=
  Or.inl ⟨a, ⟨0, hm, by simp⟩, ⟨0, hn, by simp⟩⟩

/-- a step with a store that is under a guard has the same registers and copies after it -/
theorem guard_store_rest (arith : Arith) (p : PredReg) (addr : Addr 32) (src : Src32) (s : State) :
    SameRest (step arith (Instr.guard p (Instr.st_shared_b32 addr src)) s) s :=
  stepStores_rest arith _ _ s

/-! ### Stores of the same value by all lanes: no race -/

/-- the first step of the warp stores the value 5 to byte 0 in some lanes: no race -/
theorem no_race_equal_stores {arith : Arith} {kernel : List Instr} {c after : Config 1} {w : Fin 1}
    {instr : Instr} (hk : kernel[0]? = some instr)
    (hcore : instr.core = Instr.st_shared_b32 { base := ⟨0⟩ } (.imm 5))
    (hpos : c.pos w = ⟨0, Status.running⟩)
    (hreg : ∀ lane, (c.block.warp w lane).r32 ⟨0⟩ = 0 ∧
      c.block.async w lane = { pending := [], groups := [], completed := 0 }) :
    ¬ raceStep arith kernel w c after [] := by
  have hev := events_at (arith := arith) hpos hk
  rw [hcore] at hev
  rintro (⟨e, _, he, _⟩ | ⟨f, g, hf, hg, _, _, hne⟩ | ⟨_, v, lane, _, _, _, hopen, _⟩)
  · cases he
  · obtain ⟨l1, _, a1, ha1, rfl⟩ := (hev f).1 hf
    obtain ⟨l2, _, a2, ha2, rfl⟩ := (hev g).1 hg
    cases List.mem_singleton.1 ha1
    cases List.mem_singleton.1 ha2
    refine hne ⟨rfl, rfl, ?_, rfl⟩
    show Range.shared ((c.block.warp w l1).r32 ⟨0⟩ + 0) 4 =
      Range.shared ((c.block.warp w l2).r32 ⟨0⟩ + 0) 4
    rw [(hreg l1).1, (hreg l2).1]
  · obtain rfl : v = w := Subsingleton.elim _ _
    exact no_copyOpen (hreg lane).2 hopen

def EqualStoresInv (c : GridConfig 1 1 1 1) (log : BlockId 1 1 1 → List (Event 1)) : Prop :=
  ∀ k w,
    (c.pos k w = ⟨0, Status.running⟩ ∧ log k = [] ∧ ∀ lane,
      (c.grid.warp k w lane).r32 ⟨0⟩ = 0 ∧
      c.grid.async k w lane = { pending := [], groups := [], completed := 0 }) ∨
    ((c.pos k w).pc = 1 ∧ (c.pos k w).status ≠ Status.waiting)

theorem testEqualStores : TestEqualStores := by
  intro arith start hstart sched c log htrace k w b hb
  have hinv : EqualStoresInv c log := by
    refine trace_inv arith equalStores EqualStoresInv ?_ sched _ _ c log ?_ htrace
    · intro c log k w b hI hb k' w'
      obtain rfl : k' = k := Subsingleton.elim _ _
      obtain rfl : w' = w := Subsingleton.elim _ _
      rcases hI k' w' with ⟨hpos, _, _⟩ | ⟨hpc, hs⟩
      · obtain ⟨_, h2, _⟩ := next_step (pc := 0) rfl hpos rfl hb
        exact Or.inr (by rw [h2]; simp)
      · obtain ⟨_, h2, h3, _⟩ := ret_step (pc := 1) rfl hpc hs hb
        exact Or.inr ⟨h2, h3⟩
    · intro k w
      exact Or.inl ⟨rfl, rfl, fun lane => ⟨(hstart k w lane).1, (hstart k w lane).2.2⟩⟩
  refine ⟨?_, no_raceBlocks⟩
  rcases hinv k w with ⟨hpos, hlog, hreg⟩ | ⟨hpc, hs⟩
  · rw [hlog]
    exact no_race_equal_stores (c := c.view k) rfl rfl hpos hreg
  · exact no_race_of_no_events (ret_step (pc := 1) rfl hpc hs hb).2.2.2

/-! ### Stores of different values by two lanes: race -/

theorem bytes32_inj {x y : BitVec 32} (h : bytes32 x = bytes32 y) : x = y := by
  simp only [bytes32, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e0 := congrArg (fun v => v.getLsbD (i % 8)) h0
  have e1 := congrArg (fun v => v.getLsbD (i % 8)) h1
  have e2 := congrArg (fun v => v.getLsbD (i % 8)) h2
  have e3 := congrArg (fun v => v.getLsbD (i % 8)) h3
  have hlt : i % 8 < 8 := Nat.mod_lt _ (by omega)
  simp only [BitVec.getLsbD_extractLsb', hlt, decide_true, Bool.true_and] at e0 e1 e2 e3
  have hc : i = 0 + i % 8 ∨ i = 8 + i % 8 ∨ i = 16 + i % 8 ∨ i = 24 + i % 8 := by omega
  rcases hc with hc | hc | hc | hc <;> rw [hc] <;> assumption

theorem testUnequalStores : TestUnequalStores := by
  rintro arith start hstart ⟨k, w, hne⟩ hfree
  have hpos : ((GridConfig.start start).view k).pos w = ⟨0, Status.running⟩ := rfl
  have hev := events_at (arith := arith) (kernel := unequalStores) hpos rfl
  refine (hfree [] _ _ rfl k w _ (stepWarp_next hpos rfl rfl)).1 (Or.inr (Or.inl
    ⟨_, _, (hev _).2 ⟨0, rfl, _, List.mem_singleton.2 rfl, rfl⟩,
      (hev _).2 ⟨1, rfl, _, List.mem_singleton.2 rfl, rfl⟩, ?_, ⟨?_, Or.inl rfl⟩, ?_⟩))
  · show (0 : Fin 32) ≠ 1
    decide
  · show (Range.shared ((start.warp k w 0).r32 ⟨0⟩ + 0) 4).overlap
      (Range.shared ((start.warp k w 1).r32 ⟨0⟩ + 0) 4)
    rw [(hstart k w 0).1, (hstart k w 1).1]
    exact overlap_same _ 4 4 (by omega) (by omega)
  · rintro ⟨_, _, _, hdata⟩
    exact hne (bytes32_inj hdata)

/-! ### A store and a load of two lanes before the barrier: race -/

theorem testReadBeforeBarrier : TestReadBeforeBarrier := by
  rintro arith start hstart ⟨k, w, hp0, hp1⟩ hfree
  have hpos : ((GridConfig.start start).view k).pos w = ⟨0, Status.running⟩ := rfl
  obtain ⟨c1, htrace, hpos1, hwarp1⟩ := trace_next (arith := arith) (kernel := readBeforeBarrier)
    (c := GridConfig.start start) (k := k) (w := w) (pc := 0) rfl rfl rfl
  have hwarp1 : c1.grid.warp k w = start.warp k w :=
    hwarp1.trans (guard_store_rest arith _ _ _ _).1
  have hev0 := events_at (arith := arith) (kernel := readBeforeBarrier) hpos rfl
  have hev1 := events_at (arith := arith) (kernel := readBeforeBarrier) (c := c1.view k) (pc := 1)
    hpos1 rfl
  have hl1 : (Instr.guard_not ⟨0⟩ (Instr.ld_shared_v2_b32 #v[⟨2⟩, ⟨3⟩] { base := ⟨0⟩ })).lanes
      ((c1.view k).block.view w).warp (fun _ => true) 1 = true := by
    show (true && !(c1.grid.warp k w 1).pred ⟨0⟩) = true
    rw [hwarp1, hp1]
    rfl
  have he : (⟨w, 0, Access.store (Range.shared ((start.warp k w 0).r32 ⟨0⟩ + 0) 4) 4 (bytes32 5),
      false⟩ : Event 1) ∈ warpEvents arith readBeforeBarrier w ((GridConfig.start start).view k) := by
    refine (hev0 _).2 ⟨0, ?_, _, List.mem_singleton.2 rfl, rfl⟩
    show (true && (start.warp k w 0).pred ⟨0⟩) = true
    rw [hp0]
    rfl
  refine (hfree _ _ _ htrace k w _ (stepWarp_next (c := c1.view k) hpos1 rfl rfl)).1 (Or.inl
    ⟨_, _, by simp only [↓reduceIte, List.nil_append]; exact he,
      (hev1 _).2 ⟨1, hl1, _, List.mem_singleton.2 rfl, rfl⟩, ⟨?_, Or.inl rfl⟩, ?_⟩)
  · show (Range.shared ((start.warp k w 0).r32 ⟨0⟩ + 0) 4).overlap
      (Range.shared ((c1.grid.warp k w 1).r32 ⟨0⟩ + 0) 8)
    rw [hwarp1, (hstart k w 0).1, (hstart k w 1).1]
    exact overlap_same _ 4 8 (by omega) (by omega)
  · rintro (⟨_, h, _⟩ | h)
    · exact absurd (show (0 : Fin 32) = 1 from h) (by decide)
    · cases h

/-! ### A store and a load of two lanes with a barrier between them: no race -/

def ReadAfterBarrierInv (c : GridConfig 1 1 1 1) (log : BlockId 1 1 1 → List (Event 1)) : Prop :=
  ∀ k w,
    (c.pos k w = ⟨0, Status.running⟩ ∧ log k = [] ∧ ∀ lane,
      (c.grid.warp k w lane).r32 ⟨0⟩ = 0 ∧
      c.grid.async k w lane = { pending := [], groups := [], completed := 0 }) ∨
    (c.pos k w = ⟨1, Status.running⟩ ∧ (∀ e, e ∈ log k → e.access.kind = AccessKind.store) ∧
      ∀ lane, c.grid.async k w lane = { pending := [], groups := [], completed := 0 }) ∨
    (c.pos k w = ⟨2, Status.running⟩ ∧ (∀ e, e ∈ log k → e.closed = true) ∧
      ∀ lane, c.grid.async k w lane = { pending := [], groups := [], completed := 0 }) ∨
    ((c.pos k w).pc = 3 ∧ (c.pos k w).status ≠ Status.waiting)

theorem testReadAfterBarrier : TestReadAfterBarrier := by
  intro arith start hstart sched c log htrace k w b hb
  have hinv : ReadAfterBarrierInv c log := by
    refine trace_inv arith readAfterBarrier ReadAfterBarrierInv ?_ sched _ _ c log ?_ htrace
    · intro c log k w b hI hb k' w'
      obtain rfl : k' = k := Subsingleton.elim _ _
      obtain rfl : w' = w := Subsingleton.elim _ _
      rcases hI k' w' with ⟨hpos, hlog, hreg⟩ | ⟨hpos, hlog, hasync⟩ | ⟨hpos, _, _⟩ | ⟨hpc, hs⟩
      · obtain ⟨hnb, h2, _, h4⟩ := next_step (pc := 0) rfl hpos rfl hb
        refine Or.inr (Or.inl ⟨h2, fun e he => ?_, fun lane => ?_⟩)
        · simp only [↓reduceIte, hnb, hlog, List.nil_append, Bool.false_eq_true] at he
          obtain ⟨_, _, acc, hacc, rfl⟩ :=
            (events_at (arith := arith) (kernel := readAfterBarrier) (c := c.view k') hpos rfl e).1 he
          cases List.mem_singleton.1 hacc
          rfl
        · rw [h4, (guard_store_rest arith _ _ _ _).2.1]
          exact (hreg lane).2
      · obtain ⟨hab, hwait, h3, h4⟩ := sync_step (pc := 1) rfl hpos rfl hb
        refine Or.inr (Or.inr (Or.inl ⟨h3, fun e' he' => ?_, fun lane => by rw [h4]; exact hasync lane⟩))
        simp only [↓reduceIte, hab, closeLog] at he'
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
        rcases List.mem_append.1 he with h1 | h1
        · have hw : e.warp = w' := Subsingleton.elim _ _
          split
          · rfl
          · next hno => exact absurd ⟨by rw [hw]; exact hwait, by rw [hlog e h1]; decide⟩ hno
        · obtain ⟨_, _, acc, hacc, _⟩ :=
            (events_at (arith := arith) (kernel := readAfterBarrier) (c := c.view k') hpos rfl e).1 h1
          exact absurd hacc List.not_mem_nil
      · obtain ⟨_, h2, _⟩ := next_step (pc := 2) rfl hpos rfl hb
        exact Or.inr (Or.inr (Or.inr (by rw [h2]; simp)))
      · obtain ⟨_, h2, h3, _⟩ := ret_step (pc := 3) rfl hpc hs hb
        exact Or.inr (Or.inr (Or.inr ⟨h2, h3⟩))
    · intro k w
      exact Or.inl ⟨rfl, rfl, fun lane => ⟨(hstart k w lane).1, (hstart k w lane).2.2⟩⟩
  refine ⟨?_, no_raceBlocks⟩
  rcases hinv k w with ⟨hpos, hlog, hreg⟩ | ⟨hpos, _, _⟩ | ⟨hpos, hlog, hasync⟩ | ⟨hpc, hs⟩
  · rw [hlog]
    exact no_race_equal_stores (c := c.view k) rfl rfl hpos hreg
  · refine no_race_of_no_events fun f hf => ?_
    obtain ⟨_, _, acc, hacc, _⟩ :=
      (events_at (arith := arith) (kernel := readAfterBarrier) (c := c.view k) hpos rfl f).1 hf
    exact absurd hacc List.not_mem_nil
  · have hev := events_at (arith := arith) (kernel := readAfterBarrier) (c := c.view k) hpos rfl
    rintro (⟨e, _, he, _, _, hne⟩ | ⟨f, g, hf, hg, _, ⟨_, hw⟩, _⟩ | ⟨_, v, lane, _, _, _, hopen, _⟩)
    · exact hne (Or.inr (hlog e he))
    · obtain ⟨_, _, a1, ha1, rfl⟩ := (hev f).1 hf
      obtain ⟨_, _, a2, ha2, rfl⟩ := (hev g).1 hg
      cases List.mem_singleton.1 ha1
      cases List.mem_singleton.1 ha2
      rcases hw with hw | hw <;> exact Bool.false_ne_true hw
    · obtain rfl : v = w := Subsingleton.elim _ _
      exact no_copyOpen (hasync lane) hopen
  · exact no_race_of_no_events (ret_step (pc := 3) rfl hpc hs hb).2.2.2

/-! ### Two copies of the same value to the same bytes: race -/

theorem testEqualCopies : TestEqualCopies := by
  intro arith start hstart hfree
  have hpos : ((GridConfig.start start).view (0, 0, 0)).pos 0 = ⟨0, Status.running⟩ := rfl
  have hev := events_at (arith := arith) (kernel := equalCopies) hpos rfl
  refine (hfree [] _ _ rfl (0, 0, 0) 0 _ (stepWarp_next hpos rfl rfl)).1 (Or.inr (Or.inl
    ⟨_, _, (hev _).2 ⟨0, rfl, _, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), rfl⟩,
      (hev _).2 ⟨1, rfl, _, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), rfl⟩, ?_,
      ⟨?_, Or.inl rfl⟩, ?_⟩))
  · show (0 : Fin 32) ≠ 1
    decide
  · show (Range.shared ((start.warp (0, 0, 0) 0 0).r32 ⟨0⟩ + 0) 16).overlap
      (Range.shared ((start.warp (0, 0, 0) 0 1).r32 ⟨0⟩ + 0) 16)
    rw [(hstart _ _ 0).1, (hstart _ _ 1).1]
    exact overlap_same _ 16 16 (by omega) (by omega)
  · rintro ⟨h, _⟩
    cases h

end Model
