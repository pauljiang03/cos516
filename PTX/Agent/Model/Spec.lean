import DSL.Safety
import DSL.Lanes
import DSL.Axioms
import DSL.Graph

-- if a warp step changes a byte, some active lane has a store to that byte
def WritesAgree : Prop :=
  ∀ (arith : Arith) (kernel : List Instr) (n : Nat) (w : Fin n) (c c' : Config n),
    stepWarp arith kernel w c = some c' →
    (∀ a, c'.block.shared a ≠ c.block.shared a →
      ∃ e, e ∈ warpEvents arith kernel w c ∧ e.access.kind = AccessKind.store ∧ e.access.range.hasShared a) ∧
    (∀ a, c'.block.global a ≠ c.block.global a →
      ∃ e, e ∈ warpEvents arith kernel w c ∧ e.access.kind = AccessKind.store ∧ e.access.range.hasGlobal a)

-- start with the same positions, registers, copies and parameters
-- if the bytes read by warp w agree, either both steps fail or both give the same positions, registers and copies
-- each byte of memory either agrees after the step or stays unchanged in both
def ReadsAgree : Prop :=
  ∀ (arith : Arith) (kernel : List Instr) (n : Nat) (w : Fin n) (c d : Config n),
    c.pos = d.pos → c.block.warp = d.block.warp → c.block.async = d.block.async →
    c.block.params = d.block.params →
    (∀ e, e ∈ warpEvents arith kernel w c → e.access.write = false →
      (∀ a, e.access.range.hasShared a → c.block.shared a = d.block.shared a) ∧
      (∀ a, e.access.range.hasGlobal a → c.block.global a = d.block.global a)) →
    match stepWarp arith kernel w c, stepWarp arith kernel w d with
    | some c', some d' =>
        c'.pos = d'.pos ∧ c'.block.warp = d'.block.warp ∧ c'.block.async = d'.block.async ∧
        (∀ a, c'.block.shared a = d'.block.shared a ∨
          (c'.block.shared a = c.block.shared a ∧ d'.block.shared a = d.block.shared a)) ∧
        (∀ a, c'.block.global a = d'.block.global a ∨
          (c'.block.global a = c.block.global a ∧ d'.block.global a = d.block.global a))
    | none, none => True
    | _, _ => False

-- if the kernel terminates and is race free with warp schedules, it also terminates with lane schedules
-- the two give the same set of final global memories
def LanesAgree : Prop :=
  ∀ (arith : Arith) (kernel : List Instr) (gx gy gz n : Nat) (start : Grid gx gy gz n),
    gridTerminates arith kernel start → gridRaceFree arith kernel start →
    gridLaneTerminates arith kernel start ∧
    ∀ out, gridLaneOutput arith kernel start out ↔ gridOutput arith kernel start out

-- in a consistent execution with no races, the write w that r reads from comes before r
-- any other write to that byte before r comes before w or writes the same bytes with the same values
def RaceFreeReads : Prop :=
  ∀ (ε β : Type) (x : Execution ε β), x.consistent → x.raceFree →
    ∀ b w r, x.rf b w r →
      x.causal w r ∧ ∀ w', x.writes w' b → x.causal w' r →
        ¬ x.causal w w' ∧ (w' = w ∨ x.causal w' w ∨ x.equalWrites w' w)

-- there is a choice of floating point operations that satisfies all the conditions in Arith
def ArithExists : Prop := Nonempty Arith

-- if the kernel terminates and is race free with warp schedules, every execution graph is race free
def GraphRaceFree : Prop :=
  ∀ (arith : Arith) (kernel : List Instr) (gx gy gz n : Nat) (start : Grid gx gy gz n),
    gridTerminates arith kernel start → gridRaceFree arith kernel start →
    ∀ x, kernelExecution arith kernel start x → x.raceFree

-- for any lane schedule that runs, we can choose views, rf and co that give a valid execution graph
def GraphHasRuns : Prop :=
  ∀ (arith : Arith) (kernel : List Instr) (gx gy gz n : Nat) (start : Grid gx gy gz n)
    (sched : List (BlockId gx gy gz × Fin n × Fin 32)) (c : GridLaneConfig gx gy gz n),
    runGridLanes arith kernel sched (GridLaneConfig.start start) = some c →
    ∃ steps records rf co,
      steps.map (fun s => (s.block, s.warp, s.lane)) = sched ∧
      runViews arith kernel steps (GridLaneConfig.start start) (fun _ => 0) = some records ∧
      (graph arith kernel start records rf co).consistent ∧
      (graph arith kernel start records rf co).complete ∧ rfOrder rf

-- if the kernel terminates and is race free with warp schedules,
-- execution graphs and warp schedules give the same set of final global memories
def GraphOutput : Prop :=
  ∀ (arith : Arith) (kernel : List Instr) (gx gy gz n : Nat) (start : Grid gx gy gz n),
    gridTerminates arith kernel start → gridRaceFree arith kernel start →
    ∀ out, kernelOutput arith kernel start out ↔ gridOutput arith kernel start out

-- one block with one warp, all lanes start with %r0 and %rd0 set to 0 and no copies
def Grid.testStart (start : Grid 1 1 1 1) : Prop :=
  ∀ k w lane,
    (start.warp k w lane).r32 ⟨0⟩ = 0 ∧ (start.warp k w lane).r64 ⟨0⟩ = 0 ∧
    start.async k w lane = { pending := [], groups := [], completed := 0 }

-- all lanes store 5 to the same address in one step (no race)
def equalStores : List Instr :=
  [Instr.st_shared_b32 { base := ⟨0⟩ } (.imm 5), Instr.ret]

def TestEqualStores : Prop :=
  ∀ (arith : Arith) (start : Grid 1 1 1 1), start.testStart → gridRaceFree arith equalStores start

-- same store, now each lane writes its own %r1 (race if lanes 0 and 1 write different values)
def unequalStores : List Instr :=
  [Instr.st_shared_b32 { base := ⟨0⟩ } (.reg ⟨1⟩), Instr.ret]

def TestUnequalStores : Prop :=
  ∀ (arith : Arith) (start : Grid 1 1 1 1), start.testStart →
    (∃ k w, (start.warp k w 0).r32 ⟨1⟩ ≠ (start.warp k w 1).r32 ⟨1⟩) →
    ¬ gridRaceFree arith unequalStores start

-- lane 0 stores and lane 1 loads from the same address with no barrier in between (race)
-- %p0 is true for lane 0 and false for lane 1
def readBeforeBarrier : List Instr :=
  [Instr.guard ⟨0⟩ (Instr.st_shared_b32 { base := ⟨0⟩ } (.imm 5)),
    Instr.guard_not ⟨0⟩ (Instr.ld_shared_v2_b32 #v[⟨2⟩, ⟨3⟩] { base := ⟨0⟩ }),
    Instr.ret]

def TestReadBeforeBarrier : Prop :=
  ∀ (arith : Arith) (start : Grid 1 1 1 1), start.testStart →
    (∃ k w, (start.warp k w 0).pred ⟨0⟩ = true ∧ (start.warp k w 1).pred ⟨0⟩ = false) →
    ¬ gridRaceFree arith readBeforeBarrier start

-- put a bar.sync between the store and load (no race for any values of %p0)
def readAfterBarrier : List Instr :=
  [Instr.guard ⟨0⟩ (Instr.st_shared_b32 { base := ⟨0⟩ } (.imm 5)),
    Instr.bar_sync 0,
    Instr.guard_not ⟨0⟩ (Instr.ld_shared_v2_b32 #v[⟨2⟩, ⟨3⟩] { base := ⟨0⟩ }),
    Instr.ret]

def TestReadAfterBarrier : Prop :=
  ∀ (arith : Arith) (start : Grid 1 1 1 1), start.testStart → gridRaceFree arith readAfterBarrier start

-- all lanes copy the same 16 bytes to the same address (race even if the values are the same)
def equalCopies : List Instr :=
  [Instr.cp_async_cg_shared_global { base := ⟨0⟩ } { base := ⟨0⟩ } (.imm 16), Instr.ret]

def TestEqualCopies : Prop :=
  ∀ (arith : Arith) (start : Grid 1 1 1 1), start.testStart → ¬ gridRaceFree arith equalCopies start
