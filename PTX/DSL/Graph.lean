import DSL.Race
import DSL.Lanes
import DSL.Axioms

-- shared and global memory that a lane sees for one step
structure View where
  shared : SharedMem
  global : GlobalMem

-- one entry of the lane schedule with its view of memory
structure LaneStep (gx gy gz n : Nat) where
  block : BlockId gx gy gz
  warp : Fin n
  lane : Fin 32
  view : View

-- takes registers, copies and positions from the block and memory from the view
def GridLaneConfig.see {gx gy gz n : Nat} (c : GridLaneConfig gx gy gz n) (s : LaneStep gx gy gz n) :
    LaneConfig n where
  block := { (c.view s.block).block with shared := s.view.shared, global := s.view.global }
  pos := c.pos s.block

-- state of the block before and after one step
structure Record (gx gy gz n : Nat) where
  step : LaneStep gx gy gz n
  before : LaneConfig n
  after : LaneConfig n -- before opening the barrier
  bars : Nat -- number of barriers opened in this block before the step

-- runs the lane schedule using the memory given for each step
-- keeps a record of each step and counts how many barriers have opened in each block
def runViews (arith : Arith) (kernel : List Instr) {gx gy gz n : Nat}
    (steps : List (LaneStep gx gy gz n)) (c : GridLaneConfig gx gy gz n)
    (bars : BlockId gx gy gz → Nat) : Option (List (Record gx gy gz n)) :=
  match steps with
  | [] => some []
  | s :: rest =>
      (stepLane arith kernel s.warp s.lane (c.see s)).bind fun b =>
        (runViews arith kernel rest (c.setBlock s.block b.release)
          (fun j => if j = s.block ∧ b.atBarrier = true then bars j + 1 else bars j)).map fun rs =>
          { step := s, before := c.see s, after := b, bars := bars s.block } :: rs

-- instruction at the pc of the lane before the step (none if the lane is waiting or done)
def Record.instr {gx gy gz n : Nat} (kernel : List Instr) (r : Record gx gy gz n) : Option Instr :=
  match (r.before.pos r.step.warp r.step.lane).status with
  | Status.running => kernel[(r.before.pos r.step.warp r.step.lane).pc]?
  | _ => none

-- lanes that execute the instruction in this step
-- for a collective, no lane executes until the whole warp is at the instruction
def Record.lanes {gx gy gz n : Nat} (kernel : List Instr) (r : Record gx gy gz n) : List (Fin 32) :=
  match r.instr kernel with
  | none => []
  | some instr =>
      let mask := instr.lanes (r.before.block.view r.step.warp).warp (fun _ => true)
      if instr.core.collective then
        if r.before.together r.step.warp (r.before.pos r.step.warp r.step.lane).pc then
          (List.finRange 32).filter mask
        else []
      else if mask r.step.lane then [r.step.lane] else []

-- one memory access in the execution graph
structure GEvent (gx gy gz n : Nat) where
  index : Nat -- index of the step in the schedule
  lane : Fin 32
  slot : Nat -- index in the list of accesses of this lane in this step
  record : Record gx gy gz n
  access : Access

-- gives one event for each access of each active lane in this step
def Record.events {gx gy gz n : Nat} (arith : Arith) (kernel : List Instr) (index : Nat) (r : Record gx gy gz n) :
    List (GEvent gx gy gz n) :=
  match r.instr kernel with
  | none => []
  | some instr =>
      (r.lanes kernel).flatMap fun lane =>
        (instr.core.accesses arith (r.before.block.view r.step.warp) lane).zipIdx.map fun a =>
          { index := index, lane := lane, slot := a.2, record := r, access := a.1 }

-- list of all events in order of the steps
def graphEvents {gx gy gz n : Nat} (arith : Arith) (kernel : List Instr) (records : List (Record gx gy gz n)) :
    List (GEvent gx gy gz n) :=
  records.zipIdx.flatMap fun r => r.1.events arith kernel r.2

-- address of one byte (for shared memory we also need the block)
inductive Loc (gx gy gz : Nat) where
  | shared (k : BlockId gx gy gz) (a : BitVec 32)
  | global (a : BitVec 64)

-- true if e reads or writes byte l
def GEvent.touches {gx gy gz n : Nat} (e : GEvent gx gy gz n) (l : Loc gx gy gz) : Prop :=
  match l with
  | Loc.shared k a => e.record.step.block = k ∧ e.access.range.hasShared a
  | Loc.global a => e.access.range.hasGlobal a

-- true if e is one of the two accesses of a cp.async
def GEvent.async {gx gy gz n : Nat} (e : GEvent gx gy gz n) : Bool :=
  e.access.async

-- number of the copy started by this cp.async (number of copies the lane started before it)
def GEvent.copy {gx gy gz n : Nat} (e : GEvent gx gy gz n) : Nat :=
  (e.record.before.block.async e.record.step.warp e.lane).issued

-- gives the byte at l from the data of the access
def GEvent.value {gx gy gz n : Nat} (e : GEvent gx gy gz n) (l : Loc gx gy gz) : BitVec 8 :=
  match e.access.range, l with
  | Range.shared addr _, Loc.shared _ a => e.access.data.getD (a - addr).toNat 0
  | Range.global addr _, Loc.global a => e.access.data.getD (a - addr).toNat 0
  | _, _ => 0

-- true if e and f are from the same lane of the same warp and block
def GEvent.sameThread {gx gy gz n : Nat} (e f : GEvent gx gy gz n) : Prop :=
  e.record.step.block = f.record.step.block ∧ e.record.step.warp = f.record.step.warp ∧ e.lane = f.lane

-- for events of the same thread, true if the copy of e is done by the end of the step of f
def GEvent.joined {gx gy gz n : Nat} (e f : GEvent gx gy gz n) : Prop :=
  e.copy < (f.record.after.block.async f.record.step.warp f.lane).completed

-- program order within one thread
-- for a cp.async, the thread has to finish the copy by the end of the later step
def GEvent.before {gx gy gz n : Nat} (e f : GEvent gx gy gz n) : Prop :=
  e.sameThread f ∧
  ((e.async = false ∧ (e.index < f.index ∨ (e.index = f.index ∧ e.slot < f.slot))) ∨
    (e.async = true ∧ e.index < f.index ∧ e.joined f))

-- true if a barrier of this block orders e before f
-- the lane of e has to wait at the barrier, cp.async itself is ordered by wait_group
def GEvent.barrier {gx gy gz n : Nat} (records : List (Record gx gy gz n))
    (e f : GEvent gx gy gz n) : Prop :=
  e.record.step.block = f.record.step.block ∧ e.async = false ∧
  ∃ r, r ∈ records ∧ r.step.block = e.record.step.block ∧ r.after.atBarrier = true ∧
    e.record.bars ≤ r.bars ∧ r.bars < f.record.bars ∧
    (r.after.pos e.record.step.warp e.lane).status = Status.waiting

-- value of byte l in the grid
def Grid.value {gx gy gz n : Nat} (g : Grid gx gy gz n) (l : Loc gx gy gz) : BitVec 8 :=
  match l with
  | Loc.shared k a => g.shared k a
  | Loc.global a => g.global a

-- makes the execution graph from the records, rf and co
-- none is the initial write of every byte and comes before all events
def graph {gx gy gz n : Nat} (arith : Arith) (kernel : List Instr) (start : Grid gx gy gz n)
    (records : List (Record gx gy gz n))
    (rf : Loc gx gy gz → Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop)
    (co : Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop) :
    Execution (Option (GEvent gx gy gz n)) (Loc gx gy gz) where
  reads := fun e l =>
    match e with
    | none => False
    | some e => e ∈ graphEvents arith kernel records ∧ e.access.write = false ∧ e.touches l
  writes := fun e l =>
    match e with
    | none => True
    | some e => e ∈ graphEvents arith kernel records ∧ e.access.write = true ∧ e.touches l
  po := fun e f =>
    match e, f with
    | none, some f => f ∈ graphEvents arith kernel records
    | some e, some f => e ∈ graphEvents arith kernel records ∧ f ∈ graphEvents arith kernel records ∧ e.before f
    | _, none => False
  sync := fun e f =>
    match e, f with
    | some e, some f => e ∈ graphEvents arith kernel records ∧ f ∈ graphEvents arith kernel records ∧ e.barrier records f
    | _, _ => False
  rf := rf
  co := co
  value := fun e l =>
    match e with
    | none => start.value l
    | some e => e.value l

-- true if each byte read has a write that it reads from
def Execution.complete {ε β : Type} (x : Execution ε β) : Prop :=
  ∀ r b, x.reads r b → ∃ w, x.rf b w r

-- if a read gets a byte from a step of the kernel, that step must come before the read
def rfOrder {gx gy gz n : Nat}
    (rf : Loc gx gy gz → Option (GEvent gx gy gz n) → Option (GEvent gx gy gz n) → Prop) : Prop :=
  ∀ l w r, rf l (some w) (some r) → w.index < r.index

-- true if some lane schedule and views give x and x satisfies the memory rules
def kernelExecution (arith : Arith) (kernel : List Instr) {gx gy gz n : Nat} (start : Grid gx gy gz n)
    (x : Execution (Option (GEvent gx gy gz n)) (Loc gx gy gz)) : Prop :=
  ∃ steps records rf co,
    runViews arith kernel steps (GridLaneConfig.start start) (fun _ => 0) = some records ∧
    x = graph arith kernel start records rf co ∧
    x.consistent ∧ x.complete ∧ rfOrder rf

-- true if some execution brings all lanes to ret and out gives a final value for each byte of global memory
def kernelOutput (arith : Arith) (kernel : List Instr) {gx gy gz n : Nat} (start : Grid gx gy gz n)
    (out : GlobalMem) : Prop :=
  ∃ steps records rf co,
    runViews arith kernel steps (GridLaneConfig.start start) (fun _ => 0) = some records ∧
    (graph arith kernel start records rf co).consistent ∧ (graph arith kernel start records rf co).complete ∧
    rfOrder rf ∧
    (∀ k w lane, ∃ r, r ∈ records ∧ r.step.block = k ∧ (r.after.pos w lane).status = Status.done) ∧
    ∀ a, (graph arith kernel start records rf co).final (Loc.global a) (out a)
