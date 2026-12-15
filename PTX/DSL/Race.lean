import DSL.Grid

-- true if address a is one of the bytes of r in shared memory
def Range.hasShared (r : Range) (a : BitVec 32) : Prop :=
  match r with
  | Range.shared addr size => ∃ i, i < size ∧ addr + BitVec.ofNat 32 i = a
  | Range.global _ _ => False

-- same for global memory
def Range.hasGlobal (r : Range) (a : BitVec 64) : Prop :=
  match r with
  | Range.shared _ _ => False
  | Range.global addr size => ∃ i, i < size ∧ addr + BitVec.ofNat 64 i = a

-- true if r and s have at least one byte in common
def Range.overlap (r s : Range) : Prop :=
  (∃ a, r.hasShared a ∧ s.hasShared a) ∨ (∃ a, r.hasGlobal a ∧ s.hasGlobal a)

def Range.isGlobal (r : Range) : Bool :=
  match r with
  | Range.shared _ _ => false
  | Range.global _ _ => true

-- one memory access and the thread that made it
structure Event (n : Nat) where
  warp : Fin n
  lane : Fin 32
  access : Access
  closed : Bool -- true if a barrier has ordered this access before later steps of the block

-- true if e and f access a common byte and at least one writes to it
def Event.conflict {n : Nat} (e f : Event n) : Prop :=
  e.access.range.overlap f.access.range ∧ (e.access.write = true ∨ f.access.write = true)

-- e is ordered before f if a barrier closed e
-- in the same lane, e also comes before f unless e is the load of a cp.async
def Event.ordered {n : Nat} (e f : Event n) : Prop :=
  (e.warp = f.warp ∧ e.lane = f.lane ∧ e.access.kind ≠ AccessKind.copyLoad) ∨ e.closed = true

-- two ordinary stores to the same addresses with the same values
def Event.sameValWrite {n : Nat} (f g : Event n) : Prop :=
  f.access.kind = AccessKind.store ∧ g.access.kind = AccessKind.store ∧
  f.access.range = g.access.range ∧ f.access.data = g.access.data

-- gives all accesses of the active lanes of warp w at its current pc
def warpEvents (arith : Arith) (kernel : List Instr) {n : Nat} (w : Fin n) (c : Config n) : List (Event n) :=
  match (c.pos w).status, kernel[(c.pos w).pc]? with
  | Status.running, some instr =>
      (List.finRange 32).flatMap fun lane =>
        if instr.lanes (c.block.view w).warp (fun _ => true) lane then
          (instr.core.accesses arith (c.block.view w) lane).map fun a =>
            { warp := w, lane := lane, access := a, closed := false }
        else []
  | _, _ => []

-- true if this lane started the copy and has not finished it
def Block.copyOpen {n : Nat} (b : Block n) (w : Fin n) (lane : Fin 32) (number : Nat) (copy : AsyncCopy) : Prop :=
  (copy, number) ∈ (b.async w lane).open

-- true if the step of warp w gives a race within the block
def raceStep (arith : Arith) (kernel : List Instr) {n : Nat} (w : Fin n) (before after : Config n)
    (log : List (Event n)) : Prop :=
  -- access from an earlier step conflicts with one from this step and they are unordered
  (∃ e f, e ∈ log ∧ f ∈ warpEvents arith kernel w before ∧ e.conflict f ∧ ¬ e.ordered f) ∨
  -- two lanes conflict in this step (two ordinary stores of the same data to the same range are ok)
  (∃ f g, f ∈ warpEvents arith kernel w before ∧ g ∈ warpEvents arith kernel w before ∧
    f.lane ≠ g.lane ∧ f.conflict g ∧ ¬ f.sameValWrite g) ∨
  -- access to the dst of a copy that is incomplete both before and after the step
  (∃ f v lane number copy, f ∈ warpEvents arith kernel w before ∧
    before.block.copyOpen v lane number copy ∧ after.block.copyOpen v lane number copy ∧
    f.access.range.overlap (Range.shared copy.dst 16))

-- when the barrier opens, close the accesses of the waiting warps except the cp.async loads
def closeLog {n : Nat} (c : Config n) (log : List (Event n)) : List (Event n) :=
  log.map fun e =>
    if (c.pos e.warp).status = Status.waiting ∧ e.access.kind ≠ AccessKind.copyLoad then { e with closed := true }
    else e

-- same as runGrid, also keeps a list of memory accesses for each block
def traceGrid (arith : Arith) (kernel : List Instr) {gx gy gz n : Nat}
    (sched : List (BlockId gx gy gz × Fin n)) (c : GridConfig gx gy gz n)
    (log : BlockId gx gy gz → List (Event n)) :
    Option (GridConfig gx gy gz n × (BlockId gx gy gz → List (Event n))) :=
  match sched with
  | [] => some (c, log)
  | (k, w) :: rest =>
      (stepWarp arith kernel w (c.view k)).bind fun b =>
        traceGrid arith kernel rest (c.setBlock k b.release) fun j =>
          if j = k then
            (if b.atBarrier then closeLog b (log k ++ warpEvents arith kernel w (c.view k))
             else log k ++ warpEvents arith kernel w (c.view k))
          else log j

-- true if an access by warp w of block k conflicts with a global memory access of another block
def raceBlocks (arith : Arith) (kernel : List Instr) {gx gy gz n : Nat} (k : BlockId gx gy gz) (w : Fin n)
    (c : GridConfig gx gy gz n) (log : BlockId gx gy gz → List (Event n)) : Prop :=
  ∃ j e f, j ≠ k ∧ e ∈ log j ∧ f ∈ warpEvents arith kernel w (c.view k) ∧
    e.access.range.isGlobal = true ∧ e.conflict f

-- true if after any schedule, no next step gives a race within a block or between blocks
def gridRaceFree (arith : Arith) (kernel : List Instr) {gx gy gz n : Nat}
    (start : Grid gx gy gz n) : Prop :=
  ∀ sched c log,
    traceGrid arith kernel sched (GridConfig.start start) (fun _ => []) = some (c, log) →
    ∀ k w b, stepWarp arith kernel w (c.view k) = some b →
      ¬ raceStep arith kernel w (c.view k) b (log k) ∧ ¬ raceBlocks arith kernel k w c log
