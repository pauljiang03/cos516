import DSL.Execution

-- state of one thread block with n warps
structure Block (n : Nat) where
  warp : Fin n → WarpState
  async : Fin n → Fin 32 → AsyncState
  shared : SharedMem
  global : GlobalMem
  params : Params

-- state that warp w sees (its own registers, own async copies, and memory of the block)
def Block.view {n : Nat} (b : Block n) (w : Fin n) : State where
  warp := b.warp w
  shared := b.shared
  global := b.global
  async := b.async w
  params := b.params

-- updates block with new state of warp w
def Block.update {n : Nat} (b : Block n) (w : Fin n) (s : State) : Block n where
  warp := fun v => if v = w then s.warp else b.warp v
  async := fun v => if v = w then s.async else b.async v
  shared := s.shared
  global := s.global
  params := b.params

-- status of a warp (running, waiting at barrier, done)
inductive Status where
  | running
  | waiting
  | done
  deriving DecidableEq

-- position of where warp is in the kernel
structure Pos where
  pc : Nat -- index of the instruction in the kernel (program counter)
  status : Status

-- block state and position of each warp
structure Config (n : Nat) where
  block : Block n
  pos : Fin n → Pos

-- takes Block and makes the first Config
def Config.start {n : Nat} (b : Block n) : Config n where
  block := b
  pos := fun _ => { pc := 0, status := Status.running }

-- takes Config and gives warp w the new position p and new state s
def Config.setWarp {n : Nat} (c : Config n) (w : Fin n) (p : Pos) (s : State) : Config n where
  block := c.block.update w s
  pos := fun v => if v = w then p else c.pos v

-- one step of a warp at pc (returns new position and new state, none if step is not possible)
def warpStep (arith : Arith) (kernel : List Instr) (pc : Nat) (state : State) : Option (Pos × State) :=
  match kernel[pc]? with
  | none => none
  | some instr =>
    match instr.control state.warp with
    | none => none
    | some Control.stop => some ({ pc := pc, status := Status.done }, state) -- ret (warp is done)
    | some Control.sync => some ({ pc := pc, status := Status.waiting }, state)  -- bar.sync (warp waits at pc)
    | some (Control.jump target) => -- bra (go to label)
        (findLabel kernel target).map fun pc' => ({ pc := pc', status := Status.running }, state)
    | some Control.next => some ({ pc := pc + 1, status := Status.running }, step arith instr state) -- execute instruction and go to pc + 1

-- writes one step of warp w into Config
def stepWarp (arith : Arith) (kernel : List Instr) {n : Nat} (w : Fin n) (c : Config n) :
    Option (Config n) :=
  match (c.pos w).status with
  | Status.running =>
      (warpStep arith kernel (c.pos w).pc (c.block.view w)).map fun r => c.setWarp w r.1 r.2
  | _ => some c

-- true if all warps that are not done have arrived at barrier
def Config.atBarrier {n : Nat} (c : Config n) : Bool :=
  (List.finRange n).any (fun w => (c.pos w).status = Status.waiting) &&
  (List.finRange n).all (fun w => (c.pos w).status ≠ Status.running) &&
  (List.finRange n).all fun v => (List.finRange n).all fun w =>
    (c.pos v).status = Status.waiting → (c.pos w).status = Status.waiting → (c.pos v).pc = (c.pos w).pc

-- opens barrier if all warps have arrived (waiting warps go to pc + 1 and run again)
def Config.release {n : Nat} (c : Config n) : Config n :=
  if c.atBarrier then
    { c with pos := fun w =>
        if (c.pos w).status = Status.waiting then { pc := (c.pos w).pc + 1, status := Status.running }
        else c.pos w }
  else c

-- runs the warps in order of schedule
def runSched (arith : Arith) (kernel : List Instr) {n : Nat} (sched : List (Fin n)) (c : Config n) :
    Option (Config n) :=
  match sched with
  | [] => some c
  | w :: rest => (stepWarp arith kernel w c).bind fun c' => runSched arith kernel rest c'.release

-- true if all warps are done
def Config.done {n : Nat} (c : Config n) : Prop :=
  ∀ w, (c.pos w).status = Status.done

-- true if some schedule takes all warps in block to ret and block state to final
def blockReaches (arith : Arith) (kernel : List Instr) {n : Nat} (start final : Block n) : Prop :=
  ∃ sched c, runSched arith kernel sched (Config.start start) = some c ∧ c.done ∧ c.block = final

-- true if after any schedule, some set of steps bring all warps to ret (no step gives none)
def blockTerminates (arith : Arith) (kernel : List Instr) {n : Nat} (start : Block n) : Prop :=
  ∀ sched, ∃ more c,
    runSched arith kernel (sched ++ more) (Config.start start) = some c ∧ c.done

-- true if some schedule ends with final global memory out
def blockOutput (arith : Arith) (kernel : List Instr) {n : Nat} (start : Block n) (out : GlobalMem) : Prop :=
  ∃ final, blockReaches arith kernel start final ∧ final.global = out

-- true if kernels a and b have the same termination and same possible final global memory
-- for any start and any floating point behavior
def blockEquiv (n : Nat) (a b : List Instr) : Prop :=
  ∀ arith (start : Block n),
    (blockTerminates arith a start ↔ blockTerminates arith b start) ∧
    ∀ out, blockOutput arith a start out ↔ blockOutput arith b start out
