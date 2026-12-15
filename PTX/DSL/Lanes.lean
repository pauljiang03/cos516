import DSL.Grid

-- true if all lanes of a warp have to be at the instruction to do the step
def Instr.collective (instr : Instr) : Bool :=
  match instr with
  | Instr.mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 _ => true
  | Instr.ldmatrix_sync_aligned_m8n8_x4_shared_b16 _ _ => true
  | Instr.ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 _ _ => true
  | Instr.shfl_sync_bfly_b32 _ _ _ _ _ => true
  | _ => false

-- state of one block and position of each lane of each warp
structure LaneConfig (n : Nat) where
  block : Block n
  pos : Fin n → Fin 32 → Pos

-- updates state of warp w and position of one lane
def LaneConfig.setLane {n : Nat} (c : LaneConfig n) (w : Fin n) (lane : Fin 32) (p : Pos) (s : State) :
    LaneConfig n where
  block := c.block.update w s
  pos := fun v l => if v = w ∧ l = lane then p else c.pos v l

-- updates state of warp w and gives all its lanes the same position p
def LaneConfig.setWarp {n : Nat} (c : LaneConfig n) (w : Fin n) (p : Pos) (s : State) : LaneConfig n where
  block := c.block.update w s
  pos := fun v l => if v = w then p else c.pos v l

-- true if all 32 lanes of warp w are running at pc
def LaneConfig.together {n : Nat} (c : LaneConfig n) (w : Fin n) (pc : Nat) : Bool :=
  (List.finRange 32).all fun l => (c.pos w l).status = Status.running ∧ (c.pos w l).pc = pc

-- one step of a lane in warp w (none if step is not possible)
def stepLane (arith : Arith) (kernel : List Instr) {n : Nat} (w : Fin n) (lane : Fin 32)
    (c : LaneConfig n) : Option (LaneConfig n) :=
  match (c.pos w lane).status with
  | Status.running =>
      let pc := (c.pos w lane).pc
      let state := c.block.view w
      match kernel[pc]? with
      | none => none
      | some instr =>
          -- mma, ldmatrix and shfl wait for the whole warp, then all 32 lanes step together
          if instr.core.collective then
            if c.together w pc then (warpStep arith kernel pc state).map fun r => c.setWarp w r.1 r.2
            else some c
          else
            -- for bra, ret and bar.sync, only check the guards of this lane
            let go := instr.lanes state.warp (fun _ => true) lane
            let next : Pos := { pc := pc + 1, status := Status.running }
            match instr.core with
            | Instr.bra target =>
                if go then
                  (findLabel kernel target).map fun pc' =>
                    c.setLane w lane { pc := pc', status := Status.running } state
                else some (c.setLane w lane next state)
            | Instr.bra_uni target =>
                if go then
                  (findLabel kernel target).map fun pc' =>
                    c.setLane w lane { pc := pc', status := Status.running } state
                else some (c.setLane w lane next state)
            | Instr.ret =>
                some (c.setLane w lane (if go then { pc := pc, status := Status.done } else next) state)
            | Instr.bar_sync _ =>
                some (c.setLane w lane (if go then { pc := pc, status := Status.waiting } else next) state)
            | _ => some (c.setLane w lane next (stepActive arith (fun l => l = lane) instr state))
  | _ => some c

-- true if some lane is waiting and all lanes that are not done are at the same barrier
def LaneConfig.atBarrier {n : Nat} (c : LaneConfig n) : Bool :=
  (List.finRange n).any (fun w => (List.finRange 32).any fun l => (c.pos w l).status = Status.waiting) &&
  (List.finRange n).all (fun w => (List.finRange 32).all fun l => (c.pos w l).status ≠ Status.running) &&
  (List.finRange n).all fun v => (List.finRange 32).all fun k =>
    (List.finRange n).all fun w => (List.finRange 32).all fun l =>
      (c.pos v k).status = Status.waiting → (c.pos w l).status = Status.waiting →
        (c.pos v k).pc = (c.pos w l).pc

-- opens barrier and moves each waiting lane to pc + 1
def LaneConfig.release {n : Nat} (c : LaneConfig n) : LaneConfig n :=
  if c.atBarrier then
    { c with pos := fun w l =>
        if (c.pos w l).status = Status.waiting then { pc := (c.pos w l).pc + 1, status := Status.running }
        else c.pos w l }
  else c

-- grid state and position of each lane in the grid
structure GridLaneConfig (gx gy gz n : Nat) where
  grid : Grid gx gy gz n
  pos : BlockId gx gy gz → Fin n → Fin 32 → Pos

-- all lanes start at instruction 0
def GridLaneConfig.start {gx gy gz n : Nat} (g : Grid gx gy gz n) : GridLaneConfig gx gy gz n where
  grid := g
  pos := fun _ _ _ => { pc := 0, status := Status.running }

-- state of block k and positions of its lanes
def GridLaneConfig.view {gx gy gz n : Nat} (c : GridLaneConfig gx gy gz n) (k : BlockId gx gy gz) :
    LaneConfig n where
  block := c.grid.view k
  pos := c.pos k

-- updates block k and the positions of its lanes
def GridLaneConfig.setBlock {gx gy gz n : Nat} (c : GridLaneConfig gx gy gz n) (k : BlockId gx gy gz)
    (b : LaneConfig n) : GridLaneConfig gx gy gz n where
  grid := c.grid.update k b.block
  pos := fun j => if j = k then b.pos else c.pos j

-- runs the lanes in order of schedule, each entry is (block, warp, lane)
-- after each step, opens the barrier of that block if all lanes have arrived
def runGridLanes (arith : Arith) (kernel : List Instr) {gx gy gz n : Nat}
    (sched : List (BlockId gx gy gz × Fin n × Fin 32)) (c : GridLaneConfig gx gy gz n) :
    Option (GridLaneConfig gx gy gz n) :=
  match sched with
  | [] => some c
  | (k, w, lane) :: rest =>
      (stepLane arith kernel w lane (c.view k)).bind fun b =>
        runGridLanes arith kernel rest (c.setBlock k b.release)

-- true if all lanes of all blocks are done
def GridLaneConfig.done {gx gy gz n : Nat} (c : GridLaneConfig gx gy gz n) : Prop :=
  ∀ k w lane, (c.pos k w lane).status = Status.done

-- true if after any lane schedule, some set of more steps brings all lanes to ret
def gridLaneTerminates (arith : Arith) (kernel : List Instr) {gx gy gz n : Nat}
    (start : Grid gx gy gz n) : Prop :=
  ∀ sched, ∃ more c,
    runGridLanes arith kernel (sched ++ more) (GridLaneConfig.start start) = some c ∧ c.done

-- true if some lane schedule brings all lanes to ret with final global memory out
def gridLaneOutput (arith : Arith) (kernel : List Instr) {gx gy gz n : Nat} (start : Grid gx gy gz n)
    (out : GlobalMem) : Prop :=
  ∃ sched c, runGridLanes arith kernel sched (GridLaneConfig.start start) = some c ∧ c.done ∧
    c.grid.global = out
