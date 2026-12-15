import DSL.Block

-- position of one thread block in the grid (x, y, z), grid has gx * gy * gz blocks
abbrev BlockId (gx gy gz : Nat) := Fin gx × Fin gy × Fin gz

-- state of a grid of thread blocks, each block has n warps
structure Grid (gx gy gz n : Nat) where
  warp : BlockId gx gy gz → Fin n → WarpState
  async : BlockId gx gy gz → Fin n → Fin 32 → AsyncState
  shared : BlockId gx gy gz → SharedMem
  global : GlobalMem
  params : Params

-- state of block k of the grid
def Grid.view {gx gy gz n : Nat} (g : Grid gx gy gz n) (k : BlockId gx gy gz) : Block n where
  warp := g.warp k
  async := g.async k
  shared := g.shared k
  global := g.global
  params := g.params

-- updates grid with new state of block k
def Grid.update {gx gy gz n : Nat} (g : Grid gx gy gz n) (k : BlockId gx gy gz) (b : Block n) : Grid gx gy gz n where
  warp := fun j => if j = k then b.warp else g.warp j
  async := fun j => if j = k then b.async else g.async j
  shared := fun j => if j = k then b.shared else g.shared j
  global := b.global
  params := g.params

-- true if the start is well formed (%tid.x and %ctaid of each thread agree with its position in the grid)
def Grid.validStart {gx gy gz n : Nat} (g : Grid gx gy gz n) : Prop :=
  ∀ (k : BlockId gx gy gz) (w : Fin n) (lane : Fin 32),
    (g.warp k w lane).special SpecialReg.tidX = BitVec.ofNat 32 (32 * w.val + lane.val) ∧
    (g.warp k w lane).special SpecialReg.ctaidX = BitVec.ofNat 32 k.1.val ∧
    (g.warp k w lane).special SpecialReg.ctaidY = BitVec.ofNat 32 k.2.1.val ∧
    (g.warp k w lane).special SpecialReg.ctaidZ = BitVec.ofNat 32 k.2.2.val

-- grid state and position of each warp of each block
structure GridConfig (gx gy gz n : Nat) where
  grid : Grid gx gy gz n
  pos : BlockId gx gy gz → Fin n → Pos

-- takes Grid and makes the first GridConfig (all warps at instruction 0)
def GridConfig.start {gx gy gz n : Nat} (g : Grid gx gy gz n) : GridConfig gx gy gz n where
  grid := g
  pos := fun _ _ => { pc := 0, status := Status.running }

-- Config of block k in the grid (state of block k and positions of its warps)
def GridConfig.view {gx gy gz n : Nat} (c : GridConfig gx gy gz n) (k : BlockId gx gy gz) : Config n where
  block := c.grid.view k
  pos := c.pos k

-- gives new GridConfig where block k has state and positions from b
def GridConfig.setBlock {gx gy gz n : Nat} (c : GridConfig gx gy gz n) (k : BlockId gx gy gz) (b : Config n) :
    GridConfig gx gy gz n where
  grid := c.grid.update k b.block
  pos := fun j => if j = k then b.pos else c.pos j

-- runs the warps in order of schedule, each entry of schedule is (block, warp)
-- for each entry, warp w of block k does one step, then the barrier of block k opens if all its warps have arrived
-- none if a step is not possible
def runGrid (arith : Arith) (kernel : List Instr) {gx gy gz n : Nat} (sched : List (BlockId gx gy gz × Fin n))
    (c : GridConfig gx gy gz n) : Option (GridConfig gx gy gz n) :=
  match sched with
  | [] => some c
  | (k, w) :: rest =>
      (stepWarp arith kernel w (c.view k)).bind fun b => runGrid arith kernel rest (c.setBlock k b.release)

-- true if all warps of all blocks are done
def GridConfig.done {gx gy gz n : Nat} (c : GridConfig gx gy gz n) : Prop :=
  ∀ k w, (c.pos k w).status = Status.done

-- true if some schedule takes all warps in grid to ret and grid state to final
def gridReaches (arith : Arith) (kernel : List Instr) {gx gy gz n : Nat} (start final : Grid gx gy gz n) : Prop :=
  ∃ sched c, runGrid arith kernel sched (GridConfig.start start) = some c ∧ c.done ∧ c.grid = final

-- true if after any schedule, some set of more steps brings all warps of all blocks to ret
def gridTerminates (arith : Arith) (kernel : List Instr) {gx gy gz n : Nat} (start : Grid gx gy gz n) : Prop :=
  ∀ sched, ∃ more c,
    runGrid arith kernel (sched ++ more) (GridConfig.start start) = some c ∧ c.done

-- true if some schedule ends with final global memory out
def gridOutput (arith : Arith) (kernel : List Instr) {gx gy gz n : Nat} (start : Grid gx gy gz n)
    (out : GlobalMem) : Prop :=
  ∃ final, gridReaches arith kernel start final ∧ final.global = out

-- true if kernels a and b have the same termination and set of final global memory for any start
def gridEquiv (gx gy gz n : Nat) (a b : List Instr) : Prop :=
  ∀ arith (start : Grid gx gy gz n),
    (gridTerminates arith a start ↔ gridTerminates arith b start) ∧
    ∀ out, gridOutput arith a start out ↔ gridOutput arith b start out

-- true if the kernel terminates for any grid size and any well-formed start
def kernelTerminates (kernel : List Instr) : Prop :=
  ∀ (arith : Arith) (gx gy gz n : Nat) (start : Grid gx gy gz n),
    start.validStart → gridTerminates arith kernel start

-- true if a and b are equivalent for any grid size and any number of warps per block
def kernelEquiv (a b : List Instr) : Prop :=
  ∀ (gx gy gz n : Nat), gridEquiv gx gy gz n a b
