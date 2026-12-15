import DSL.Race
import DSL.WellFormed

-- one buffer in global memory
structure Buffer where
  addr : BitVec 64 -- address of first byte
  size : Nat -- number of bytes
  write : Bool -- true if the kernel can write to this buffer

-- global buffers and amount of shared memory per block for one launch
structure Launch where
  buffers : List Buffer
  sharedSize : Nat

-- true if the buffers and shared memory fit in their address spaces
-- two buffers can overlap only if both are read only
def Launch.valid (l : Launch) : Prop :=
  l.sharedSize ≤ 2 ^ 32 ∧
  (∀ b ∈ l.buffers, b.addr.toNat + b.size ≤ 2 ^ 64) ∧
  l.buffers.Pairwise fun a b =>
    a.write = true ∨ b.write = true →
      ¬ (Range.global a.addr a.size).overlap (Range.global b.addr b.size)

-- check alignment and that all bytes are in bounds
-- a global store needs a writable buffer, a cp.async with srcSize 0 needs no src buffer
def Access.safe (l : Launch) (a : Access) : Prop :=
  match a.range with
  | Range.shared addr size => addr.toNat % a.align = 0 ∧ addr.toNat + size ≤ l.sharedSize
  | Range.global addr size =>
      addr.toNat % a.align = 0 ∧
      (size = 0 ∨ ∃ b, b ∈ l.buffers ∧ b.addr.toNat ≤ addr.toNat ∧
        addr.toNat + size ≤ b.addr.toNat + b.size ∧ (a.write = true → b.write = true))

-- checks the dst registers, number of bytes of a cp.async and divisor of div and rem
def Instr.defined (instr : Instr) (state : State) (lane : Fin 32) : Prop :=
  instr.distinctDests = true ∧
  match instr with
  | Instr.cp_async_cg_shared_global _ _ srcSize => (srcSize.read (state.warp lane).r32).toNat ≤ 16
  | Instr.div_s32 _ _ b => b.read (state.warp lane).r32 ≠ 0
  | Instr.rem_s32 _ _ b => b.read (state.warp lane).r32 ≠ 0
  | _ => True

-- conditions for warp w to execute bar.sync or ret
def Config.safeControl {n : Nat} (c : Config n) (w : Fin n) (i : Instr) : Prop :=
  match i with
  -- no warp is done and any warp already waiting is at this barrier
  | .bar_sync _ =>
      ∀ v, (c.pos v).status ≠ .done ∧
        ((c.pos v).status = .waiting → (c.pos v).pc = (c.pos w).pc)
  -- no warp is waiting and all copies of warp w are done
  | .ret =>
      (∀ v, (c.pos v).status ≠ .waiting) ∧
      ∀ lane, (c.block.async w lane).open = []
  | _ => True

-- check control flow once for the warp, then operands and memory accesses for each active lane
def safeStep (arith : Arith) (l : Launch) (kernel : List Instr) {n : Nat} (w : Fin n) (c : Config n) : Prop :=
  match (c.pos w).status, kernel[(c.pos w).pc]? with
  | Status.running, some instr =>
      c.safeControl w instr.core ∧
      ∀ lane, instr.lanes (c.block.view w).warp (fun _ => true) lane = true →
        instr.core.defined (c.block.view w) lane ∧
        ∀ a, a ∈ instr.core.accesses arith (c.block.view w) lane → a.safe l
  | _, _ => True

-- true if after any schedule, the next instruction of each running warp is safe
def gridSafe (arith : Arith) (l : Launch) (kernel : List Instr) {gx gy gz n : Nat}
    (start : Grid gx gy gz n) : Prop :=
  ∀ sched c, runGrid arith kernel sched (GridConfig.start start) = some c →
    ∀ k w, safeStep arith l kernel w (c.view k)

-- kernel header and conditions for a valid launch
structure LaunchRule extends KernelHeader where
  buffers : Nat → Nat → Nat → Params → List Buffer
  grid : Nat → Nat → Nat → Params → Prop -- allowed grid sizes for these parameters
  params : Params → Prop
  memory : Params → GlobalMem → Prop -- conditions on the initial values in global memory

-- gives the buffers and shared memory for these grid dimensions and parameter values
def LaunchRule.launch (r : LaunchRule) (gx gy gz : Nat) (p : Params) : Launch :=
  { buffers := r.buffers gx gy gz p, sharedSize := r.sharedSize }

-- true if thread and block ids are set, all lanes start with no copies and the launch satisfies r
def Grid.validLaunch {gx gy gz n : Nat} (r : LaunchRule) (start : Grid gx gy gz n) : Prop :=
  start.validStart ∧
  0 < gx ∧ 0 < gy ∧ 0 < gz ∧ 0 < n ∧
  (∀ k w lane, start.async k w lane = { pending := [], groups := [], completed := 0 }) ∧
  n = r.warps ∧ r.grid gx gy gz start.params ∧ r.params start.params ∧
  r.memory start.params start.global ∧ (r.launch gx gy gz start.params).valid

-- true if some grid with more than one block satisfies the launch rule
def launchExists (r : LaunchRule) : Prop :=
  ∃ (gx gy gz n : Nat) (start : Grid gx gy gz n), start.validLaunch r ∧ 1 < gx * gy * gz

-- true if the kernel is race free for any valid launch
def raceFreeFor (r : LaunchRule) (kernel : List Instr) : Prop :=
  ∀ (arith : Arith) (gx gy gz n : Nat) (start : Grid gx gy gz n),
    start.validLaunch r → gridRaceFree arith kernel start

-- true if the kernel is safe for any valid launch
def safeFor (r : LaunchRule) (kernel : List Instr) : Prop :=
  ∀ (arith : Arith) (gx gy gz n : Nat) (start : Grid gx gy gz n),
    start.validLaunch r → gridSafe arith (r.launch gx gy gz start.params) kernel start
