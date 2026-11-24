import DSL.Instructions

-- reads the value of source
def Src.read {w : Nat} (src : Src w) (regs : Reg w → BitVec w) : BitVec w :=
  match src with
  | .reg r => regs r
  | .imm v => v

-- reads the value of MovSrc32 which is just src or special
def MovSrc32.read (src : MovSrc32) (s : LaneState) : BitVec 32 :=
  match src with
  | .src x => x.read s.r32
  | .special x => s.special x

-- signed true for bfe_s32 and false for bfe_u32
-- extract bits [pos, pos + len - 1] from a
def bfe32 (signed : Bool) (a pos len : BitVec 32) : BitVec 32 :=
  -- starting bit position
  let p := (pos &&& 0xff).toNat
  -- number of bits
  let n := (len &&& 0xff).toNat
  -- 32 - p or n
  let keep := min n (32 - p)
  let mask := BitVec.allOnes 32 >>> (32 - keep)
  -- only if signed is true
  let sign := signed && n != 0 && a.getLsbD (min (p + n - 1) 31)
  ((a >>> p) &&& mask) ||| (if sign then ~~~mask else 0)

-- extends 32 bit value to 64 bit value
def wide (signed : Bool) (x : BitVec 32) : BitVec 64 :=
  if signed then x.signExtend 64 else x.setWidth 64

-- reads the list of n registers (regs) in one thread and gives their values
def readRegs {n : Nat} (warp : WarpState) (lane : Fin 32) (regs : Vector Reg32 n) :
    Vector (BitVec 32) n :=
  regs.map (warp lane).r32

-- holds the values ones thread supplies to mma
structure MmaLaneInputs where
  a : Vector (BitVec 32) 4
  b : Vector (BitVec 32) 2
  c : Vector (BitVec 32) 4

-- given ops, warp, and lane, output MmaLaneInputs from above
def MmaOperands.readInputs (ops : MmaOperands) (warp : WarpState) (lane : Fin 32) : MmaLaneInputs where
  a := readRegs warp lane ops.a
  b := readRegs warp lane ops.b
  c := readRegs warp lane ops.c

-- given a, b, c of all 32 threads, outputs 4 output values of a single thread
abbrev MmaFunc := (Fin 32 → MmaLaneInputs) → Fin 32 → Vector (BitVec 32) 4

-- floating point operations
structure Arith where
  mma : MmaFunc
  addRound : BitVec 32 → BitVec 32 → BitVec 32

-- symbolic add, fix order to simulate commutativity
def Arith.addF32 (arith : Arith) (x y : BitVec 32) : BitVec 32 :=
  if x.toNat ≤ y.toNat then arith.addRound x y else arith.addRound y x

-- executes mma, writes outputs to the 4 registers of d in each lane
def stepMma (mma : MmaFunc) (ops : MmaOperands) (before : WarpState) : WarpState :=
  let result := mma (ops.readInputs before) -- read inputs and compute (blackbox) outputs
  fun lane =>
    { before lane with
      r32 := fun reg =>
        match ops.d.finIdxOf? reg with
        -- if reg is d[i], gets output i of thread
        | some i => (result lane)[i]
        -- else keep original value
        | none => (before lane).r32 reg }

-- executes one instruction on the warp, inputs state before and outputs state after
def step (arith : Arith) (instr : Instr) (before : WarpState) : WarpState :=
  -- applies for each lane independently
  let perLane (f : LaneState → LaneState) : WarpState := fun lane => f (before lane)
  match instr with
  -- move
  | Instr.mov_u16 dst src => perLane fun s => s.set16 dst (src.read s.r16)
  | Instr.mov_b32 dst src => perLane fun s => s.set32 dst (src.read s.r32)
  | Instr.mov_u32 dst src => perLane fun s => s.set32 dst (src.read s)
  -- integer arithmetic
  | Instr.add_s32 dst a b => perLane fun s => s.set32 dst (a.read s.r32 + b.read s.r32)
  | Instr.add_s64 dst a b => perLane fun s => s.set64 dst (a.read s.r64 + b.read s.r64)
  | Instr.mul_wide_u32 dst a b => perLane fun s =>
      s.set64 dst (wide false (a.read s.r32) * wide false (b.read s.r32))
  | Instr.mad_wide_u32 dst a b c => perLane fun s =>
      s.set64 dst (wide false (a.read s.r32) * wide false (b.read s.r32) + c.read s.r64)
  | Instr.mad_wide_s32 dst a b c => perLane fun s =>
      s.set64 dst (wide true (a.read s.r32) * wide true (b.read s.r32) + c.read s.r64)
  -- bit operations
  | Instr.and_b32 dst a b => perLane fun s => s.set32 dst (a.read s.r32 &&& b.read s.r32)
  | Instr.or_b32 dst a b => perLane fun s => s.set32 dst (a.read s.r32 ||| b.read s.r32)
  | Instr.xor_b32 dst a b => perLane fun s => s.set32 dst (a.read s.r32 ^^^ b.read s.r32)
  | Instr.shl_b32 dst a b => perLane fun s => s.set32 dst (a.read s.r32 <<< (b.read s.r32).toNat)
  | Instr.bfe_u32 dst a pos len => perLane fun s =>
      s.set32 dst (bfe32 false (a.read s.r32) (pos.read s.r32) (len.read s.r32))
  | Instr.bfe_s32 dst a pos len => perLane fun s =>
      s.set32 dst (bfe32 true (a.read s.r32) (pos.read s.r32) (len.read s.r32))
  -- floating point
  | Instr.add_f32 dst a b => perLane fun s => s.set32 dst (arith.addF32 (a.read s.r32) (b.read s.r32))
  -- all lanes together
  | Instr.mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops => stepMma arith.mma ops before

-- executes a list of instructions in sequence, inputs start state, outputs state after last instruction
def run (arith : Arith) (body : List Instr) (state : WarpState) : WarpState :=
  match body with
  | [] => state
  | instr :: rest => run arith rest (step arith instr state)
