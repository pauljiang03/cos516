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

-- reads the address (value of base reg + offset)
def Addr.read {w : Nat} (addr : Addr w) (regs : Reg w → BitVec w) : BitVec w :=
  regs addr.base + addr.offset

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

-- splits a 16 or 32 bit value into bytes (least significant byte first)
def bytes16 (v : BitVec 16) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8]

def bytes32 (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

-- puts 2 or 4 bytes back together, starting at data[i]
def word16 (data : List (BitVec 8)) (i : Nat) : BitVec 16 :=
  data.getD (i + 1) 0 ++ data.getD i 0

def word32 (data : List (BitVec 8)) (i : Nat) : BitVec 32 :=
  data.getD (i + 3) 0 ++ data.getD (i + 2) 0 ++ data.getD (i + 1) 0 ++ data.getD i 0

-- reads 32 bit value from memory (4 addr)
def Mem.read32 {w : Nat} (m : Mem w) (addr : BitVec w) : BitVec 32 :=
  word32 (m.readBytes addr 4) 0

-- cp.async gives two accesses, one for src and one for dst
inductive AccessKind where
  | load
  | store
  | copyLoad -- read from global memory
  | copyStore -- dst in shared memory while the copy is incomplete
  deriving DecidableEq

-- one memory access of one lane
structure Access where
  kind : AccessKind
  range : Range
  align : Nat -- address must be a multiple of align
  data : List (BitVec 8) -- bytes read or written

-- true for a store or the dst of a cp.async
def Access.write (a : Access) : Bool :=
  match a.kind with
  | AccessKind.load => false
  | AccessKind.store => true
  | AccessKind.copyLoad => false
  | AccessKind.copyStore => true

-- true for either access of a cp.async
def Access.async (a : Access) : Bool :=
  match a.kind with
  | AccessKind.load => false
  | AccessKind.store => false
  | AccessKind.copyLoad => true
  | AccessKind.copyStore => true

-- makes a store of data to r
def Access.store (r : Range) (align : Nat) (data : List (BitVec 8)) : Access :=
  { kind := AccessKind.store, range := r, align := align, data := data }

-- reads the bytes in r from shared or global memory
def State.read (s : State) (r : Range) : List (BitVec 8) :=
  match r with
  | Range.shared addr size => s.shared.readBytes addr size
  | Range.global addr size => s.global.readBytes addr size

-- makes a load with the bytes read from r
def State.load (s : State) (r : Range) (align : Nat) : Access :=
  { kind := AccessKind.load, range := r, align := align, data := s.read r }

-- only store changes memory (wait_group makes a store for each copy it completes)
def State.apply (s : State) (a : Access) : State :=
  match a.kind, a.range with
  | AccessKind.store, Range.shared addr _ => { s with shared := s.shared.writeBytes addr a.data }
  | AccessKind.store, Range.global addr _ => { s with global := s.global.writeBytes addr a.data }
  | _, _ => s

-- records where cp.async will write the 16 bytes
def AsyncCopy.issue (c : AsyncCopy) : Access :=
  { kind := AccessKind.copyStore, range := Range.shared c.dst 16, align := 16, data := c.data.toList }

-- store that writes the 16 bytes when wait_group completes the copy
def AsyncCopy.complete (c : AsyncCopy) : Access :=
  Access.store (Range.shared c.dst 16) 1 c.data.toList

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

-- true if all exponent bits are 1 and the mantissa is nonzero
def isNaN32 (x : BitVec 32) : Prop :=
  x.extractLsb' 23 8 = 255#8 ∧ x.extractLsb' 0 23 ≠ 0#23

def isNaN16 (x : BitVec 16) : Prop :=
  x.extractLsb' 10 5 = 31#5 ∧ x.extractLsb' 0 10 ≠ 0#10

-- floating point operations (uninterpreted)
structure Arith where
  mma : MmaFunc
  addRound : BitVec 32 → BitVec 32 → BitVec 32
  cvtF16 : BitVec 32 → BitVec 16
  addRound16 : BitVec 16 → BitVec 16 → BitVec 16
  subF32 : BitVec 32 → BitVec 32 → BitVec 32
  mulF32 : BitVec 32 → BitVec 32 → BitVec 32
  maxF32 : BitVec 32 → BitVec 32 → BitVec 32
  divF32 : BitVec 32 → BitVec 32 → BitVec 32
  fmaF32 : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32
  ex2F32 : BitVec 32 → BitVec 32
  cvtF32 : BitVec 16 → BitVec 32
  -- can switch the two inputs to mul and max, and the two factors in fma
  mulComm : ∀ x y, mulF32 x y = mulF32 y x
  maxComm : ∀ x y, maxF32 x y = maxF32 y x
  fmaComm : ∀ x y z, fmaF32 x y z = fmaF32 y x z
  -- properties of the floating point operations when x is not NaN
  mulOne : ∀ x, ¬ isNaN32 x → mulF32 x 0x3F800000#32 = x
  addNegZero : ∀ x, ¬ isNaN32 x → addRound x 0x80000000#32 = x ∧ addRound 0x80000000#32 x = x
  subZero : ∀ x, ¬ isNaN32 x → subF32 x 0#32 = x
  maxSelf : ∀ x, ¬ isNaN32 x → maxF32 x x = x
  cvtRound : ∀ x, ¬ isNaN16 x → cvtF16 (cvtF32 x) = x

-- symbolic add, fix order to simulate commutativity
def Arith.addF32 (arith : Arith) (x y : BitVec 32) : BitVec 32 :=
  if x.toNat ≤ y.toNat then arith.addRound x y else arith.addRound y x

-- symbolic add, fix order to simulate commutativity
def Arith.addF16 (arith : Arith) (x y : BitVec 16) : BitVec 16 :=
  if x.toNat ≤ y.toNat then arith.addRound16 x y else arith.addRound16 y x

-- adds two f16x2 values, upper together and lower together
-- x = [ x_upper | x_lower ]
-- y = [ y_upper | y_lower ]
-- result = [ x_upper + y_upper | x_lower + y_lower ]
def Arith.addF16x2 (arith : Arith) (x y : BitVec 32) : BitVec 32 :=
  arith.addF16 (x.extractLsb' 16 16) (y.extractLsb' 16 16) ++
    arith.addF16 (x.extractLsb' 0 16) (y.extractLsb' 0 16)

-- executes mma, writes outputs to the 4 registers of d in each lane
def stepMma (mma : MmaFunc) (ops : MmaOperands) (before : WarpState) : WarpState :=
  let result := mma (ops.readInputs before) -- read inputs and compute (uninterpreted) outputs
  fun lane =>
    { before lane with
      r32 := fun reg =>
        match ops.d.finIdxOf? reg with
        -- if reg is d[i], gets output i of thread
        | some i => (result lane)[i]
        -- else keep original value
        | none => (before lane).r32 reg }

-- atomic add (read, add, write at once) for one warp, each active lane adds src into global memory at its address
-- dst of the lane gets the value that was in memory before its add
def atomAddWarp (arith : Arith) (active : Fin 32 → Bool) (dst : Reg32) (addr : Addr 64) (src : Src32)
    (before : WarpState) (mem : GlobalMem) : WarpState × GlobalMem :=
  (List.finRange 32).foldl
    (fun acc lane =>
      if active lane then
        let a := addr.read (before lane).r64
        let old := acc.2.read32 a
        (fun l => if l = lane then (acc.1 l).set32 dst old else acc.1 l,
          acc.2.writeBytes a (bytes32 (arith.addF16x2 old (src.read (before lane).r32))))
      else acc)
    (before, mem)

-- gives number of the lane that a lane reads from in shfl.sync.bfly
def shflBflyLane (lane : Fin 32) (b c : BitVec 32) : Fin 32 :=
  let l := BitVec.ofNat 5 lane.val
  let bval := b.extractLsb' 0 5
  let cval := c.extractLsb' 0 5
  let segmask := c.extractLsb' 8 5
  let maxLane := (l &&& segmask) ||| (cval &&& ~~~segmask)
  let j := l ^^^ bval
  if j ≤ maxLane then Fin.ofNat 32 j.toNat else lane

-- executes the shuffle for one warp
-- for each lane, find the lane to read from, read a there, and writes that value into lane's own dst
def stepShflBfly (dst : Reg32) (a b c : Src32) (before : WarpState) : WarpState :=
  fun lane =>
    let s := before lane
    s.set32 dst (a.read (before (shflBflyLane lane (b.read s.r32) (c.read s.r32))).r32)

-- ldmatrix ... x4 loads 4 small matrices from shared memory
-- each matrix has 8 rows and each row has 8 elements of 16 bits
-- 32 rows and each warp has 32 lanes (each lane gives the address of one row)

-- gives the address in shared memory of one row of one matrix that ldmatrix loads
def ldmatrixRowAddr (addr : Addr 32) (warp : WarpState) (k i : Nat) : BitVec 32 :=
  addr.read (warp (Fin.ofNat 32 (8 * k + i))).r32

-- reads up to 16 bytes from global memory (srcSize can be 0)
def copySource (src : Addr 64) (srcSize : Src32) (state : State) (lane : Fin 32) : Access :=
  let s := state.warp lane
  let r := Range.global (src.read s.r64) (min (srcSize.read s.r32).toNat 16)
  { kind := AccessKind.copyLoad, range := r, align := 16, data := state.read r }

-- creates the AsyncCopy for one lane that executes a cp.async
-- if srcSize is less than 16, fill the rest with 0s
def startCopy (dst : Addr 32) (src : Addr 64) (srcSize : Src32) (state : State) (lane : Fin 32) : AsyncCopy where
  dst := dst.read (state.warp lane).r32
  data := Vector.ofFn fun i : Fin 16 => (copySource src srcSize state lane).data.getD i.val 0

-- one load of 16 bytes for each row of each of the 4 matrices
def ldmatrixAccesses (addr : Addr 32) (state : State) : List Access :=
  (List.range 4).flatMap fun k =>
    (List.range 8).map fun i => state.load (Range.shared (ldmatrixRowAddr addr state.warp k i) 16) 16

-- list of memory accesses for one active lane (after removing guards)
def Instr.accesses (arith : Arith) (instr : Instr) (state : State) (lane : Fin 32) : List Access :=
  let s := state.warp lane
  match instr with
  | Instr.ld_shared_v4_b32 _ addr => [state.load (Range.shared (addr.read s.r32) 16) 16]
  | Instr.st_shared_v4_b32 addr src =>
      [Access.store (Range.shared (addr.read s.r32) 16) 16 (src.toList.flatMap fun r => bytes32 (s.r32 r))]
  | Instr.st_global_v4_b32 addr src =>
      [Access.store (Range.global (addr.read s.r64) 16) 16 (src.toList.flatMap fun r => bytes32 (s.r32 r))]
  | Instr.ldmatrix_sync_aligned_m8n8_x4_shared_b16 _ addr => ldmatrixAccesses addr state
  | Instr.ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 _ addr => ldmatrixAccesses addr state
  | Instr.atom_global_gpu_acq_rel_add_noftz_f16x2 _ addr src =>
      let r := Range.global (addr.read s.r64) 4
      [state.load r 4,
        Access.store r 4 (bytes32 (arith.addF16x2 (state.global.read32 (addr.read s.r64)) (src.read s.r32)))]
  | Instr.ld_global_b16 _ addr => [state.load (Range.global (addr.read s.r64) 2) 2]
  | Instr.ld_global_b32 _ addr => [state.load (Range.global (addr.read s.r64) 4) 4]
  | Instr.ld_global_v4_b32 _ addr => [state.load (Range.global (addr.read s.r64) 16) 16]
  | Instr.ld_shared_v2_b32 _ addr => [state.load (Range.shared (addr.read s.r32) 8) 8]
  | Instr.st_shared_b32 addr src =>
      [Access.store (Range.shared (addr.read s.r32) 4) 4 (bytes32 (src.read s.r32))]
  | Instr.st_shared_v2_b32 addr src =>
      [Access.store (Range.shared (addr.read s.r32) 8) 8 (src.toList.flatMap fun r => bytes32 (s.r32 r))]
  | Instr.st_shared_v4_b16 addr src =>
      [Access.store (Range.shared (addr.read s.r32) 8) 8 (src.toList.flatMap fun r => bytes16 (s.r16 r))]
  | Instr.cp_async_cg_shared_global dst src srcSize =>
      [copySource src srcSize state lane, (startCopy dst src srcSize state lane).issue]
  | Instr.cp_async_wait_group n => ((state.async lane).done n).map AsyncCopy.complete
  | _ => []

-- gives all bytes read by the lane in order of the accesses
def Instr.loaded (arith : Arith) (instr : Instr) (state : State) (lane : Fin 32) : List (BitVec 8) :=
  ((instr.accesses arith state lane).filter fun a => !a.write).flatMap Access.data

-- gets the stores of all active lanes from the state before the instruction
-- applies them in order of lane number
def stepStores (arith : Arith) (active : Fin 32 → Bool) (instr : Instr) (before : State) : State :=
  (List.finRange 32).foldl
    (fun s lane => if active lane then (instr.accesses arith before lane).foldl State.apply s else s) before

-- gives the 32 bit value that one lane gets from one of the 4 matrices (2 elements per matrix per lane)
def ldmatrixValue (trans : Bool) (loaded : List (BitVec 8)) (lane : Fin 32) (k : Nat) : BitVec 32 :=
  -- lanes are in 8 sets of 4 (each lane holds 2 elements per matrix)
  -- one set holds one row of a matrix or one column with trans
  let g := lane.val / 4
  let t := lane.val % 4
  -- with trans, the two elements are in column g of two consecutive rows
  if trans then
    let lo := word16 loaded (16 * (8 * k + 2 * t) + 2 * g)
    let hi := word16 loaded (16 * (8 * k + 2 * t + 1) + 2 * g)
    hi ++ lo
  else
    -- else the two elements are next to each other in row g
    word32 loaded (16 * (8 * k + g) + 4 * t)

-- executes one ldmatrix on the warp, for each lane writes 4 values into 4 dst registers
-- one value from each matrix
def stepLdmatrix (trans : Bool) (dst : Vector Reg32 4) (loaded : Fin 32 → List (BitVec 8))
    (before : WarpState) : WarpState :=
  fun lane =>
    let s0 := (before lane).set32 dst[0] (ldmatrixValue trans (loaded lane) lane 0)
    let s1 := s0.set32 dst[1] (ldmatrixValue trans (loaded lane) lane 1)
    let s2 := s1.set32 dst[2] (ldmatrixValue trans (loaded lane) lane 2)
    s2.set32 dst[3] (ldmatrixValue trans (loaded lane) lane 3)

-- lanes that execute the instruction (active) get state after, else keep state before
def onActive {α : Type} (active : Fin 32 → Bool) (before after : Fin 32 → α) : Fin 32 → α :=
  fun lane => if active lane then after lane else before lane

-- executes one instruction on the active lanes of the warp, inputs state before and outputs state after
def stepActive (arith : Arith) (active : Fin 32 → Bool) (instr : Instr) (before : State) : State :=
  -- applies for each active lane independently
  let perLane (f : LaneState → LaneState) : State :=
    { before with warp := onActive active before.warp fun lane => f (before.warp lane) }
  -- gives f the registers of the lane and the bytes it loaded
  let load (f : LaneState → List (BitVec 8) → LaneState) : State :=
    { before with
      warp := onActive active before.warp fun lane => f (before.warp lane) (instr.loaded arith before lane) }
  match instr with
  -- move
  | Instr.mov_u16 dst src => perLane fun s => s.set16 dst (src.read s.r16)
  | Instr.mov_b32 dst src => perLane fun s => s.set32 dst (src.read s.r32)
  | Instr.mov_u32 dst src => perLane fun s => s.set32 dst (src.read s)
  | Instr.mov_b16 dst src => perLane fun s => s.set16 dst (src.read s.r16)
  | Instr.mov_b32_pack dst src => perLane fun s => s.set32 dst (s.r16 src[1] ++ s.r16 src[0])
  | Instr.mov_b32_unpack dst src => perLane fun s =>
      let v := src.read s.r32
      (s.set16 dst[0] (v.extractLsb' 0 16)).set16 dst[1] (v.extractLsb' 16 16)
  | Instr.mov_b32_global_smem dst => perLane fun s => s.set32 dst 0
  -- integer arithmetic
  | Instr.add_s32 dst a b => perLane fun s => s.set32 dst (a.read s.r32 + b.read s.r32)
  | Instr.add_s64 dst a b => perLane fun s => s.set64 dst (a.read s.r64 + b.read s.r64)
  | Instr.mul_wide_u32 dst a b => perLane fun s =>
      s.set64 dst (wide false (a.read s.r32) * wide false (b.read s.r32))
  | Instr.mad_wide_u32 dst a b c => perLane fun s =>
      s.set64 dst (wide false (a.read s.r32) * wide false (b.read s.r32) + c.read s.r64)
  | Instr.mad_wide_s32 dst a b c => perLane fun s =>
      s.set64 dst (wide true (a.read s.r32) * wide true (b.read s.r32) + c.read s.r64)
  | Instr.sub_s32 dst a b => perLane fun s => s.set32 dst (a.read s.r32 - b.read s.r32)
  | Instr.mul_lo_s32 dst a b => perLane fun s => s.set32 dst (a.read s.r32 * b.read s.r32)
  | Instr.mad_lo_s32 dst a b c => perLane fun s =>
      s.set32 dst (a.read s.r32 * b.read s.r32 + c.read s.r32)
  | Instr.mul_wide_s32 dst a b => perLane fun s =>
      s.set64 dst (wide true (a.read s.r32) * wide true (b.read s.r32))
  | Instr.div_s32 dst a b => perLane fun s => s.set32 dst ((a.read s.r32).sdiv (b.read s.r32))
  | Instr.rem_s32 dst a b => perLane fun s => s.set32 dst ((a.read s.r32).srem (b.read s.r32))
  | Instr.min_s32 dst a b => perLane fun s =>
      s.set32 dst (if (a.read s.r32).slt (b.read s.r32) then a.read s.r32 else b.read s.r32)
  | Instr.cvt_s64_s32 dst a => perLane fun s => s.set64 dst (wide true (a.read s.r32))
  | Instr.cvt_u64_u32 dst a => perLane fun s => s.set64 dst (wide false (a.read s.r32))
  | Instr.mul_hi_s32 dst a b => perLane fun s =>
      s.set32 dst ((wide true (a.read s.r32) * wide true (b.read s.r32)).extractLsb' 32 32)
  -- bit operations
  | Instr.and_b32 dst a b => perLane fun s => s.set32 dst (a.read s.r32 &&& b.read s.r32)
  | Instr.or_b32 dst a b => perLane fun s => s.set32 dst (a.read s.r32 ||| b.read s.r32)
  | Instr.xor_b32 dst a b => perLane fun s => s.set32 dst (a.read s.r32 ^^^ b.read s.r32)
  | Instr.shl_b32 dst a b => perLane fun s => s.set32 dst (a.read s.r32 <<< (b.read s.r32).toNat)
  | Instr.shl_b64 dst a b => perLane fun s => s.set64 dst (a.read s.r64 <<< (b.read s.r32).toNat)
  | Instr.shr_s32 dst a b => perLane fun s =>
      s.set32 dst ((a.read s.r32).sshiftRight (b.read s.r32).toNat)
  | Instr.shr_u32 dst a b => perLane fun s => s.set32 dst (a.read s.r32 >>> (b.read s.r32).toNat)
  | Instr.bfe_u32 dst a pos len => perLane fun s =>
      s.set32 dst (bfe32 false (a.read s.r32) (pos.read s.r32) (len.read s.r32))
  | Instr.bfe_s32 dst a pos len => perLane fun s =>
      s.set32 dst (bfe32 true (a.read s.r32) (pos.read s.r32) (len.read s.r32))
  -- floating point
  | Instr.add_f32 dst a b => perLane fun s => s.set32 dst (arith.addF32 (a.read s.r32) (b.read s.r32))
  | Instr.cvt_rn_f16_f32 dst a => perLane fun s => s.set16 dst (arith.cvtF16 (a.read s.r32))
  | Instr.sub_f32 dst a b => perLane fun s => s.set32 dst (arith.subF32 (a.read s.r32) (b.read s.r32))
  | Instr.mul_f32 dst a b => perLane fun s => s.set32 dst (arith.mulF32 (a.read s.r32) (b.read s.r32))
  | Instr.max_f32 dst a b => perLane fun s => s.set32 dst (arith.maxF32 (a.read s.r32) (b.read s.r32))
  | Instr.div_full_f32 dst a b => perLane fun s => s.set32 dst (arith.divF32 (a.read s.r32) (b.read s.r32))
  | Instr.fma_rn_f32 dst a b c => perLane fun s =>
      s.set32 dst (arith.fmaF32 (a.read s.r32) (b.read s.r32) (c.read s.r32))
  | Instr.ex2_approx_ftz_f32 dst a => perLane fun s => s.set32 dst (arith.ex2F32 (a.read s.r32))
  | Instr.cvt_f32_f16 dst a => perLane fun s => s.set32 dst (arith.cvtF32 (a.read s.r16))
  | Instr.cvt_rn_f16x2_f32 dst a b => perLane fun s =>
      s.set32 dst (arith.cvtF16 (a.read s.r32) ++ arith.cvtF16 (b.read s.r32))
  -- all lanes together
  | Instr.mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops =>
      { before with warp := onActive active before.warp (stepMma arith.mma ops before.warp) }
  -- memory
  | Instr.ld_shared_v4_b32 dst _ => load fun s d =>
      let s0 := s.set32 dst[0] (word32 d 0)
      let s1 := s0.set32 dst[1] (word32 d 4)
      let s2 := s1.set32 dst[2] (word32 d 8)
      s2.set32 dst[3] (word32 d 12)
  | Instr.st_shared_v4_b32 _ _ => stepStores arith active instr before
  | Instr.st_global_v4_b32 _ _ => stepStores arith active instr before
  | Instr.ldmatrix_sync_aligned_m8n8_x4_shared_b16 dst _ =>
      { before with warp := onActive active before.warp (stepLdmatrix false dst (instr.loaded arith before) before.warp) }
  | Instr.ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 dst _ =>
      { before with warp := onActive active before.warp (stepLdmatrix true dst (instr.loaded arith before) before.warp) }
  | Instr.atom_global_gpu_acq_rel_add_noftz_f16x2 dst addr src =>
      let r := atomAddWarp arith active dst addr src before.warp before.global
      { before with warp := r.1, global := r.2 }
  | Instr.ld_global_b16 dst _ => load fun s d => s.set16 dst (word16 d 0)
  | Instr.ld_global_b32 dst _ => load fun s d => s.set32 dst (word32 d 0)
  | Instr.ld_global_v4_b32 dst _ => load fun s d =>
      let s0 := s.set32 dst[0] (word32 d 0)
      let s1 := s0.set32 dst[1] (word32 d 4)
      let s2 := s1.set32 dst[2] (word32 d 8)
      s2.set32 dst[3] (word32 d 12)
  | Instr.ld_shared_v2_b32 dst _ => load fun s d =>
      (s.set32 dst[0] (word32 d 0)).set32 dst[1] (word32 d 4)
  | Instr.st_shared_b32 _ _ => stepStores arith active instr before
  | Instr.st_shared_v2_b32 _ _ => stepStores arith active instr before
  | Instr.st_shared_v4_b16 _ _ => stepStores arith active instr before
  -- warp shuffle
  | Instr.shfl_sync_bfly_b32 dst a b c _ =>
      { before with warp := onActive active before.warp (stepShflBfly dst a b c before.warp) }
  -- async copy
  | Instr.cp_async_cg_shared_global dst src srcSize =>
      { before with
        async := onActive active before.async fun lane =>
          (before.async lane).add (startCopy dst src srcSize before lane) }
  | Instr.cp_async_commit_group =>
      { before with async := onActive active before.async fun lane => (before.async lane).commit }
  -- write the completed copies to shared memory and remove them from each active lane
  | Instr.cp_async_wait_group n =>
      { stepStores arith active instr before with
        async := onActive active before.async fun lane => (before.async lane).wait n }
  -- parameters
  | Instr.ld_param_b32 dst param => perLane fun s => s.set32 dst (before.params.b32 param)
  | Instr.ld_param_b64 dst param => perLane fun s => s.set64 dst (before.params.b64 param)
  -- predicates
  | Instr.setp_lt_s32 dst a b => perLane fun s => s.setPred dst ((a.read s.r32).slt (b.read s.r32))
  | Instr.setp_gt_s32 dst a b => perLane fun s => s.setPred dst ((b.read s.r32).slt (a.read s.r32))
  | Instr.setp_ne_b32 dst a b => perLane fun s => s.setPred dst (a.read s.r32 != b.read s.r32)
  | Instr.setp_eq_b32 dst a b => perLane fun s => s.setPred dst (a.read s.r32 == b.read s.r32)
  | Instr.and_pred dst a b => perLane fun s => s.setPred dst (s.pred a && s.pred b)
  | Instr.selp_b32 dst a b c => perLane fun s =>
      s.set32 dst (if s.pred c then a.read s.r32 else b.read s.r32)
  -- guard
  | Instr.guard p instr =>
      stepActive arith (fun lane => active lane && (before.warp lane).pred p) instr before
  | Instr.guard_not p instr =>
      stepActive arith (fun lane => active lane && !(before.warp lane).pred p) instr before
  -- control flow
  | Instr.label _ => before
  | Instr.bra _ => before
  | Instr.bra_uni _ => before
  | Instr.ret => before
  | Instr.bar_sync _ => before

-- executes one instruction on the warp, inputs state before and outputs after (all lanes active)
def step (arith : Arith) (instr : Instr) (before : State) : State :=
  stepActive arith (fun _ => true) instr before

-- true if instr is "label" l
def Instr.isLabel (l : Label) (instr : Instr) : Bool :=
  match instr with
  | Instr.label l' => l' = l
  | _ => false

-- position of l that bra jumps to
def findLabel (kernel : List Instr) (l : Label) : Option Nat :=
  kernel.findIdx? (Instr.isLabel l)

-- instruction without guards
def Instr.core (instr : Instr) : Instr :=
  match instr with
  | Instr.guard _ inner => inner.core
  | Instr.guard_not _ inner => inner.core
  | _ => instr

-- active lanes where all guards of the instruction are true
def Instr.lanes (instr : Instr) (warp : WarpState) (active : Fin 32 → Bool) : Fin 32 → Bool :=
  match instr with
  | Instr.guard p inner => inner.lanes warp fun lane => active lane && (warp lane).pred p
  | Instr.guard_not p inner => inner.lanes warp fun lane => active lane && !(warp lane).pred p
  | _ => active

-- some true if all lanes active, some false if no lane active, none if lanes do not agree
def agree (active : Fin 32 → Bool) : Option Bool :=
  if (List.finRange 32).all active then some true
  else if (List.finRange 32).all (fun lane => !active lane) then some false
  else none

inductive Control where
  | next -- go to next instruction
  | jump (target : Label) -- go to label (bra)
  | stop -- end of kernel (ret)
  | sync -- wait at barrier (bar.sync)

-- provides Control for an instruction
def Instr.control (instr : Instr) (warp : WarpState) : Option Control :=
  match instr.core with
  -- jump if all lanes take the branch, next if no lane takes it, else none
  | Instr.bra target =>
      (agree (instr.lanes warp fun _ => true)).map fun go =>
        if go then Control.jump target else Control.next
  -- same as bra (only for 1:1 with PTX)
  | Instr.bra_uni target =>
      (agree (instr.lanes warp fun _ => true)).map fun go =>
        if go then Control.jump target else Control.next
  -- stop if all lanes ret, next if no lane returns, else none
  | Instr.ret =>
      (agree (instr.lanes warp fun _ => true)).map fun go =>
        if go then Control.stop else Control.next
  -- sync if all lanes reach barrier, next if no lane reaches, else none
  | Instr.bar_sync _ =>
      (agree (instr.lanes warp fun _ => true)).map fun go =>
        if go then Control.sync else Control.next
  -- next if all lanes executes or no lane executes, else none (mma and ldmatrix)
  | Instr.mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 _ =>
      (agree (instr.lanes warp fun _ => true)).map fun _ => Control.next
  | Instr.ldmatrix_sync_aligned_m8n8_x4_shared_b16 _ _ =>
      (agree (instr.lanes warp fun _ => true)).map fun _ => Control.next
  | Instr.ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 _ _ =>
      (agree (instr.lanes warp fun _ => true)).map fun _ => Control.next
  -- next if all lanes execute (and mask is all 1s), next if no lane executes, else none
  | Instr.shfl_sync_bfly_b32 _ _ _ _ mask =>
      match agree (instr.lanes warp fun _ => true) with
      | some true =>
          if (List.finRange 32).all fun lane => mask.read (warp lane).r32 == BitVec.allOnes 32
          then some Control.next else none
      | some false => some Control.next
      | none => none
  -- all instructions go next
  | _ => some Control.next
