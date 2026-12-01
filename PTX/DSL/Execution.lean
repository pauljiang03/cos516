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

-- writes 4 values of 32 bits into memory for one thread
def storeV4 {w : Nat} (mem : Mem w) (addr : BitVec w) (vals : Vector (BitVec 32) 4) : Mem w :=
  let m0 := mem.write32 addr vals[0]
  let m1 := m0.write32 (addr + 4) vals[1]
  let m2 := m1.write32 (addr + 8) vals[2]
  m2.write32 (addr + 12) vals[3]

-- creates new mem, calls storeV4 for each of its lanes that are "active"
def storeWarp {w : Nat} (active : Fin 32 → Bool) (warp : WarpState) (addrOf : LaneState → BitVec w)
    (src : Vector Reg32 4) (mem : Mem w) : Mem w :=
  (List.finRange 32).foldl
    (fun m lane => if active lane then storeV4 m (addrOf (warp lane)) (readRegs warp lane src) else m) mem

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
          acc.2.write32 a (arith.addF16x2 old (src.read (before lane).r32)))
      else acc)
    (before, mem)

-- creates new mem, calls "write" for each of its active lanes
def storeLanes {w : Nat} (active : Fin 32 → Bool) (warp : WarpState)
    (write : LaneState → Mem w → Mem w) (mem : Mem w) : Mem w :=
  (List.finRange 32).foldl (fun m lane => if active lane then write (warp lane) m else m) mem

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

-- gives the 32 bit value that one lane gets from one of the 4 matrices (2 elements per matrix per lane)
def ldmatrixValue (trans : Bool) (addr : Addr 32) (shared : SharedMem) (warp : WarpState)
    (lane : Fin 32) (k : Nat) : BitVec 32 :=
  -- lanes are in 8 sets of 4 (each lane holds 2 elements per matrix)
  -- one set holds one row of a matrix or one column with trans
  let g := lane.val / 4
  let t := lane.val % 4
  if trans then
    let lo := shared.read16 (ldmatrixRowAddr addr warp k (2 * t) + BitVec.ofNat 32 (2 * g))
    let hi := shared.read16 (ldmatrixRowAddr addr warp k (2 * t + 1) + BitVec.ofNat 32 (2 * g))
    hi ++ lo
  else
    shared.read32 (ldmatrixRowAddr addr warp k g + BitVec.ofNat 32 (4 * t))

-- executes one ldmatrix on the warp, for each lane writes 4 values into 4 dst registers
-- one value from each matrix
def stepLdmatrix (trans : Bool) (dst : Vector Reg32 4) (addr : Addr 32) (shared : SharedMem)
    (before : WarpState) : WarpState :=
  fun lane =>
    let s0 := (before lane).set32 dst[0] (ldmatrixValue trans addr shared before lane 0)
    let s1 := s0.set32 dst[1] (ldmatrixValue trans addr shared before lane 1)
    let s2 := s1.set32 dst[2] (ldmatrixValue trans addr shared before lane 2)
    s2.set32 dst[3] (ldmatrixValue trans addr shared before lane 3)

-- creates the AsyncCopy for one lane that executes a cp.async
def startCopy (dst : Addr 32) (src : Addr 64) (srcSize : Src32) (global : GlobalMem)
    (s : LaneState) : AsyncCopy :=
  AsyncCopy.start global (dst.read s.r32) (src.read s.r64) (srcSize.read s.r32)

-- writes the copies of all 32 lanes into shared memory and gives the new shared memory
-- used to write cp.async.wait_group
def writeCopies (copies : Fin 32 → List AsyncCopy) (shared : SharedMem) : SharedMem :=
  (List.finRange 32).foldl (fun m lane => (copies lane).foldl (fun m c => c.write m) m) shared

-- lanes that execute the instruction (active) get state after, else keep state before
def onActive {α : Type} (active : Fin 32 → Bool) (before after : Fin 32 → α) : Fin 32 → α :=
  fun lane => if active lane then after lane else before lane

-- executes one instruction on the active lanes of the warp, inputs state before and outputs state after
def stepActive (arith : Arith) (active : Fin 32 → Bool) (instr : Instr) (before : State) : State :=
  -- applies for each active lane independently
  let perLane (f : LaneState → LaneState) : State :=
    { before with warp := onActive active before.warp fun lane => f (before.warp lane) }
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
  | Instr.ld_shared_v4_b32 dst addr => perLane fun s =>
      let a := addr.read s.r32
      let s0 := s.set32 dst[0] (before.shared.read32 a)
      let s1 := s0.set32 dst[1] (before.shared.read32 (a + 4))
      let s2 := s1.set32 dst[2] (before.shared.read32 (a + 8))
      s2.set32 dst[3] (before.shared.read32 (a + 12))
  | Instr.st_shared_v4_b32 addr src =>
      { before with
        shared := storeWarp active before.warp (fun s => addr.read s.r32) src before.shared }
  | Instr.st_global_v4_b32 addr src =>
      { before with
        global := storeWarp active before.warp (fun s => addr.read s.r64) src before.global }
  | Instr.ldmatrix_sync_aligned_m8n8_x4_shared_b16 dst addr =>
      { before with warp := onActive active before.warp (stepLdmatrix false dst addr before.shared before.warp) }
  | Instr.ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 dst addr =>
      { before with warp := onActive active before.warp (stepLdmatrix true dst addr before.shared before.warp) }
  | Instr.atom_global_gpu_acq_rel_add_noftz_f16x2 dst addr src =>
      let r := atomAddWarp arith active dst addr src before.warp before.global
      { before with warp := r.1, global := r.2 }
  | Instr.ld_global_b16 dst addr => perLane fun s => s.set16 dst (before.global.read16 (addr.read s.r64))
  | Instr.ld_global_b32 dst addr => perLane fun s => s.set32 dst (before.global.read32 (addr.read s.r64))
  | Instr.ld_global_v4_b32 dst addr => perLane fun s =>
      let a := addr.read s.r64
      let s0 := s.set32 dst[0] (before.global.read32 a)
      let s1 := s0.set32 dst[1] (before.global.read32 (a + 4))
      let s2 := s1.set32 dst[2] (before.global.read32 (a + 8))
      s2.set32 dst[3] (before.global.read32 (a + 12))
  | Instr.ld_shared_v2_b32 dst addr => perLane fun s =>
      let a := addr.read s.r32
      (s.set32 dst[0] (before.shared.read32 a)).set32 dst[1] (before.shared.read32 (a + 4))
  | Instr.st_shared_b32 addr src =>
      { before with
        shared := storeLanes active before.warp
          (fun s m => m.write32 (addr.read s.r32) (src.read s.r32)) before.shared }
  | Instr.st_shared_v2_b32 addr src =>
      { before with
        shared := storeLanes active before.warp
          (fun s m => (m.write32 (addr.read s.r32) (s.r32 src[0])).write32 (addr.read s.r32 + 4) (s.r32 src[1]))
          before.shared }
  | Instr.st_shared_v4_b16 addr src =>
      { before with
        shared := storeLanes active before.warp
          (fun s m =>
            let a := addr.read s.r32
            let m0 := m.write16 a (s.r16 src[0])
            let m1 := m0.write16 (a + 2) (s.r16 src[1])
            let m2 := m1.write16 (a + 4) (s.r16 src[2])
            m2.write16 (a + 6) (s.r16 src[3]))
          before.shared }
  -- warp shuffle
  | Instr.shfl_sync_bfly_b32 dst a b c _ =>
      { before with warp := onActive active before.warp (stepShflBfly dst a b c before.warp) }
  -- async copy
  | Instr.cp_async_cg_shared_global dst src srcSize =>
      { before with
        async := onActive active before.async fun lane =>
          (before.async lane).add (startCopy dst src srcSize before.global (before.warp lane)) }
  | Instr.cp_async_commit_group =>
      { before with async := onActive active before.async fun lane => (before.async lane).commit }
  | Instr.cp_async_wait_group n =>
      { before with
        shared := writeCopies (onActive active (fun _ => []) fun lane => (before.async lane).done n) before.shared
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
