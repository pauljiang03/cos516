-- input address of w bits, output byte at that address
abbrev Mem (w : Nat) := BitVec w → BitVec 8

-- 32 bit address
abbrev SharedMem := Mem 32

-- 64 bit address
abbrev GlobalMem := Mem 64

-- creates new mem, same as m, except byte at addr is v
def Mem.write8 {w : Nat} (m : Mem w) (addr : BitVec w) (v : BitVec 8) : Mem w :=
  fun a => if a = addr then v else m a

-- reads 32 bit value from memory (4 addr)
def Mem.read32 {w : Nat} (m : Mem w) (addr : BitVec w) : BitVec 32 :=
  m (addr + 3) ++ m (addr + 2) ++ m (addr + 1) ++ m addr

-- reads 16 bit value from memory (2 addr)
def Mem.read16 {w : Nat} (m : Mem w) (addr : BitVec w) : BitVec 16 :=
  m (addr + 1) ++ m addr

-- creates new mem, writes 32 bit value into memory (4 bytes, addr to addr + 3)
def Mem.write32 {w : Nat} (m : Mem w) (addr : BitVec w) (v : BitVec 32) : Mem w :=
  let m0 := m.write8 addr (v.extractLsb' 0 8)
  let m1 := m0.write8 (addr + 1) (v.extractLsb' 8 8)
  let m2 := m1.write8 (addr + 2) (v.extractLsb' 16 8)
  m2.write8 (addr + 3) (v.extractLsb' 24 8)

-- creates new mem, write 16 bit value into memory (2 bytes, addr to addr + 1)
def Mem.write16 {w : Nat} (m : Mem w) (addr : BitVec w) (v : BitVec 16) : Mem w :=
  (m.write8 addr (v.extractLsb' 0 8)).write8 (addr + 1) (v.extractLsb' 8 8)

-- 16 bytes and the shared mem address that they are to be written to
structure AsyncCopy where
  dst : BitVec 32
  data : Vector (BitVec 8) 16

-- reads bytes from global memory and puts them, with destination, into AsyncCopy
def AsyncCopy.start (global : GlobalMem) (dst : BitVec 32) (src : BitVec 64)
    (srcSize : BitVec 32) : AsyncCopy where
  dst := dst
  data := Vector.ofFn fun i : Fin 16 =>
    if i.val < srcSize.toNat then global (src + BitVec.ofNat 64 i.val) else 0

-- writes 16 bytes of AsyncCopy into shared memory as a new Mem
def AsyncCopy.write (c : AsyncCopy) (shared : SharedMem) : SharedMem :=
  (List.finRange 16).foldl (fun m i => m.write8 (c.dst + BitVec.ofNat 32 i.val) c.data[i]) shared

-- cp.async starts copy, copy goes into pending
-- cp.async.commit_group takes all copies that are pending and makes one group from them
-- cp.async.wait_group n writes groups to shared memory and removes them, but leaves the n most recent groups

-- holds all copies of one lane that are not complete (AsyncCopy)
structure AsyncState where
  pending : List AsyncCopy -- list of copies from cp.async before commit_group
  groups : List (List AsyncCopy) -- list of groups from commit_group

-- puts one new copy at the end of "pending" (step for cp.async)
def AsyncState.add (a : AsyncState) (c : AsyncCopy) : AsyncState :=
  { a with pending := a.pending ++ [c] }

-- makes a new group from all copies in "pending" and makes "pending" empty (step for cp.async.commit_group)
def AsyncState.commit (a : AsyncState) : AsyncState :=
  { pending := [], groups := a.groups ++ [a.pending] }

-- gives list of copies that a wait_group n completes (first half of cp.async.wait_group)
def AsyncState.done (a : AsyncState) (n : Nat) : List AsyncCopy :=
  (a.groups.take (a.groups.length - n)).flatten

-- removes the groups that wait_group n completes (second half of cp.async.wait_group)
def AsyncState.wait (a : AsyncState) (n : Nat) : AsyncState :=
  { a with groups := a.groups.drop (a.groups.length - n) }
