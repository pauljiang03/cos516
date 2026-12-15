-- input address of w bits, output byte at that address
abbrev Mem (w : Nat) := BitVec w → BitVec 8

-- 32 bit address
abbrev SharedMem := Mem 32

-- 64 bit address
abbrev GlobalMem := Mem 64

-- creates new mem, same as m, except byte at addr is v
def Mem.write8 {w : Nat} (m : Mem w) (addr : BitVec w) (v : BitVec 8) : Mem w :=
  fun a => if a = addr then v else m a

-- starting address and number of bytes in shared or global memory
inductive Range where
  | shared (addr : BitVec 32) (size : Nat)
  | global (addr : BitVec 64) (size : Nat)

-- reads size bytes starting at addr
def Mem.readBytes {w : Nat} (m : Mem w) (addr : BitVec w) (size : Nat) : List (BitVec 8) :=
  (List.range size).map fun i => m (addr + BitVec.ofNat w i)

-- writes data[0] at addr, data[1] at addr + 1, etc.
def Mem.writeBytes {w : Nat} (m : Mem w) (addr : BitVec w) (data : List (BitVec 8)) : Mem w :=
  data.zipIdx.foldl (fun m b => m.write8 (addr + BitVec.ofNat w b.2) b.1) m

-- 16 bytes and the shared mem address that they are to be written to
structure AsyncCopy where
  dst : BitVec 32
  data : Vector (BitVec 8) 16

-- cp.async starts copy, copy goes into pending
-- cp.async.commit_group takes all copies that are pending and makes one group from them
-- cp.async.wait_group n writes groups to shared memory and removes them, but leaves the n most recent groups

-- holds all copies of one lane that are not complete (AsyncCopy)
structure AsyncState where
  pending : List AsyncCopy -- list of copies from cp.async before commit_group
  groups : List (List AsyncCopy) -- list of groups from commit_group
  completed : Nat -- number of copies this lane has finished

-- puts one new copy at the end of "pending" (step for cp.async)
def AsyncState.add (a : AsyncState) (c : AsyncCopy) : AsyncState :=
  { a with pending := a.pending ++ [c] }

-- makes a new group from all copies in "pending" and makes "pending" empty (step for cp.async.commit_group)
def AsyncState.commit (a : AsyncState) : AsyncState :=
  { a with pending := [], groups := a.groups ++ [a.pending] }

-- gives list of copies that a wait_group n completes (first half of cp.async.wait_group)
def AsyncState.done (a : AsyncState) (n : Nat) : List AsyncCopy :=
  (a.groups.take (a.groups.length - n)).flatten

-- removes the groups that wait_group n completes (second half of cp.async.wait_group)
def AsyncState.wait (a : AsyncState) (n : Nat) : AsyncState :=
  { a with groups := a.groups.drop (a.groups.length - n), completed := a.completed + (a.done n).length }

-- number of copies this lane has started (including the ones that are done)
def AsyncState.issued (a : AsyncState) : Nat :=
  a.completed + (a.groups.flatten ++ a.pending).length

-- gives each incomplete copy its number (first copy has number 0)
-- when wait_group removes a copy, the others keep their numbers
def AsyncState.open (a : AsyncState) : List (AsyncCopy × Nat) :=
  (a.groups.flatten ++ a.pending).zipIdx a.completed
