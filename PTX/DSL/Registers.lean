import DSL.Memory

-- register(s)
structure Reg (w : Nat) where
  id : Nat
  deriving DecidableEq

abbrev Reg16 := Reg 16

abbrev Reg32 := Reg 32

abbrev Reg64 := Reg 64

inductive SpecialReg where
  | tidX -- threadIdx.x
  | ctaidX -- blockIdx.x
  | ctaidY -- blockIdx.y
  | ctaidZ -- blockIdx.z
  deriving DecidableEq

-- predicate register (%p), 1 bit
structure PredReg where
  id : Nat
  deriving DecidableEq

-- the values of all registers in a particular thread
-- if all fields of a and b are equal, then a = b
@[ext] structure LaneState where
  r16 : Reg16 → BitVec 16
  r32 : Reg32 → BitVec 32
  r64 : Reg64 → BitVec 64
  special : SpecialReg → BitVec 32
  pred : PredReg → Bool

-- state of all threads in a warp
abbrev WarpState := Fin 32 → LaneState

-- values of kernel parameters
structure Params where
  b32 : Nat → BitVec 32
  b64 : Nat → BitVec 64

-- state of warp and memory
structure State where
  warp : WarpState
  shared : SharedMem
  global : GlobalMem
  async : Fin 32 → AsyncState -- copies that are incomplete for each lane
  params : Params -- kernel parameters

-- new LaneState where dst holds value v (other registers unchanged)
def LaneState.set16 (s : LaneState) (dst : Reg16) (v : BitVec 16) : LaneState :=
  { s with r16 := fun r => if r = dst then v else s.r16 r }

def LaneState.set32 (s : LaneState) (dst : Reg32) (v : BitVec 32) : LaneState :=
  { s with r32 := fun r => if r = dst then v else s.r32 r }

def LaneState.set64 (s : LaneState) (dst : Reg64) (v : BitVec 64) : LaneState :=
  { s with r64 := fun r => if r = dst then v else s.r64 r }

-- writes value to a predicate register of a thread
def LaneState.setPred (s : LaneState) (dst : PredReg) (v : Bool) : LaneState :=
  { s with pred := fun r => if r = dst then v else s.pred r }
