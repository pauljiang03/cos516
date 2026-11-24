import Properties

open Instr

def A0 : Vector Reg32 4 := #v[⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]
def A1 : Vector Reg32 4 := #v[⟨5⟩, ⟨6⟩, ⟨7⟩, ⟨8⟩]
def B00 : Vector Reg32 2 := #v[⟨9⟩, ⟨10⟩]
def B01 : Vector Reg32 2 := #v[⟨11⟩, ⟨12⟩]
def B10 : Vector Reg32 2 := #v[⟨13⟩, ⟨14⟩]
def B11 : Vector Reg32 2 := #v[⟨15⟩, ⟨16⟩]
def C0 : Vector Reg32 4 := #v[⟨17⟩, ⟨18⟩, ⟨19⟩, ⟨20⟩]
def C1 : Vector Reg32 4 := #v[⟨21⟩, ⟨22⟩, ⟨23⟩, ⟨24⟩]

def m00 : MmaOperands := { d := C0, a := A0, b := B00, c := C0 }
def m01 : MmaOperands := { d := C0, a := A1, b := B01, c := C0 }
def m10 : MmaOperands := { d := C1, a := A0, b := B10, c := C1 }
def m11 : MmaOperands := { d := C1, a := A1, b := B11, c := C1 }

def kernelA : List Instr :=
  [mov_b32 ⟨17⟩ 0, mov_b32 ⟨18⟩ 0, mov_b32 ⟨19⟩ 0, mov_b32 ⟨20⟩ 0,
   mov_b32 ⟨21⟩ 0, mov_b32 ⟨22⟩ 0, mov_b32 ⟨23⟩ 0, mov_b32 ⟨24⟩ 0,
   mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 m00,
   mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 m01,
   mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 m10,
   mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 m11]

def kernelB : List Instr :=
  [xor_b32 ⟨17⟩ (.reg ⟨17⟩) (.reg ⟨17⟩), xor_b32 ⟨18⟩ (.reg ⟨18⟩) (.reg ⟨18⟩),
   xor_b32 ⟨19⟩ (.reg ⟨19⟩) (.reg ⟨19⟩), xor_b32 ⟨20⟩ (.reg ⟨20⟩) (.reg ⟨20⟩),
   xor_b32 ⟨21⟩ (.reg ⟨21⟩) (.reg ⟨21⟩), xor_b32 ⟨22⟩ (.reg ⟨22⟩) (.reg ⟨22⟩),
   xor_b32 ⟨23⟩ (.reg ⟨23⟩) (.reg ⟨23⟩), xor_b32 ⟨24⟩ (.reg ⟨24⟩) (.reg ⟨24⟩),
   mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 m00,
   mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 m10,
   mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 m01,
   mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 m11]

theorem step_xor_self (ar : Arith) (r : Reg32) (s : WarpState) :
    step ar (xor_b32 r (.reg r) (.reg r)) s = step ar (mov_b32 r 0) s := by
  funext l
  simp only [step, Src.read, BitVec.xor_self]

theorem step_mma (ar : Arith) (ops : MmaOperands) (s : WarpState) :
    step ar (mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops) s = stepMma ar.mma ops s := rfl

theorem kernels_equiv (ar : Arith) (s : WarpState) : run ar kernelA s = run ar kernelB s := by
  simp only [kernelA, kernelB, run, step_xor_self, step_mma]
  rw [stepMma_comm ar.mma m01 m10 _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]
