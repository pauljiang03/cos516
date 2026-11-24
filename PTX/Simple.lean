import Properties

open Instr

-- GEMM C = A x B with A 16 x 32, B 32 x 16, C 16 x 16
-- one mma makes a 16 x 8 tile of C, so 2 tiles x 2 k steps (m16n8k16) = 4 mmas

-- A0 k 0 to 15 of A (m = 16, k = 16)
def A0 : Vector Reg32 4 := #v[⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]
-- A1 k 16 to 31 of A
def A1 : Vector Reg32 4 := #v[⟨5⟩, ⟨6⟩, ⟨7⟩, ⟨8⟩]

-- B00 k 0 to 15, n 0 to 7 of B (k = 16, n = 8)
def B00 : Vector Reg32 2 := #v[⟨9⟩, ⟨10⟩]
-- B01 k 16 to 31, n 0 to 7 of B
def B01 : Vector Reg32 2 := #v[⟨11⟩, ⟨12⟩]
-- B10 k 0 to 15, n 8 to 15 of B
def B10 : Vector Reg32 2 := #v[⟨13⟩, ⟨14⟩]
-- B11 k 16 to 31, n 8 to 15 of B
def B11 : Vector Reg32 2 := #v[⟨15⟩, ⟨16⟩]

-- C0 n 0 to 7 of C (m = 16, n = 8)
def C0 : Vector Reg32 4 := #v[⟨17⟩, ⟨18⟩, ⟨19⟩, ⟨20⟩]
-- C1 n 8 to 15 of C
def C1 : Vector Reg32 4 := #v[⟨21⟩, ⟨22⟩, ⟨23⟩, ⟨24⟩]

-- registers of the 4 mmas (d := a x b + c)

-- m00 C0 := A0 x B00 + C0 (n 0 to 7, k 0 to 15)
def m00 : MmaOperands := { d := C0, a := A0, b := B00, c := C0 }
-- m01 C0 := A1 X B01 + C0 (n 0 to 7, k 16 to 31)
def m01 : MmaOperands := { d := C0, a := A1, b := B01, c := C0 }
-- m10 C1 := A0 x B10 + C1 (n 8 to 15, k 0 to 15)
def m10 : MmaOperands := { d := C1, a := A0, b := B10, c := C1 }
-- m11 C1 := A1 x B11 + C1 (n 8 to 15, k 16 to 31)
def m11 : MmaOperands := { d := C1, a := A1, b := B11, c := C1 }

-- sets C0 and C1 to 0 with mov
-- C0 (m00, m01), then C1 (m10, m11)
def kernelA : List Instr :=
  [mov_b32 ⟨17⟩ 0, mov_b32 ⟨18⟩ 0, mov_b32 ⟨19⟩ 0, mov_b32 ⟨20⟩ 0,
   mov_b32 ⟨21⟩ 0, mov_b32 ⟨22⟩ 0, mov_b32 ⟨23⟩ 0, mov_b32 ⟨24⟩ 0,
   mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 m00,
   mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 m01,
   mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 m10,
   mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 m11]

-- sets C0 and C1 with xor (r xor r = 0)
-- k 0 to 15 for C0 and C1 (m00, m10), k 16 to 31 for C0 and C1 (m01, m11)
def kernelB : List Instr :=
  [xor_b32 ⟨17⟩ (.reg ⟨17⟩) (.reg ⟨17⟩), xor_b32 ⟨18⟩ (.reg ⟨18⟩) (.reg ⟨18⟩),
   xor_b32 ⟨19⟩ (.reg ⟨19⟩) (.reg ⟨19⟩), xor_b32 ⟨20⟩ (.reg ⟨20⟩) (.reg ⟨20⟩),
   xor_b32 ⟨21⟩ (.reg ⟨21⟩) (.reg ⟨21⟩), xor_b32 ⟨22⟩ (.reg ⟨22⟩) (.reg ⟨22⟩),
   xor_b32 ⟨23⟩ (.reg ⟨23⟩) (.reg ⟨23⟩), xor_b32 ⟨24⟩ (.reg ⟨24⟩) (.reg ⟨24⟩),
   mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 m00,
   mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 m10,
   mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 m01,
   mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 m11]

-- for each register r and each state s
-- left: the warp state after xor_b32 r r r executes from s
-- right: the warp state after mov_b32 r 0 executes from s
theorem step_xor_self (ar : Arith) (r : Reg32) (s : WarpState) :
    step ar (xor_b32 r (.reg r) (.reg r)) s = step ar (mov_b32 r 0) s := by
  funext l
  simp only [step, Src.read, BitVec.xor_self]

-- step with mma instruction is the function stepMma
-- left: the warp state after step executes the mma instruction with ops from state s
-- right: stepMma ar.mma ops s
theorem step_mma (ar : Arith) (ops : MmaOperands) (s : WarpState) :
    step ar (mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops) s = stepMma ar.mma ops s := rfl

-- two kernels are equivalent
-- for each ar and each start state s
-- left: the warp state after run executes kernel A from s
-- right: the warp state after run executes kernel B from s
theorem kernels_equiv (ar : Arith) (s : WarpState) : run ar kernelA s = run ar kernelB s := by
  simp only [kernelA, kernelB, run, step_xor_self, step_mma]
  rw [stepMma_comm ar.mma m01 m10 _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]
