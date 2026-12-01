import DSL.Registers

-- source operand (register or constant)
inductive Src (w : Nat) where
  | reg (r : Reg w)
  | imm (v : BitVec w)

abbrev Src16 := Src 16
abbrev Src32 := Src 32
abbrev Src64 := Src 64

-- register can be used as source
instance {w : Nat} : Coe (Reg w) (Src w) := ⟨Src.reg⟩

-- number literal can be used as source
instance {w n : Nat} : OfNat (Src w) n where
  ofNat := .imm (BitVec.ofNat w n)

-- source for mov_u32 instruction
inductive MovSrc32 where
  | src (s : Src32)
  | special (s : SpecialReg)

-- Src32, Reg32, SpecialReg, Nat can be used as MovSrc32
instance : Coe Src32 MovSrc32 := ⟨MovSrc32.src⟩
instance : Coe Reg32 MovSrc32 := ⟨fun r => .src (.reg r)⟩
instance : Coe SpecialReg MovSrc32 := ⟨MovSrc32.special⟩
instance {n : Nat} : OfNat MovSrc32 n where
  ofNat := .src (.imm (BitVec.ofNat 32 n))

-- address is value of base reg + offset
structure Addr (w : Nat) where
  base : Reg w
  offset : BitVec w := 0

-- registers for input/output of mma per thread
structure MmaOperands where
  d : Vector Reg32 4 -- 128 / 32 f32
  a : Vector Reg32 4 -- 256 / 32 f16 (x2 f16 in r32)
  b : Vector Reg32 2 -- 128 / 32 f16
  c : Vector Reg32 4 -- 128 / 32 f32
  -- each d register is unique to each other
  dDistinct : d.toList.Nodup := by decide

-- label ($L) position in kernel that branch jumps to
structure Label where
  id : Nat
  deriving DecidableEq

-- defines the set of PTX instructions supported
inductive Instr where
  -- move
  | mov_u16 (dst : Reg16) (src : Src16)
  | mov_b32 (dst : Reg32) (src : Src32)
  | mov_u32 (dst : Reg32) (src : MovSrc32)
  | mov_b16 (dst : Reg16) (src : Src16)
  | mov_b32_pack (dst : Reg32) (src : Vector Reg16 2)
  | mov_b32_unpack (dst : Vector Reg16 2) (src : Src32)
  | mov_b32_global_smem (dst : Reg32)
  -- int arithmetic
  | add_s32 (dst : Reg32) (a b : Src32)
  | add_s64 (dst : Reg64) (a b : Src64)
  | mul_wide_u32 (dst : Reg64) (a b : Src32)
  | mad_wide_u32 (dst : Reg64) (a b : Src32) (c : Src64)
  | mad_wide_s32 (dst : Reg64) (a b : Src32) (c : Src64)
  | sub_s32 (dst : Reg32) (a b : Src32)
  | mul_lo_s32 (dst : Reg32) (a b : Src32)
  | mad_lo_s32 (dst : Reg32) (a b c : Src32)
  | mul_wide_s32 (dst : Reg64) (a b : Src32)
  | div_s32 (dst : Reg32) (a b : Src32)
  | rem_s32 (dst : Reg32) (a b : Src32)
  | min_s32 (dst : Reg32) (a b : Src32)
  | cvt_s64_s32 (dst : Reg64) (a : Src32)
  | cvt_u64_u32 (dst : Reg64) (a : Src32)
  | mul_hi_s32 (dst : Reg32) (a b : Src32)
  -- bit operations
  | and_b32 (dst : Reg32) (a b : Src32)
  | or_b32 (dst : Reg32) (a b : Src32)
  | xor_b32 (dst : Reg32) (a b : Src32)
  | shl_b32 (dst : Reg32) (a b : Src32)
  | shl_b64 (dst : Reg64) (a : Src64) (b : Src32)
  | shr_s32 (dst : Reg32) (a b : Src32)
  | shr_u32 (dst : Reg32) (a b : Src32)
  | bfe_u32 (dst : Reg32) (a pos len : Src32)
  | bfe_s32 (dst : Reg32) (a pos len : Src32)
  -- floating point
  | add_f32 (dst : Reg32) (a b : Src32)
  | cvt_rn_f16_f32 (dst : Reg16) (a : Src32) -- rounds 32 bit to 16 bit float
  | sub_f32 (dst : Reg32) (a b : Src32)
  | mul_f32 (dst : Reg32) (a b : Src32)
  | max_f32 (dst : Reg32) (a b : Src32)
  | div_full_f32 (dst : Reg32) (a b : Src32)
  | fma_rn_f32 (dst : Reg32) (a b c : Src32)
  | ex2_approx_ftz_f32 (dst : Reg32) (a : Src32)
  | cvt_f32_f16 (dst : Reg32) (a : Src16)
  | cvt_rn_f16x2_f32 (dst : Reg32) (a b : Src32)
  -- matmul
  | mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 (ops : MmaOperands)
  -- memory
  | ld_shared_v4_b32 (dst : Vector Reg32 4) (addr : Addr 32)
  | st_shared_v4_b32 (addr : Addr 32) (src : Vector Reg32 4)
  | st_global_v4_b32 (addr : Addr 64) (src : Vector Reg32 4)
  | ldmatrix_sync_aligned_m8n8_x4_shared_b16 (dst : Vector Reg32 4) (addr : Addr 32)
  | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 (dst : Vector Reg32 4) (addr : Addr 32)
  | atom_global_gpu_acq_rel_add_noftz_f16x2 (dst : Reg32) (addr : Addr 64) (src : Src32)
  | ld_global_b16 (dst : Reg16) (addr : Addr 64)
  | ld_global_b32 (dst : Reg32) (addr : Addr 64)
  | ld_global_v4_b32 (dst : Vector Reg32 4) (addr : Addr 64)
  | ld_shared_v2_b32 (dst : Vector Reg32 2) (addr : Addr 32)
  | st_shared_b32 (addr : Addr 32) (src : Src32)
  | st_shared_v2_b32 (addr : Addr 32) (src : Vector Reg32 2)
  | st_shared_v4_b16 (addr : Addr 32) (src : Vector Reg16 4)
  -- warp shuffle (lane reads register of different lane)
  | shfl_sync_bfly_b32 (dst : Reg32) (a b c mask : Src32)
  -- async copy
  | cp_async_cg_shared_global (dst : Addr 32) (src : Addr 64) (srcSize : Src32)
  | cp_async_commit_group
  | cp_async_wait_group (n : Nat)
  -- parameters
  | ld_param_b32 (dst : Reg32) (param : Nat)
  | ld_param_b64 (dst : Reg64) (param : Nat)
  -- predicates
  | setp_lt_s32 (dst : PredReg) (a b : Src32)
  | setp_gt_s32 (dst : PredReg) (a b : Src32)
  | setp_ne_b32 (dst : PredReg) (a b : Src32)
  | setp_eq_b32 (dst : PredReg) (a b : Src32)
  | and_pred (dst : PredReg) (a b : PredReg)
  | selp_b32 (dst : Reg32) (a b : Src32) (c : PredReg)
  -- guard
  | guard (p : PredReg) (instr : Instr)
  | guard_not (p : PredReg) (instr : Instr)
  -- control flow
  | label (l : Label)
  | bra (target : Label)
  | bra_uni (target : Label)
  | ret
  | bar_sync (barrier : Nat)
