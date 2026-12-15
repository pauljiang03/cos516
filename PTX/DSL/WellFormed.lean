import DSL.Execution

-- number of warps, shared memory, parameters and registers of the kernel
structure KernelHeader where
  warps : Nat -- warps per block
  sharedSize : Nat -- bytes per block
  paramWidths : List Nat -- number of bits of each parameter in order
  pred : Nat -- number of predicate registers
  r16 : Nat
  r32 : Nat
  r64 : Nat

-- true if an instruction that writes to several registers uses a different register for each output
def Instr.distinctDests (i : Instr) : Bool :=
  match i with
  | .ld_shared_v4_b32 d _ | .ld_global_v4_b32 d _
  | .ldmatrix_sync_aligned_m8n8_x4_shared_b16 d _
  | .ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 d _ => decide d.toList.Nodup
  | .ld_shared_v2_b32 d _ => decide d.toList.Nodup
  | .mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 m => decide m.d.toList.Nodup
  | .mov_b32_unpack d _ => decide d.toList.Nodup
  | _ => true

namespace KernelHeader

-- true if the register number is in range for its width
private def reg (h : KernelHeader) {w : Nat} (r : Reg w) : Bool :=
  r.id < match w with
    | 16 => h.r16
    | 32 => h.r32
    | 64 => h.r64
    | _ => 0

-- a constant is always allowed here, a register has to be declared
private def src (h : KernelHeader) {w : Nat} (s : Src w) : Bool :=
  match s with
  | .imm _ => true
  | .reg r => h.reg r

-- check base register and offset (0 to 2^31 - 1)
private def addr (h : KernelHeader) {w : Nat} (a : Addr w) : Bool :=
  h.reg a.base && a.offset.toNat < 2 ^ 31

private def regs (h : KernelHeader) {w n : Nat} (v : Vector (Reg w) n) : Bool :=
  v.toList.all h.reg

-- checks one instruction against the kernel header and the list of labels
-- guarded is true if we already saw a guard on this instruction
private def accepts (h : KernelHeader) (labels : List Label) (guarded : Bool) (i : Instr) : Bool :=
  match i with
  | .mov_u16 d s | .mov_b16 d s => h.reg d && h.src s
  | .mov_b32 d s | .mov_u32 d (.src s) => h.reg d && h.src s
  | .mov_u32 d (.special _) | .mov_b32_global_smem d => h.reg d
  | .mov_b32_pack d s => h.reg d && h.regs s
  | .mov_b32_unpack d s => h.regs d && h.src s
  | .add_s32 d a b | .sub_s32 d a b | .min_s32 d a b
  | .mul_lo_s32 d a b | .mul_hi_s32 d a b
  | .and_b32 d a b | .or_b32 d a b | .xor_b32 d a b
  | .shl_b32 d a b | .shr_s32 d a b | .shr_u32 d a b
  | .add_f32 d a b | .sub_f32 d a b | .mul_f32 d a b | .max_f32 d a b
  | .div_full_f32 d a b | .cvt_rn_f16x2_f32 d a b => h.reg d && h.src a && h.src b
  -- if b is a register, check its value when the instruction executes
  | .div_s32 d a b | .rem_s32 d a b =>
      h.reg d && h.src a && h.src b && match b with
        | .imm v => v != 0
        | .reg _ => true
  | .mul_wide_u32 d a b | .mul_wide_s32 d a b => h.reg d && h.src a && h.src b
  | .add_s64 d a b => h.reg d && h.src a && h.src b
  | .shl_b64 d a b => h.reg d && h.src a && h.src b
  | .mad_wide_u32 d a b c | .mad_wide_s32 d a b c => h.reg d && h.src a && h.src b && h.src c
  | .mad_lo_s32 d a b c | .bfe_u32 d a b c | .bfe_s32 d a b c
  | .fma_rn_f32 d a b c => h.reg d && h.src a && h.src b && h.src c
  | .cvt_s64_s32 d a | .cvt_u64_u32 d a => h.reg d && h.src a
  | .cvt_rn_f16_f32 d a => h.reg d && h.src a
  | .cvt_f32_f16 d a => h.reg d && h.src a
  | .ex2_approx_ftz_f32 d a => h.reg d && h.src a
  | .mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 m =>
      !guarded && h.regs m.d && h.regs m.a && h.regs m.b && h.regs m.c
  | .ldmatrix_sync_aligned_m8n8_x4_shared_b16 d a
  | .ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 d a => !guarded && h.regs d && h.addr a
  | .ld_shared_v4_b32 d a => h.regs d && h.addr a
  | .ld_shared_v2_b32 d a => h.regs d && h.addr a
  | .ld_global_v4_b32 d a => h.regs d && h.addr a
  | .ld_global_b16 d a => h.reg d && h.addr a
  | .ld_global_b32 d a => h.reg d && h.addr a
  | .st_shared_b32 a s => h.addr a && h.src s
  | .st_shared_v4_b32 a s => h.addr a && h.regs s
  | .st_shared_v2_b32 a s => h.addr a && h.regs s
  | .st_shared_v4_b16 a s => h.addr a && h.regs s
  | .st_global_v4_b32 a s => h.addr a && h.regs s
  | .atom_global_gpu_acq_rel_add_noftz_f16x2 _ _ _ => false
  -- all 32 lanes participate (no guard and mask is all 1s)
  | .shfl_sync_bfly_b32 d a b c mask =>
      !guarded && h.reg d && h.src a && h.src b && h.src c && match mask with
        | .imm v => v == BitVec.allOnes 32
        | .reg _ => false
  | .cp_async_cg_shared_global d s size =>
      h.addr d && h.addr s && match size with
        | .imm v => v.toNat ≤ 16
        | .reg r => h.reg r
  | .cp_async_commit_group => !guarded
  | .cp_async_wait_group n => !guarded && n < 8
  -- parameter number and width must agree with the header
  | .ld_param_b32 d p => h.reg d && h.paramWidths[p]? == some 32
  | .ld_param_b64 d p => h.reg d && h.paramWidths[p]? == some 64
  | .setp_lt_s32 d a b | .setp_gt_s32 d a b | .setp_ne_b32 d a b
  | .setp_eq_b32 d a b => d.id < h.pred && h.src a && h.src b
  | .and_pred d a b => d.id < h.pred && a.id < h.pred && b.id < h.pred
  | .selp_b32 d a b p => h.reg d && h.src a && h.src b && p.id < h.pred
  | .guard p j | .guard_not p j => !guarded && p.id < h.pred && h.accepts labels true j
  | .label _ | .ret => !guarded
  | .bra l | .bra_uni l => labels.contains l
  | .bar_sync n => !guarded && n == 0

-- true if kernel ends in ret, labels are unique and each instruction passes the checks above
def wellFormed (h : KernelHeader) (kernel : List Instr) : Bool :=
  let labels := kernel.filterMap fun i => match i with
    | .label l => some l
    | _ => none
  (match kernel.getLast? with | some .ret => true | _ => false) &&
    decide labels.Nodup && kernel.all fun i => i.core.distinctDests && h.accepts labels false i

end KernelHeader
