import argparse
import re
import shutil
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# kernel name in Lean, reference file, PTX entry point and shared memory in bytes
KERNELS = {
    "Plain": ("plainGemm", "plain/plain_gemm.ptx", "matmul_kernel", 24576),
    "Moe1": ("moeGemm1", "moe/moe_gemm_call1.ptx", "fused_moe_kernel", 16384),
    "Moe2": ("moeGemm2", "moe/moe_gemm_call2.ptx", "fused_moe_kernel", 16384),
    "FlashAttention": (
        "flashAttention",
        "flash_attention/flash_attention.ptx",
        "stay_attention",
        81920,
    ),
}


# operand types in order, e.g. add_s32 takes a register and two 32-bit sources
SIG = {
    "mov_u16": "rs s16",
    "mov_b32": "r s32",
    "mov_u32": "r m32",
    "mov_b16": "rs s16",
    "mov_b32_pack": "r vrs",
    "mov_b32_unpack": "vrs s32",
    "mov_b32_global_smem": "r",
    "add_s32": "r s32 s32",
    "add_s64": "rd s64 s64",
    "mul_wide_u32": "rd s32 s32",
    "mad_wide_u32": "rd s32 s32 s64",
    "mad_wide_s32": "rd s32 s32 s64",
    "sub_s32": "r s32 s32",
    "mul_lo_s32": "r s32 s32",
    "mad_lo_s32": "r s32 s32 s32",
    "mul_wide_s32": "rd s32 s32",
    "div_s32": "r s32 s32",
    "rem_s32": "r s32 s32",
    "min_s32": "r s32 s32",
    "cvt_s64_s32": "rd s32",
    "and_b32": "r s32 s32",
    "or_b32": "r s32 s32",
    "xor_b32": "r s32 s32",
    "shl_b32": "r s32 s32",
    "shl_b64": "rd s64 s32",
    "shr_s32": "r s32 s32",
    "shr_u32": "r s32 s32",
    "bfe_u32": "r s32 s32 s32",
    "bfe_s32": "r s32 s32 s32",
    "add_f32": "r s32 s32",
    "cvt_rn_f16_f32": "rs s32",
    "ld_shared_v4_b32": "vr a32",
    "st_shared_v4_b32": "a32 vr",
    "st_global_v4_b32": "a64 vr",
    "ldmatrix_sync_aligned_m8n8_x4_shared_b16": "vr a32",
    "ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16": "vr a32",
    "cp_async_cg_shared_global": "a32 a64 s32",
    "cp_async_commit_group": "",
    "cp_async_wait_group": "n",
    "ld_param_b32": "r n",
    "ld_param_b64": "rd n",
    "setp_lt_s32": "p s32 s32",
    "setp_gt_s32": "p s32 s32",
    "setp_ne_b32": "p s32 s32",
    "and_pred": "p p p",
    "selp_b32": "r s32 s32 p",
    "label": "l",
    "bra": "l",
    "ret": "",
    "bar_sync": "n",
    "atom_global_gpu_acq_rel_add_noftz_f16x2": "r a64 s32",
    "cvt_u64_u32": "rd s32",
    "mul_hi_s32": "r s32 s32",
    "sub_f32": "r s32 s32",
    "mul_f32": "r s32 s32",
    "max_f32": "r s32 s32",
    "div_full_f32": "r s32 s32",
    "fma_rn_f32": "r s32 s32 s32",
    "ex2_approx_ftz_f32": "r s32",
    "cvt_f32_f16": "r s16",
    "cvt_rn_f16x2_f32": "r s32 s32",
    "ld_global_b16": "rs a64",
    "ld_global_b32": "r a64",
    "ld_global_v4_b32": "vr a64",
    "ld_shared_v2_b32": "vr2 a32",
    "st_shared_b32": "a32 s32",
    "st_shared_v2_b32": "a32 vr2",
    "st_shared_v4_b16": "a32 vrs4",
    "shfl_sync_bfly_b32": "r s32 s32 s32 s32",
    "setp_eq_b32": "p s32 s32",
    "bra_uni": "l",
}
FLOAT = {
    "cvt_rn_f16_f32",
    "add_f32",
    "sub_f32",
    "mul_f32",
    "max_f32",
    "div_full_f32",
    "fma_rn_f32",
    "ex2_approx_ftz_f32",
    "cvt_rn_f16x2_f32",
}
VLEN = {"vr": 4, "vrs": 2, "vr2": 2, "vrs4": 4}
SPECIAL = {"ctaid.x": ".ctaidX", "ctaid.y": ".ctaidY", "ctaid.z": ".ctaidZ", "tid.x": ".tidX"}
W = {"s16": 16, "s32": 32, "s64": 64, "m32": 32}
REGK = {
    "s16": "rs",
    "s32": "r",
    "s64": "rd",
    "m32": "r",
    "a32": "r",
    "a64": "rd",
    "vr": "r",
    "vrs": "rs",
    "vr2": "r",
    "vrs4": "rs",
}
MMA = "mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32"
MNEMONIC = {
    "cp_async_commit_group": "cp.async.commit_group",
    "cp_async_wait_group": "cp.async.wait_group",
    "mov_b32_pack": "mov.b32",
    "mov_b32_unpack": "mov.b32",
    "mov_b32_global_smem": "mov.b32",
    "atom_global_gpu_acq_rel_add_noftz_f16x2": "atom.global.gpu.acq_rel.add.noftz.f16x2",
}


def split_top(s):
    # keep each vector, address or guarded instruction together
    out = []
    d = 0
    cur = ""
    for ch in s:
        if ch in "⟨[{(":
            d += 1
        if ch in "⟩]})":
            d -= 1
        if ch == " " and d == 0:
            if cur:
                out.append(cur)
            cur = ""
        else:
            cur += ch
    if cur:
        out.append(cur)
    return out


def require(valid, line):
    if not valid:
        raise ValueError(f"invalid operands in {line}")


# both parsers return the opcode followed by its operands
def dsl(line):
    m = re.match(r"^(guard_not|guard) ⟨(\d+)⟩ \((.*)\)$", line)
    if m:
        return (m.group(1), int(m.group(2)), dsl(m.group(3)))
    if line.startswith("mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 "):
        m = re.match(
            r"^\S+ \{ d := #v\[(.*?)\], a := #v\[(.*?)\], b := #v\[(.*?)\], c := #v\[(.*?)\] \}$",
            line,
        )
        require(m, line)
        vs = [tuple(("r", int(x)) for x in re.findall(r"⟨(\d+)⟩", g)) for g in m.groups()]
        require([len(v) for v in vs] == [4, 4, 2, 4], line)
        return (MMA, *vs)
    op, *args = split_top(line)
    require(op in SIG, line)
    kinds = SIG[op].split()
    require(len(args) == len(kinds), line)
    out = []
    for a, k in zip(args, kinds):
        if k in ("r", "rd", "rs", "p", "l"):
            m = re.fullmatch(r"⟨(\d+)⟩", a)
            require(m, line)
            out.append(("n" if k == "l" else k, int(m.group(1))))
        elif k == "n":
            out.append(("n", int(a)))
        elif k in W:
            m = re.fullmatch(r"\(\.reg ⟨(\d+)⟩\)", a)
            if m:
                out.append((REGK[k], int(m.group(1))))
            elif a.startswith("(.special ") and k == "m32":
                special = {v: n for n, v in SPECIAL.items()}.get(a[len("(.special ") : -1])
                require(special, line)
                out.append(("sp", special))
            else:
                require(re.fullmatch(r"\d+", a), line)
                v = int(a)
                require(v < 2 ** W[k], line)
                out.append(("imm", v))
        elif k in ("a32", "a64"):
            m = re.fullmatch(r"⟨⟨(\d+)⟩, (\d+)⟩", a)
            require(m, line)
            out.append(("addr", (REGK[k], int(m.group(1))), int(m.group(2))))
        elif k in VLEN:
            m = re.fullmatch(r"#v\[(.*)\]", a)
            require(m, line)
            v = tuple((REGK[k], int(x)) for x in re.findall(r"⟨(\d+)⟩", m.group(1)))
            require(len(v) == VLEN[k], line)
            out.append(v)
    return (op, *out)


def preg(s):
    m = re.fullmatch(r"%(rd|rs|r|p)(\d+)", s)
    return (m.group(1), int(m.group(2))) if m else None


def pnum(s, w):
    # keep the bit pattern of signed and floating point constants
    if re.fullmatch(r"-?\d+", s):
        return int(s) % 2**w
    if re.fullmatch(r"0x[0-9a-fA-F]+", s):
        return int(s, 16) % 2**w
    literal = re.fullmatch(r"0f([0-9a-fA-F]{8})", s)
    if literal:
        return int(literal[1], 16)
    raise ValueError(f"invalid PTX number {s}")


def paddr(s):
    m = re.fullmatch(r"\[(%rd?\d+)(?:\+(-?\d+))?\]", s.replace(" ", ""))
    require(m, s)
    return (
        "addr",
        preg(m.group(1)),
        int(m.group(2) or 0) % 2 ** (64 if m.group(1).startswith("%rd") else 32),
    )


def pvec(s):
    return tuple(preg(x.strip()) for x in s.strip("{} ").split(","))


def ptx(line, fn):
    line = line.rstrip(";").strip()
    m = re.match(r"^@(!?)%p(\d+) (.*)$", line)
    if m:
        return ("guard_not" if m.group(1) else "guard", int(m.group(2)), ptx(m.group(3), fn))
    m = re.fullmatch(r"\$L__BB0_(\d+):", line)
    if m:
        return ("label", ("n", int(m.group(1))))
    op, _, rest = line.partition(" ")
    ops = []
    d = 0
    cur = ""
    for ch in rest:
        if ch in "[{":
            d += 1
        if ch in "]}":
            d -= 1
        if ch == "," and d == 0:
            ops.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        ops.append(cur.strip())
    name = op.replace(".", "_")
    if op == MMA:
        vs = [pvec(o) for o in ops]
        require([len(v) for v in vs] == [4, 4, 2, 4], line)
        require(all(r and r[0] == "r" for v in vs for r in v), line)
        return (op, *vs)
    if op in ("bra", "bra.uni"):
        require(len(ops) == 1, line)
        label = re.fullmatch(r"\$L__BB0_(\d+)", ops[0])
        require(label, line)
        return (name, ("n", int(label[1])))
    if op in ("ld.param.b32", "ld.param.b64"):
        require(len(ops) == 2, line)
        param = re.fullmatch(r"\[" + re.escape(fn) + r"_param_(\d+)\]", ops[1])
        dst = preg(ops[0])
        require(param and dst and dst[0] == SIG[name].split()[0], line)
        return (name, dst, ("n", int(param[1])))
    if op == "mov.b32":
        require(len(ops) == 2, line)
        if ops[0].startswith("{"):
            name = "mov_b32_unpack"
        elif ops[1].startswith("{"):
            name = "mov_b32_pack"
        elif ops[1] == "global_smem":
            return ("mov_b32_global_smem", preg(ops[0]))
    if op == "cp.async.cg.shared.global":
        # the DSL stores the source size and fixes the copy size at 16 bytes
        require(len(ops) == 4 and ops[2] == "0x10", line)
        ops = ops[:2] + ops[3:]
    require(name in SIG, line)
    kinds = SIG[name].split()
    require(len(ops) == len(kinds), line)
    out = []
    for a, k in zip(ops, kinds):
        if k in ("r", "rd", "rs", "p"):
            r = preg(a.strip("{} "))
            require(r and r[0] == k, line)
            out.append(r)
        elif k == "n":
            out.append(("n", int(a)))
        elif k in W:
            r = preg(a)
            if r:
                require(r[0] == REGK[k], line)
                out.append(r)
            elif a[1:] in SPECIAL:
                require(k == "m32", line)
                out.append(("sp", a[1:]))
            else:
                out.append(("imm", pnum(a, W[k])))
        elif k in ("a32", "a64"):
            r = paddr(a)
            require(r[1][0] == REGK[k], line)
            out.append(r)
        elif k in VLEN:
            v = pvec(a)
            require(all(x and x[0] == REGK[k] for x in v), line)
            require(len(v) == VLEN[k], line)
            out.append(v)
    return (name, *out)


def R(x):
    return f"%{x[0]}{x[1]}"


def V(v):
    return "{" + ", ".join(R(x) for x in v) + "}"


def signed(v, w):
    return v - 2**w if v >= 2 ** (w - 1) else v


# write one PTX instruction or label
def emit(ins, fn):
    op = ins[0]
    if op in ("guard", "guard_not"):
        return ("@%p" if op == "guard" else "@!%p") + str(ins[1]) + " " + emit(ins[2], fn)
    if op == MMA:
        return MMA + " " + ", ".join(V(v) for v in ins[1:]) + ";"
    if op == "label":
        return f"$L__BB0_{ins[1][1]}:"
    if op in ("bra", "bra_uni"):
        return f"{op.replace('_', '.')} $L__BB0_{ins[1][1]};"
    if op == "mov_b32_global_smem":
        return f"mov.b32 {R(ins[1])}, global_smem;"
    if op in ("ld_param_b32", "ld_param_b64"):
        return f"{op.replace('_', '.')} {R(ins[1])}, [{fn}_param_{ins[2][1]}];"
    name = MNEMONIC.get(op, op.replace("_", "."))
    kinds = SIG[op].split()
    out = []
    for a, k in zip(ins[1:], kinds):
        if k in ("r", "rd", "rs", "p"):
            out.append(R(a))
        elif k == "n":
            out.append(str(a[1]))
        elif k in W:
            if a[0] == "imm":
                out.append(f"0f{a[1]:08X}" if op in FLOAT else str(signed(a[1], W[k])))
            elif a[0] == "sp":
                out.append("%" + a[1])
            else:
                out.append(R(a))
        elif k in ("a32", "a64"):
            off = a[2]
            if not 0 <= off < 2**31:
                raise ValueError(f"offset outside the admitted range: {off}")
            out.append(f"[{R(a[1])}+{off}]" if off else f"[{R(a[1])}]")
        elif k in VLEN:
            out.append(V(a))
    if op == "cp_async_cg_shared_global":
        out = [out[0], out[1], "0x10", out[2]]
    return name + (" " + ", ".join(out) if out else "") + ";"


# write one instruction as a Lean constructor
def lean(ins):
    op = ins[0]
    if op in ("guard", "guard_not"):
        return f"{op} ⟨{ins[1]}⟩ ({lean(ins[2])})"

    def vector(v):
        return "#v[" + ", ".join(f"⟨{x[1]}⟩" for x in v) + "]"

    if op == MMA:
        return f"mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 {{ d := {vector(ins[1])}, a := {vector(ins[2])}, b := {vector(ins[3])}, c := {vector(ins[4])} }}"
    out = []
    for a, k in zip(ins[1:], SIG[op].split()):
        if k in ("r", "rd", "rs", "p", "l"):
            out.append(f"⟨{a[1]}⟩")
        elif k == "n":
            out.append(str(a[1]))
        elif k in W:
            if a[0] == "imm":
                out.append(str(a[1]))
            elif a[0] == "sp":
                out.append(f"(.special {SPECIAL[a[1]]})")
            else:
                out.append(f"(.reg ⟨{a[1]}⟩)")
        elif k in ("a32", "a64"):
            out.append(f"⟨⟨{a[1][1]}⟩, {a[2]}⟩")
        elif k in VLEN:
            out.append(vector(a))
    return " ".join([op] + out)


def read_dsl(path, name):
    return instruction_lines(Path(path).read_text(encoding="utf-8"), name)


def instruction_lines(text, name):
    # a kernel has one instruction per line, with an optional comment
    start = f"def {name} : List Instr := ["
    instructions = []
    inside = False
    for line in text.splitlines():
        line = line.partition("--")[0].strip()
        if not inside:
            inside = line == start
        elif line == "]":
            return instructions
        elif line:
            instructions.append(line.removesuffix(","))
    raise ValueError(f"could not read the instruction list {name}")


def read_ptx_body(path):
    lines = Path(path).read_text(encoding="utf-8").splitlines()
    i = next(k for k, line in enumerate(lines) if line.strip() == "{")
    head = lines[: i + 1]
    decl = []
    body = []
    for line in lines[i + 1 :]:
        s = line.split("//")[0].strip()
        if not s or s == "}":
            continue
        if s.startswith("."):
            decl.append(line)
            continue
        body.append(re.sub(r"\s+", " ", s))
    return head, decl, body


def write_ptx(path, head, decl, lines, note):
    # drop the compiler comments from the reference header
    head = [line.split("//")[0].rstrip() for line in head]
    head = [line for line in head if line.strip()]
    out = [f"// {note}", ""] + head + decl + [""]
    for line in lines:
        out.append(line if line.endswith(":") else "\t" + line)
    out.append("}")
    out.append("")
    Path(path).write_text("\n".join(out))


def header(head, decl, smem, fn):
    text = "\n".join(line.split("//")[0].strip() for line in head + decl)
    for directive in [
        ".version 8.8",
        ".target sm_80",
        ".address_size 64",
        ".extern .shared .align 16 .b8 global_smem[];",
        f".visible .entry {fn}(",
    ]:
        if directive not in text.splitlines():
            raise ValueError(f"unexpected header, expected {directive}")
    (threads,) = re.findall(r"^\.reqntid\s+(\d+)$", text, re.MULTILINE)
    threads = int(threads)
    if not threads or threads % 32:
        raise ValueError("expected a positive whole number of warps")
    widths = []
    for line in text.splitlines():
        if line.startswith(".param"):
            m = re.fullmatch(
                r"\.param\s+\.[uf](32|64)(?:\s+\.ptr \.global \.align 1)?\s+"
                + re.escape(fn)
                + "_param_"
                + str(len(widths))
                + ",?",
                line,
            )
            if not m:
                raise ValueError(f"unrecognized parameter {line}")
            widths.append(int(m[1]))
    counts = []
    for kind, reg in [("pred", "p"), ("b16", "rs"), ("b32", "r"), ("b64", "rd")]:
        (count,) = re.findall(
            r"^\.reg\s+\." + kind + r"\s+%" + reg + r"<(\d+)>;$", text, re.MULTILINE
        )
        counts.append(int(count))
    return "⟨" + ", ".join(map(str, [threads // 32, smem, widths, *counts])) + "⟩"


def check_opcodes():
    # check that the translator covers every Instr constructor
    ops = set(SIG) | {"guard", "guard_not", MMA.replace(".", "_")}
    names = ", ".join("``Instr." + op for op in sorted(ops))
    return f"""open Lean in
#eval show CoreM Unit from do
  let constructors := (← getConstInfoInduct ``Instr).ctors
  let known : List Name := [{names}]
  for op in constructors do
    unless known.contains op do
      throwError "missing PTX translation for {{op}}"
"""


def verified(agent, with_b=True):
    name, ref, fn, smem = KERNELS[agent]
    root = ROOT / "PTX"
    head, decl, body = read_ptx_body(ROOT / "references" / ref)
    expected = header(head, decl, smem, fn)
    reference = [ptx(line, fn) for line in body]
    imports = [f"Agent.{agent}.Spec"]
    checks = [check_opcodes(), f"example : kernelHeader = {expected} := by rfl"]
    lines = []
    for suffix in ["A", "B"] if with_b else ["A"]:
        path = root / "Agent" / agent / f"Kernel{suffix}.lean"
        symbol = name if suffix == "A" else name + "B"
        parsed = [dsl(line) for line in read_dsl(path, symbol)]
        if not parsed or (suffix == "B" and parsed == reference):
            raise ValueError(f"{symbol} must be a nonempty instruction list different from A")
        if suffix == "A" and parsed != reference:
            raise ValueError(f"{symbol} differs from its reference PTX")
        lines = [emit(x, fn) for x in parsed]
        restored = [ptx(line, fn) for line in lines]
        if restored != parsed:
            raise ValueError(f"{symbol} changed during PTX emission")
        if suffix == "B":
            imports.append(f"Agent.{agent}.KernelB")
        # check in Lean that reading the PTX back gives the same list
        literal = ",\n".join(lean(x) for x in restored)
        checks.append(f"example : {symbol} = ([\n{literal}\n] : List Instr) := by rfl")
        checks.append(f"example : kernelHeader.wellFormed {symbol} = true := by decide +kernel")
    source = "\n".join(
        [
            *("import " + m for m in imports),
            "import Lean",
            "open Instr",
            "set_option maxRecDepth 100000",
            "set_option maxHeartbeats 4000000",
            "set_option pp.maxSteps 100",
            *checks,
            "",
        ]
    )
    subprocess.run(["lake", "build", *imports], cwd=root, check=True, stdout=subprocess.DEVNULL)
    subprocess.run(
        ["lake", "env", "lean", "--stdin"], input=source, cwd=root, text=True, check=True
    )
    return head, decl, body, lines


def export(target, output):
    # use the reference header for both kernels
    head, decl, body, lines = verified(target)
    ref = ROOT / "references" / KERNELS[target][1]
    output.mkdir(parents=True, exist_ok=True)
    a, b = (output / f"{ref.stem}_{suffix}.ptx" for suffix in "ab")
    shutil.copyfile(ref, a)
    write_ptx(b, head, decl, lines, f"kernel B, written from PTX/Agent/{target}/KernelB.lean")
    print(f"{target}  {a} ({len(body)} instructions)  {b} ({len(lines)} instructions)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    for action, desc in [
        ("check-a", "check A against its reference"),
        ("check", "check A and B without writing PTX"),
        ("write", "check and write both PTX files"),
    ]:
        cmd = sub.add_parser(action, help=desc)
        cmd.add_argument("target", choices=KERNELS)
        if action == "write":
            cmd.add_argument("output", type=Path, help="output directory")
    args = parser.parse_args()
    try:
        if args.command == "write":
            export(args.target, args.output)
        else:
            verified(args.target, args.command == "check")
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from error


if __name__ == "__main__":
    main()
