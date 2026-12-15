import argparse
from pathlib import Path

if __package__:
    from . import dsl_to_ptx as t
else:
    import dsl_to_ptx as t


def kernel_text(name, instructions):
    lines = ["import DSL.Instructions", "open Instr", ""]
    # long instruction lists need a higher recursion limit in Lean
    if len(instructions) > 600:
        lines.append("set_option maxRecDepth 100000 in")
    lines.append(f"def {name} : List Instr := [")
    lines.append(",\n".join("  " + t.lean(instr) for instr in instructions))
    return "\n".join(lines) + "\n]\n"


def translate(target, project, write=False):
    # use the same header and operand checks as the reverse translation
    name, ref, fn, smem = t.KERNELS[target]
    head, decl, body = t.read_ptx_body(t.ROOT / "references" / ref)
    t.header(head, decl, smem, fn)
    expected = [t.ptx(line, fn) for line in body]
    path = project / "Agent" / target / "KernelA.lean"
    if write:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(kernel_text(name, expected), encoding="utf-8")

    # check both translations against the reference one instruction at a time
    actual = t.read_dsl(path, name)
    if len(actual) != len(expected):
        raise ValueError(f"{path} has {len(actual)} instructions, expected {len(expected)}")
    for i, (line, instr) in enumerate(zip(actual, expected), 1):
        decoded = t.dsl(line)
        if decoded != instr or t.ptx(t.emit(decoded, fn), fn) != instr:
            raise ValueError(f"{target} differs at instruction {i}\n{body[i - 1]}\n{line}")
    print(f"{target}  {len(actual)} instructions match  {path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    check = sub.add_parser("check", help="compare the Lean files with the reference PTX")
    check.add_argument("target", choices=t.KERNELS, nargs="?")
    check.add_argument("--project", type=Path, default=t.ROOT / "PTX")
    write = sub.add_parser("write", help="write and check Agent/<target>/KernelA.lean")
    write.add_argument("target", choices=[*t.KERNELS, "all"])
    write.add_argument("project", type=Path, help="output directory")
    args = parser.parse_args()
    try:
        for target in t.KERNELS if args.target in (None, "all") else [args.target]:
            translate(target, args.project, args.command == "write")
    except (OSError, ValueError) as error:
        raise SystemExit(str(error)) from error


if __name__ == "__main__":
    main()
