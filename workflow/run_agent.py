import argparse
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

if __package__:
    from . import dsl_to_ptx as translation
else:
    import dsl_to_ptx as translation

ROOT = translation.ROOT
HERE = ROOT / "workflow"
PROJECT = (
    "PTX/lean-toolchain",
    "PTX/lakefile.toml",
    "PTX/lake-manifest.json",
    "PTX/DSL/**/*.lean",
    "workflow/ptx_to_dsl.py",
    "workflow/dsl_to_ptx.py",
    "workflow/check.sh",
)


def prompt(target, goal):
    name, ref, _, _ = translation.KERNELS[target]
    text = (HERE / "agent.md").read_text(encoding="utf-8")
    return text.format(target=target, name=name, ref=ref, goal=goal).replace("\n\n\n", "\n\n")


def command(model, effort):
    return [
        "codex",
        "exec",
        "--ephemeral",
        "--skip-git-repo-check",
        "--sandbox",
        "workspace-write",
        "--model",
        model,
        "-c",
        f'model_reasoning_effort="{effort}"',
        "-c",
        'shell_environment_policy.exclude=["*API_KEY*"]',
        "-",
    ]


def sources(root, patterns=PROJECT + ("PTX/Agent/**/*.lean", "references/**/*.ptx")):
    files = {}
    for pattern in patterns:
        for path in root.glob(pattern):
            if path.resolve() != path or not path.is_file():
                raise ValueError(f"unexpected source path {path}")
            files[path.relative_to(root)] = path.read_bytes()
    return files


def materialize(root, files):
    for path, data in files.items():
        dest = root / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    (root / "workflow/check.sh").chmod(0o755)


def fresh_project(root, target, env):
    name, ref, _, _ = translation.KERNELS[target]
    folder = Path("PTX/Agent") / target
    # only the specification and certificate are fixed for this kernel
    inputs = (f"references/{ref}", f"{folder}/Spec.lean", f"{folder}/Verified.lean")
    model = ("PTX/Agent/Model/**/*.lean", "PTX/Agent/VerifiedKernel.lean")
    files = sources(ROOT, PROJECT + model + inputs)
    for path in inputs:
        if Path(path) not in files:
            raise ValueError(f"missing {path}")
    materialize(root, files)
    subprocess.run(
        [sys.executable, "-B", "workflow/ptx_to_dsl.py", "write", target, "PTX"],
        cwd=root, env=env, check=True,
    )

    # start B with the instructions from A
    dest = root / folder
    instructions = translation.read_dsl(dest / "KernelA.lean", name)
    body = ",\n".join("  " + line for line in instructions)
    (dest / "KernelB.lean").write_text(
        f"import Agent.{target}.KernelA\nopen Instr\n\n--- AGENT\n"
        "set_option maxRecDepth 100000 in\n"
        f"def {name}B : List Instr := [\n{body}\n]\n--- AGENT\n",
        encoding="utf-8",
    )
    imports = f"import Agent.{target}.Spec\nimport Agent.{target}.KernelB\n"
    (dest / "Helper.lean").write_text(imports, encoding="utf-8")

    # skip leaves each goal open until the agent supplies its proof
    goals = [
        (f"{name}B_wellFormed", f"WellFormedB {name}B"),
        (f"{name}_terminates", "TerminatesA"),
        (f"{name}_equiv", f"Equivalent {name}B"),
        (f"{name}B_terminates", f"TerminatesB {name}B"),
        (f"{name}_launchExists", "LaunchExists"),
        (f"{name}_raceFree", "RaceFreeA"),
        (f"{name}B_raceFree", f"RaceFreeB {name}B"),
        (f"{name}_safe", "SafeA"),
        (f"{name}B_safe", f"SafeB {name}B"),
    ]
    main = imports + f"import Agent.{target}.Helper\n\n"
    main += "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 4000000 in\n"
    main += "\n\n".join(
        f"theorem {theorem} : {statement} := by\n  --- AGENT\n  skip\n  --- AGENT"
        for theorem, statement in goals
    )
    (dest / "Main.lean").write_text(main + "\n", encoding="utf-8")
    return sources(root)


def fixed_lines(source):
    # keep the markers and everything outside the editable sections
    fixed = []
    inside = False
    for line in source.splitlines(keepends=True):
        if line.strip() == b"--- AGENT":
            inside = not inside
        elif inside:
            continue
        fixed.append(line)
    if inside:
        raise ValueError("unpaired --- AGENT marker")
    return fixed


def check_changes(target, before, after):
    folder = Path("PTX/Agent") / target
    kernel = folder / "KernelB.lean"
    for path in before.keys() | after.keys():
        if before.get(path) == after.get(path):
            continue
        if path in (kernel, folder / "Main.lean"):
            if path not in before or path not in after:
                raise ValueError(f"agent added or removed {path}")
            if fixed_lines(before[path]) != fixed_lines(after[path]):
                raise ValueError(f"agent changed {path} outside the marked sections")
        elif path != folder / "Helper.lean" and not path.is_relative_to(folder / "Helper"):
            raise ValueError(f"agent changed a fixed file {path}")
    name = translation.KERNELS[target][0]

    def program(data, symbol):
        lines = translation.instruction_lines(data.decode(), symbol)
        return [translation.dsl(line) for line in lines]

    # changes to comments or spacing alone do not count
    if program(before[folder / "KernelA.lean"], name) == program(after[kernel], name + "B"):
        raise ValueError("kernel B must differ from kernel A")


def make_patch(root, target, env):
    # compare with the checkout only after verification, including old helpers
    files = ("KernelA.lean", "KernelB.lean", "Main.lean", "Helper.lean", "Helper/**/*.lean")
    patterns = tuple(f"PTX/Agent/{target}/{p}" for p in files)
    for side, project in (("a", ROOT), ("b", root / "check")):
        (root / side).mkdir()
        for path, data in sources(project, patterns).items():
            dest = root / side / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
    result = subprocess.run(
        ["git", "diff", "--no-index", "--no-prefix", "--", "a", "b"],
        cwd=root,
        stdout=subprocess.PIPE,
        env=env,
        check=False,
    )
    if result.returncode not in (0, 1):
        raise ValueError("could not create a patch")
    return result.stdout


def run_agent(target, instructions, cmd, key, output):
    output.mkdir(parents=True, exist_ok=True)
    run = Path(tempfile.mkdtemp(dir=output, prefix=target + "-"))
    print(f"{target}  {run}", flush=True)
    (run / "prompt.md").write_text(instructions, encoding="utf-8")
    # pass the API key only to the agent
    exclude = ("OPENAI_API_KEY", "CODEX_API_KEY", "LEAN_PATH", "LEAN_SRC_PATH", "PWD", "OLDPWD")
    env = {k: v for k, v in os.environ.items() if k not in exclude}
    env.setdefault("LEAN_NUM_THREADS", "1")
    with tempfile.TemporaryDirectory(prefix="ptx-") as temporary:
        base = Path(temporary).resolve()
        work, check = base / "work", base / "check"
        before = fresh_project(work, target, env)
        # check the markers and scan for proof shortcuts before calling the agent
        subprocess.run(
            ["bash", "workflow/check.sh", target, "--inputs"], cwd=work, env=env, check=True
        )
        with (run / "agent.txt").open("wb") as log:
            subprocess.run(
                cmd,
                input=instructions.encode(),
                stdout=log,
                cwd=work,
                env=dict(env, CODEX_API_KEY=key),
                check=True,
            )

        after = sources(work)
        check_changes(target, before, after)
        # verify the edited sources in a separate copy
        materialize(check, after)
        print(f"Checking {target} in a fresh copy", flush=True)
        with (run / "check.log").open("w") as log:
            result = subprocess.run(
                ["bash", "workflow/check.sh", target],
                cwd=check,
                env=env,
                stdout=log,
                stderr=subprocess.STDOUT,
                check=False,
            )
        print((run / "check.log").read_text(), end="")
        if result.returncode:
            raise ValueError(f"verification failed, see {run / 'check.log'}")
        subprocess.run(
            [sys.executable, "-I", "workflow/dsl_to_ptx.py", "write", target, str(run)],
            cwd=check,
            env=env,
            check=True,
        )
        if sources(check) != after:
            raise ValueError("sources changed during verification")
        patch = make_patch(base, target, env)
        (run / "verified.patch").write_bytes(patch)
        print(f"Verified patch  {run / 'verified.patch'}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", choices=translation.KERNELS, nargs="+")
    parser.add_argument("--model", default="gpt-6.3-astra")
    parser.add_argument("--effort", choices=("low", "medium", "high", "xhigh"), default="medium")
    parser.add_argument("--goal", default="", help="extra optimization objective")
    parser.add_argument("--output", type=Path, default=HERE / "runs")
    parser.add_argument(
        "--dry-run", action="store_true", help="print the prompt without calling the API"
    )
    args = parser.parse_args()
    cmd = command(args.model, args.effort)
    key = os.getenv("CODEX_API_KEY") or os.getenv("OPENAI_API_KEY")
    if not args.dry_run:
        if not key:
            parser.error("set OPENAI_API_KEY or CODEX_API_KEY, or use --dry-run")
        for tool in ("codex", "git", "lake", "bash"):
            if not shutil.which(tool):
                parser.error(f"{tool} must be on PATH")
    for target in dict.fromkeys(args.targets):
        instructions = prompt(target, args.goal)
        if args.dry_run:
            print(f"{target}  {args.model}  {args.effort}\n{instructions}")
            continue
        try:
            run_agent(target, instructions, cmd, key, args.output.resolve())
        except (OSError, ValueError, subprocess.CalledProcessError) as error:
            sys.exit(f"{target} failed  {error}")


if __name__ == "__main__":
    main()
