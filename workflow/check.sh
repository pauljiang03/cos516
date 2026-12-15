#!/bin/bash
# use: workflow/check.sh <Model|Plain|Moe1|Moe2|FlashAttention> [--inputs]
# acceptance check for one target; it prints PASS or FAIL for each item and ALL PASS only if each item passes
HERE="$(cd "$(dirname "$0")" && pwd)" || exit 1
cd "$HERE/../PTX" || exit 1
K=${1:?give a target}
if [ "$#" -gt 2 ] || { [ "$#" -eq 2 ] && [ "$2" != --inputs ]; }; then
  echo "usage: workflow/check.sh TARGET [--inputs]" >&2
  exit 1
fi
case $K in
  Plain) A=plainGemm ;; Moe1) A=moeGemm1 ;; Moe2) A=moeGemm2 ;; FlashAttention) A=flashAttention ;; Model) A= ;;
  *) echo "target not known: $K"; exit 1 ;;
esac
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
pass=1
report() { if [ -z "$2" ]; then echo "PASS  $1"; else echo "FAIL  $1"; echo "$2" | head -20; pass=0; fi; }

python3 -I - "$K" <<'PYTHON' || exit 1
import re
import sys
from pathlib import Path

target = Path("Agent") / sys.argv[1]
files = ["Main.lean"] if target.name == "Model" else ["Main.lean", "KernelB.lean"]
for name in files:
    path = target / name
    markers = sum(line.strip() == b"--- AGENT" for line in path.read_bytes().splitlines())
    if not markers or markers % 2:
        sys.exit(f"FAIL  missing or unpaired --- AGENT markers in {path}")
print("PASS  paired agent markers")

forbidden = re.compile(r"\b(sorry|admit|native_decide|skipKernelTC|implemented_by|unsafe|extern)\b|^\s*axiom\b")
for folder in (target, Path("Agent/Lib")):
    for path in folder.rglob("*.lean"):
        for number, line in enumerate(path.read_text().splitlines(), 1):
            if forbidden.search(line):
                sys.exit(f"FAIL  {path}:{number}  {line}")
print("PASS  no forbidden proof shortcuts")
PYTHON
if [ "$2" = --inputs ]; then exit 0; fi

module=Agent.VerifiedKernel
if [ -n "$A" ]; then module=Agent.$K.Verified; fi
build=$(lake build "$module" 2>&1) || build="$build"$'\n'"lake build failed"
report "lake build $module passes" "$(echo "$build" | grep -E '^error|lake build failed')"

if [ -z "$A" ]; then
  items='(`raceFreeReads, c `RaceFreeReads), (`writesAgree, c `WritesAgree), (`readsAgree, c `ReadsAgree), (`lanesAgree, c `LanesAgree), (`arithExists, c `ArithExists), (`graphHasRuns, c `GraphHasRuns), (`graphRaceFree, c `GraphRaceFree), (`graphOutput, c `GraphOutput), (`testEqualStores, c `TestEqualStores), (`testUnequalStores, c `TestUnequalStores), (`testReadBeforeBarrier, c `TestReadBeforeBarrier), (`testReadAfterBarrier, c `TestReadAfterBarrier), (`testEqualCopies, c `TestEqualCopies)'
  certificate=''
  extra='[`VerifiedKernel.graphRaceFree, `VerifiedKernel.outputs, `VerifiedKernel.hasOutput, `VerifiedRewrite.outputs, `VerifiedRewrite.hasCommonOutput]'
  count=13; size='""'
else
  items="(\`${A}_terminates, c \`TerminatesA), (\`${A}_equiv, mkApp (c \`Equivalent) b), (\`${A}B_terminates, mkApp (c \`TerminatesB) b), (\`${A}_launchExists, c \`LaunchExists), (\`${A}_raceFree, c \`RaceFreeA), (\`${A}B_raceFree, mkApp (c \`RaceFreeB) b), (\`${A}_safe, c \`SafeA), (\`${A}B_safe, mkApp (c \`SafeB) b)"
  items="$items, (\`${A}B_wellFormed, mkApp (c \`WellFormedB) b)"
  detail=$(python3 -I "$HERE/dsl_to_ptx.py" check "$K" 2>&1) || detail="$detail"$'\n'"PTX check failed"
  report "A and B match their PTX and header, are well formed and differ" "$detail"
  case $K in
    Plain) rule='(fun _ : Unit => plainRule)' ;;
    FlashAttention) rule='(fun _ : Unit => flashRule)' ;;
    Moe1) rule=moe1Rule ;;
    Moe2) rule=moe2Rule ;;
  esac
  certificate="example : VerifiedRewrite $rule $A ${A}B := ${A}_verified"
  extra="[\`${A}_verified]"
  count=9; size="s!\"instructions: kernel A {${A}.length}, kernel B {${A}B.length}\""
fi
dir=$(mktemp -d) || exit 1
trap 'rm -f "$dir/Check.lean"; rmdir "$dir"' EXIT
cat > "$dir/Check.lean" <<LEAN
import $module
import Lean
$certificate
open Lean in
#eval show CoreM Unit from do
  let c (n : Name) : Expr := mkConst n
  let b : Expr := mkConst \`${A:-none}B
  let allowed : List Name := [\`\`propext, \`\`Classical.choice, \`\`Quot.sound]
  let items : List (Name × Expr) := [$items]
  for (n, ty) in items do
    match (← getEnv).find? n with
    | none => IO.println s!"RESULT FAIL {n}: no such theorem"
    | some info =>
      let ax ← collectAxioms n
      let bad := ax.toList.filter fun a => !allowed.contains a
      if info.type == ty && bad.isEmpty then IO.println s!"RESULT PASS {n}"
      else IO.println s!"RESULT FAIL {n}: stored type is the statement = {info.type == ty}, other axioms = {bad}"
  let extra : List Name := $extra
  for n in extra do
    unless (← getEnv).contains n do
      IO.println s!"BUNDLE FAIL {n}: no such theorem"
      continue
    let ax ← collectAxioms n
    let bad := ax.toList.filter fun a => !allowed.contains a
    if !bad.isEmpty then IO.println s!"BUNDLE FAIL {n}: other axioms = {bad}"
  IO.println "BUNDLE CHECKED"
#eval $size
LEAN
out=$(lake env lean "$dir/Check.lean" 2>&1) || out="$out"$'\n'"error checking theorems"
echo "$out" | grep '^RESULT' | sed 's/^RESULT /      /'
bad=$(echo "$out" | grep -E 'RESULT FAIL|error')
[ "$(echo "$out" | grep -c 'RESULT PASS')" = "$count" ] || bad="$bad"$'\n'"$(echo "$out" | grep -c 'RESULT PASS') of $count results pass"
report "each of the $count results has the exact statement as its stored type and uses only propext, Classical.choice, Quot.sound" "$bad"
bundleBad=$(echo "$out" | grep -E '^BUNDLE FAIL|error')
echo "$out" | grep -q '^BUNDLE CHECKED$' || bundleBad="$bundleBad"$'\n'"certificate check did not finish"
report "verification certificate checks with allowed axioms" "$bundleBad"
echo "$out" | grep "instructions"

full=$(lake build 2>&1) || full="$full"$'\n'"lake build failed"
report "the full lake build passes (other targets can have sorry)" "$(echo "$full" | grep -E '^error|lake build failed')"

if [ $pass = 1 ]; then echo "ALL PASS  $K"; else echo "NOT ACCEPTED  $K"; exit 1; fi
