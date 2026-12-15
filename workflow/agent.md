Optimize {target} from the reference PTX and prove the rewrite in Lean.
Work in PTX/Agent/{target}. The runner translated references/{ref} into
KernelA.lean. KernelB.lean starts as a copy of A. Main.lean has nine open
goals. Write the optimization and all nine proofs from scratch.
{goal}

Read the launch rule in Spec.lean. Optimize the instruction list of {name}B
while preserving the behavior of {name}. The instructions must differ from A.
Keep the tile sizes, layout, header and launch rule fixed.
Use one instruction per line as in KernelA.lean so the translator can read it.
Use only the files in this project. Do not look for previous solutions.

Only edit the following files under PTX/Agent/{target}.
* Change KernelB.lean and Main.lean only between paired --- AGENT lines.
* Write supporting lemmas in Helper.lean and new Lean files in Helper/ as needed.

Replace each skip in Main.lean with a proof. Check well-formedness of B, termination
of A and B, equivalence, existence of a valid launch with multiple blocks,
race freedom of A and B, and safety of A and B. Use the exact hypotheses in
Spec.lean. Leave Verified.lean unchanged. Use no sorry,
admit, new axioms, native_decide or other proof shortcuts.

While iterating, build individual modules from PTX with
LEAN_NUM_THREADS=1 lake build Agent.{target}.Verified
From the project root check the translation with
python3 workflow/dsl_to_ptx.py check {target}
and finish with
bash workflow/check.sh {target}
Use the errors to fix the candidate and proofs. Report what changed, which
checks passed and any remaining failure. Leave the edits in this working copy.
