# PTXLib

Dependencies:
- Lean 4.36.0
- Python 3.9+

## Build

Run all commands from the repo root. `PTX/Agent/<kernel>/` already contains
the original kernel (`KernelA.lean`), the rewrite (`KernelB.lean`) and
proofs. Can build and check without translating the PTX first or running the agent.

```sh
(cd PTX && lake build)
```

Compare all four `KernelA.lean` files with the PTX in `references/`

```sh
python3 workflow/ptx_to_dsl.py check
```

Check the 13 theorems about execution and memory in `PTX/Agent/Model/Main.lean`

```sh
bash workflow/check.sh Model
```

Check plain GEMM, FlashAttention and the first and second MoE GEMM calls

```sh
bash workflow/check.sh Plain
bash workflow/check.sh FlashAttention
bash workflow/check.sh Moe1
bash workflow/check.sh Moe2
```

Each command checks the PTX translations of A and B, nine proofs in
`Main.lean` and `VerifiedRewrite` in `Verified.lean`

## Run the agent

Install the [Codex CLI](https://developers.openai.com/codex/cli/) and create
an [OpenAI API key](https://platform.openai.com/api-keys). In Bash or zsh,
run the line below and paste the key.

```sh
read -rs OPENAI_API_KEY && export OPENAI_API_KEY
```

Run the agent on all four kernels in order. The script stops on the first failure.

```sh
python3 workflow/run_agent.py Plain FlashAttention Moe1 Moe2
```

To run just Plain GEMM and specify the model, use

```sh
python3 workflow/run_agent.py Plain --model gpt-6.3-astra
```

For each kernel, `run_agent.py` runs `ptx_to_dsl.py` on the PTX in
`references/` to generate `KernelA.lean` in a temporary directory.
`KernelB.lean` starts as a copy of A. Codex uses `workflow/agent.md` to
optimize B and prove all nine obligations in `Main.lean`


The script runs `check.sh` in a fresh copy. If the checks pass, it runs
`dsl_to_ptx.py` and saves both PTX files in `workflow/runs/<kernel>-*/`

## Optional translations

To overwrite all four `KernelA.lean` files with translations of the PTX in
`references/`, run

```sh
python3 workflow/ptx_to_dsl.py write all PTX
```
