#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $# == 0 ]] || { printf 'Usage: %s\n' "$0" >&2; exit 2; }
[[ $(uname -s) == Linux ]] || { echo 'Run on the Linux verification host.' >&2; exit 2; }
export PATH="$HOME/.elan/bin:/opt/palomar/bin:$PATH"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1 NUMEXPR_NUM_THREADS=1 BLIS_NUM_THREADS=1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C
unset LEAN_PATH LEAN_SRC_PATH PYTHONOPTIMIZE
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1

command -v bwrap >/dev/null
checker=$(command -v con-ron)
[[ $(lean --version) == *611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9* ]]
config=$(mktemp "$PWD/.lake/kitaev-chiral-check-XXXXXXXX.json")
trap 'unlink "$config"' EXIT
python3 -B - "$config" "$checker" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

path = Path(sys.argv[2]).resolve(strict=True)
digest = hashlib.sha256(path.read_bytes()).hexdigest()
if digest != "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de":
    raise SystemExit("Use the Palomar con-ron revision for Lean 4.36.0")
config = json.loads(Path("comparator.json").read_text())
if config != dict(challenge_module="Challenge", solution_module="Solution",
                  theorem_names=["Kitaev.theorem_I"],
                  permitted_axioms=["propext", "Classical.choice", "Quot.sound"]):
    raise SystemExit("Unexpected project configuration")
config["external_kernels"] = {"con-ron": [str(path), "--jobs=2", "--verified"]}
Path(sys.argv[1]).write_text(json.dumps(config, indent=2) + "\n")
print(f"con-ron --jobs=2 --verified, SHA-256 {digest}")
PY
# A child of the comparator can receive a fresh environment in a namespace.
# The inherited two-CPU affinity also bounds those workers.
cpus=$(python3 -B -c 'import os
ids = sorted(os.sched_getaffinity(0))
print(",".join(map(str, ids[:2])))')
taskset --cpu-list "$cpus" lake comparator --config "$config"
