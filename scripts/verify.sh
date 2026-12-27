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

[[ ${VERIFY_JOBS:-4} == 4 ]] || { echo 'Use VERIFY_JOBS=4 scripts/verify.sh' >&2; exit 2; }
export VERIFY_JOBS=4
exec python3 -B scripts/check.py
