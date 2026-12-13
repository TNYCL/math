#!/bin/sh
# Yerel taşınabilir Lean kurulumu varsa onu, yoksa sistemdeki Lake aracını kullan.
set -eu
cd "$(dirname "$0")"
if [ -x work/tools/lean/bin/lake ]; then
    export PATH="$PWD/work/tools/lean/bin:$PATH"
    export MATHLIB_CACHE_DIR="$PWD/work/tools/mathlib-cache"
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
if [ "$#" -gt 1 ] || { [ "$#" -eq 1 ] && [ "$1" != "--replay" ]; }; then
    printf '%s\n' 'Kullanım  ./verify.sh [--replay]' >&2
    exit 2
fi
lake build
lake env lean verification/Statement.lean
lake env lean verification/Illustration.lean
lake env lean verification/Arithmetic.lean
lake env lean verification/Worked.lean
python3 verification/check_tables.py
if [ "$#" -eq 1 ]; then
    lake env lean --run verification/Replay.lean
fi
