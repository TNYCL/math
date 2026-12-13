#!/bin/sh
# On iki sonucu bağımlılıklarıyla dışa aktarır. İspat verisi yerel kalır.
set -eu
cd "$(dirname "$0")/.."
if [ -x work/tools/lean/bin/lake ]; then
    export PATH="$PWD/work/tools/lean/bin:$PATH"
    export MATHLIB_CACHE_DIR="$PWD/work/tools/mathlib-cache"
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
case "${1:-}" in
    --nanoda|--kernel|--inspect) mode="$1" ;;
    *) printf '%s\n' 'Kullanım  ./verification/external.sh --nanoda | --kernel | --inspect' >&2; exit 2 ;;
esac
[ "$#" -eq 1 ] || exit 2
lake build
mkdir -p work
proof_file="$(mktemp work/lean-export.XXXXXXXX)"
trap 'rm -f "$proof_file"' EXIT
trap 'exit 1' HUP INT TERM
lake env leanexport Ouyang -- \
    Ouyang.ouyang_explicit Ouyang.ouyang_explicit_iff Ouyang.exact_minimum \
    Ouyang.ouyang_1_13 Ouyang.ouyang_function Ouyang.literal_fails \
    Ouyang.sharp_for_sizes Ouyang.bound_iff \
    Ouyang.lev_seventeen Ouyang.lev_family Ouyang.coefficient_failure Ouyang.coefficient_iff > "$proof_file"
python3 verification/check_export.py "$proof_file"
case "$mode" in
    --nanoda) lake env nanoda_bin verification/nanoda.json < "$proof_file" ;;
    --kernel) lake env leanchecker --from-export "$proof_file" ;;
esac
