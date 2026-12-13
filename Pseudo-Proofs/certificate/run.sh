#!/usr/bin/env bash
# Runs entirely from this directory. No Python packages or downloaded data.
set -euo pipefail
cd "$(dirname "$0")"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
sha256sum --check SHA256SUMS
export PYTHONDONTWRITEBYTECODE=1
python3 local.py
python3 angles.py
python3 cycles.py
python3 example.py
flags=(-std=c++20 -O3 -Wall -Wextra)
if [[ "${OPENMP:-1}" = 1 ]]; then
    flags+=(-fopenmp)
else
    flags+=(-Wno-unknown-pragmas)
fi
if [[ "${CHECK_UB:-0}" = 1 ]]; then
    flags+=(-fsanitize=undefined -fno-sanitize-recover=all)
fi
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}"
for proof in geometry fans; do
    "${CXX:-g++}" "${flags[@]}" "verify_$proof.cpp" -o "$work/$proof"
    "$work/$proof"
done
