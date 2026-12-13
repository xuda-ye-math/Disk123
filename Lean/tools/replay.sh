#!/usr/bin/env bash
# Replay the project declarations through the Lean kernel after building.
# With no arguments include the fast alternative (Computed) and all Plans.
set -euo pipefail
cd "$(dirname "$0")/.."
export LC_ALL=C
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
if [[ $# = 0 ]]; then set -- core native long words bands; fi
for group in "$@"; do
    targets=()
    case $group in
        core)   lake env leanchecker -v Engine Disk123 Certified; continue ;;
        native) lake env leanchecker -v Computed; continue ;;
        long)   sources=(Plans/Long.lean Plans/Triangles/B[0-9][0-9][0-9].lean);;
        words)  sources=(Plans/Words.lean Plans/Fans/W[0-9][0-9][0-9].lean);;
        bands)  sources=(Plans/Bands.lean Plans/Intervals/D[0-9][0-9][0-9].lean);;
        *) printf 'Expected one of: core native long words bands\n' >&2; exit 2;;
    esac
    # The finite plans have no mathlib imports. Limit Lean's search path.
    for source in "${sources[@]}"; do
       name=${source#Plans/}
       name=${name//\//.}
       targets+=("Plans.${name%.lean}")
    done
    # Use disjoint processes for the large reductions. This keeps the
    # peak memory per worker bounded by a single module's environment.
    printf '%s\n' "${targets[@]}" | LEAN_PATH="$PWD/.lake/build/lib/lean" \
       xargs -n 1 -P "${REPLAY_JOBS:-1}" leanchecker -v
done
