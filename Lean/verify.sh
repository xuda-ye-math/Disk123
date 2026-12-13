#!/usr/bin/env bash
# Rebuild the kernel proof, query the public statements and walk dependencies.
# Requires elan with access to the pinned Lean toolchain.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
case "${1:-}" in
    --cache) lake exe cache get ;;
    "") ;;
    --help|-h)
        echo "Usage: bash Lean/verify.sh [--cache]"
        echo "Use --cache on first setup to download mathlib's build cache."
        exit 0 ;;
    *) echo "Expected no arguments or --cache." >&2; exit 2 ;;
esac

lake env lean --version
lake build Certified
check() {
    local captured
    # Test the tool's exit status first. A truncated or changed output also fails.
    captured=$(lake env lean "tests/$1")
    if ! diff -u "tests/expected/$2" <(printf '%s\n' "$captured"); then
        echo "Output of $1 differs from tests/expected/$2." >&2
        return 1
    fi
    printf 'PASS  %s matches tests/expected/%s.\n' "$1" "$2"
    if [[ "$1" == "Audit.lean" || "$1" == "Correspondence.lean" ]]; then printf '%s\n' "$captured"; fi
}
check CheckCertified.lean lean_certified.txt
check Alignment.lean lean_alignment.txt
check Refinement.lean lean_refinement.txt
check Audit.lean lean_audit.txt
check Independent.lean lean_independent.txt
check Paths.lean lean_paths.txt
check Examples.lean lean_examples.txt
check Rows.lean lean_rows.txt
check BinaryExample.lean lean_binary_example.txt
check Article.lean lean_article.txt
check Correspondence.lean lean_correspondence.txt
printf '%s\n' 'PASS  Disk123.Certified.euclidean and the accompanying theorems.'
