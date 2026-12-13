#!/usr/bin/env bash
# Build only the optional certificate generators, with no mathlib or proof cache.
# Work in a fresh directory and fail if a single output byte differs.
set -euo pipefail
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")/.."
src=$PWD
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
mkdir -p "$out/Certified/Triangles" "$out/Certified/Fans"
cp -R Engine Engine.lean tools/MakeLong.lean tools/MakePaths.lean tools/MakeBands.lean lean-toolchain "$out/"
cp Certified/Triangles/Guide.lean "$out/Certified/Triangles/"
cd "$out"
cat > lakefile.toml <<'LAKE'
name = "disk123exports"
defaultTargets = ["makelong", "paths", "makebands"]

[[lean_lib]]
name = "Engine"
precompileModules = true

[[lean_lib]]
name = "Certified"

[[lean_exe]]
name = "makelong"
root = "MakeLong"

[[lean_exe]]
name = "paths"
root = "MakePaths"

[[lean_exe]]
name = "makebands"
root = "MakeBands"
LAKE
lake build
.lake/build/bin/makelong hints
.lake/build/bin/paths paths.txt
.lake/build/bin/makebands catalog
python3 "$src/tools/make_long_plans.py" hints --output Plans
python3 "$src/tools/make_paths.py" paths.txt --output Certified/Fans/Routes.lean
python3 "$src/tools/make_catalog.py" catalog/bids.txt --output Certified/Fans/Pool.lean
python3 "$src/tools/make_word_plans.py" --output Plans
python3 "$src/tools/make_band_plans.py" catalog/limits.txt --output Plans
cmp "$src/Certified/Fans/Routes.lean" Certified/Fans/Routes.lean
cmp "$src/Certified/Fans/Pool.lean" Certified/Fans/Pool.lean
diff -rq "$src/Plans" Plans
printf 'PASS  Both data pools and all %s proof modules match byte for byte.\n' "$(find Plans -type f -name "*.lean" | wc -l)"
