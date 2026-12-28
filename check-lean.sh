#!/usr/bin/env bash
# Author dIHlHIb. AI-generated. No human review.
set -eu
cd "$(dirname "$0")"
build=${LEAN_BUILD_DIR:-.lean-build}
mkdir -p "$build"
export LEAN_PATH="$build"
for name in Distortion Statement Arithmetic Blocks Short Tail Existence Threshold \
            Centers Moments Rationals Nearest Voronoi Transfer Results
do
  printf 'Checking %s.lean\n' "$name"
  lean -j1 -DwarningAsError=true -R lean -o "$build/$name.olean" "lean/$name.lean"
done
printf 'All Lean checks passed.\n'
