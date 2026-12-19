#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
lean --version
for module in Projection Width Precompute Bridge Cuts BooleanSpace Fibers Counts Changes Eliminate Closure FourBits Characterization Minimal Machines Literal Realization Forced CornerBound PlaneFit CapInterval
do
    printf '\n%s\n' "$module.lean"
    lean -DwarningAsError=true -o "$module.olean" "$module.lean"
done
