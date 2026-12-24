#!/bin/sh
# Run from any directory. Intermediate olean files live outside the project.
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$here/../../.."
work=$(mktemp -d "${TMPDIR:-/tmp}/gpf10.XXXXXX")
trap 'rm -f "$work"/*.olean; rmdir "$work"' EXIT
export LEAN_PATH="$work"
version=+leanprover/lean4:v4.36.0
lean "$version" --version
for src in lean/workshop-api/FiniteOrbit.lean \
  lean/problem10-gpf-tribonacci/GPFTribonacci.lean \
  lean/problem10-gpf-tribonacci/UnaryFour.lean \
  lean/problem10-gpf-tribonacci/Parity.lean \
  lean/problem10-gpf-tribonacci/PrimeSumRuns.lean \
  output/open-math-os/problem10/QuotientPeriod.lean \
  output/open-math-os/problem10/RecurrentPrefix.lean \
  output/open-math-os/problem10/ExactPeriod.lean \
  output/open-math-os/problem10/ProjectiveCode.lean \
  output/open-math-os/problem10/ProjectivePeriod.lean \
  output/open-math-os/problem10/FiniteExact.lean \
  output/open-math-os/problem10/Growth135.lean \
  output/open-math-os/problem10/Balance.lean \
  output/open-math-os/problem10/SixCycle.lean \
  output/open-math-os/problem10/Example15.lean
do
  echo "Checking $src"
  lean "$version" -o "$work/$(basename "$src" .lean).olean" "$src"
done
