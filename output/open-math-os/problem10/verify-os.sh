#!/bin/sh
# Use an existing Mathlib package cache without updating or writing to it.
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
packages=$(CDPATH='' cd -- "${1:?Pass the path to an existing .lake/packages directory}" && pwd)
version="+$(cat "$packages/mathlib/lean-toolchain")"
printf 'Mathlib '
git -C "$packages/mathlib" rev-parse HEAD
lean "$version" --version
LEAN_PATH=''
for name in Cli LeanSearchClient Qq aesop batteries importGraph mathlib plausible proofwidgets; do
  path="$packages/$name/.lake/build/lib/lean"
  if test -d "$path"; then
    LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$path"
  fi
done
export LEAN_PATH
cd "$here/ultramath"
file=GPFTribonacci.lean
if test "$version" = "+leanprover/lean4:v4.37.0-rc1"; then
  # The case label of Nat.strong_induction_on changed between these toolchains.
  file=GPFTribonacci437.lean
  sed 's/^  | h n ih =>/  | ind n ih =>/' GPFTribonacci.lean | cmp - "$file"
fi
echo "Checking $file"
lean "$version" "$file"
