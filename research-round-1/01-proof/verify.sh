#!/bin/sh
set -eu
cd "$(dirname "$0")"
build_dir=$(mktemp -d)
trap 'rm -f "$build_dir"/Table.olean "$build_dir"/Game.olean "$build_dir"/Finite.olean "$build_dir"/Period.olean "$build_dir"/Counterexample.olean "$build_dir"/ExactPeriod.olean "$build_dir"/FullGame.olean; rmdir "$build_dir"' EXIT
lean --version
for module in Table Game Finite Period Counterexample ExactPeriod FullGame; do
  echo "Checking $module"
  LEAN_PATH="$build_dir" lean -o "$build_dir/$module.olean" "$module.lean"
done
