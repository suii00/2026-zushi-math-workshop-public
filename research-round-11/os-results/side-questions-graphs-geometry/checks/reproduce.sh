#!/usr/bin/env bash
# Usage: bash reproduce.sh [directory-containing-m1-through-m8]
set -euo pipefail
if (( $# > 1 )); then
  echo "Usage: bash reproduce.sh [Ultramath run directory]" >&2
  exit 2
fi
checks=$(cd -- "$(dirname -- "$0")" && pwd)
run() {
  printf '\n>>> python3 -E -B %s\n' "${2:-$1}"
  python3 -E -B "$1"
  printf '[exit=0]\n'
}
run "$checks/verify_density_f10.py" verify_density_f10.py

if (( $# == 0 )); then
  echo "Bundled graph check passed. Skipped all 9 unbundled Ultramath scripts."
  exit 0
fi

# The original m7 verifier reads data relative to its own directory.
run_dir=$(cd -- "$1" && pwd)
scripts=(
  m1/verify.py
  m4/verify_f10.py
  m4/verify_hypercubes.py
  m5/notes/verify_examples.py
  m7/verify_certificates.py
  m8/verify_leaf_exchange.py
  m2/sources/verify_lattice.py
  m2/sources/check_general_position.py
  m6/notes/verify_counterexamples.py
)
for script in "${scripts[@]}"; do
  if [[ ! -f "$run_dir/$script" ]]; then
    echo "Missing Ultramath script: $run_dir/$script" >&2
    exit 1
  fi
done
for script in "${scripts[@]}"; do
  if [[ $script == m7/* ]]; then
    (cd "$run_dir/m7" && run verify_certificates.py)
  else
    run "$run_dir/$script" "$script"
  fi
done
echo "Bundled graph check and all ${#scripts[@]} supplied scripts passed."
