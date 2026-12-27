#!/bin/sh
set -eu
cd "$(dirname "$0")"

build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
export LEAN_PATH="$build_dir"
checker="$(lean --print-prefix)/bin/leanchecker"

lean --version
for module in Core DisjunctiveSum PathFour OpenProblemThree ZeroReduction Consequences Invariance Observation; do
  echo "Checking $module"
  lean -DwarningAsError=true -o "$build_dir/$module.olean" "$module.lean"
  "$checker" "$module"
done

cat > "$build_dir/Audit.lean" <<'EOF'
import Consequences
import Invariance
import Observation

open CircularNim.Regular

#print axioms path_four_p_iff
#print axioms cycle_adjacent_zeros_moves
#print axioms cycle_adjacent_zeros_p_iff
#print axioms cycle_single_zero_p_iff
#print axioms problemThree_sg
#print axioms problemThree_classification_iff
#print axioms problemThree_no_nonzero_binary_invariant
#print axioms path_three_p_iff
#print axioms path_three_sg_center_zero
#print axioms cycle_separated_zeros_p_iff
#print axioms path_five_second_zero_p_iff
#print axioms cycle_six_no_nonzero_binary_invariant
open CircularNim.Observation
#print axioms pair_agreement
#print axioms single_cycle
#print axioms positive_pair
#print axioms even_mixed
#print axioms odd_mixed
#print axioms negative_pair
#print axioms from_window
EOF

lean "$build_dir/Audit.lean"
