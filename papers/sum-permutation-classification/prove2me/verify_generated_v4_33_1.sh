#!/usr/bin/env bash
# Verify the exact generated Prove2Me upload text against Lean 4.33.1 / 0df444a.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"
cd "$ROOT"
LEAN=/opt/lean.orig/bin/lean
MATHLIB=/opt/mathlib.orig
test -x "$LEAN"
test -d "$MATHLIB/.lake/build/lib/lean"
BUILD="$ROOT/.scratch/prove2me-platform-v4-33-1"
ORIGINAL_BUILD="$BUILD/original"
PLATFORM_BUILD="$BUILD/platform"
rm -rf "$BUILD"
mkdir -p "$ORIGINAL_BUILD/SumPerm" \
  "$PLATFORM_BUILD/Definitions" "$PLATFORM_BUILD/Theorems" "$PLATFORM_BUILD/Solutions"
BASE_PATH=""
for path in "$MATHLIB"/.lake/packages/*/.lake/build/lib/lean \
            "$MATHLIB/.lake/build/lib/lean" /opt/lean.orig/lib/lean; do
  if [[ -d "$path" ]]; then
    BASE_PATH="${BASE_PATH:+$BASE_PATH:}$path"
  fi
done
FLAGS=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)

"$LEAN" --version
printf 'Mathlib toolchain: '; cat "$MATHLIB/lean-toolchain"

# Compile the source in the same target environment for the elaborated-type diff.
export LEAN_PATH="$ORIGINAL_BUILD:$BASE_PATH"
for m in Defs Interval Reflection TwoMatching Main; do
  "$LEAN" "${FLAGS[@]}" -o "$ORIGINAL_BUILD/SumPerm/$m.olean" "SumPerm/$m.lean"
done

python3 - <<'PY' > "$BUILD/node-order.txt"
import json
p=json.load(open('papers/sum-permutation-classification/prove2me/upload_plan.json'))
for n in p['nodes']:
    print(n['name'].replace('.','_'))
PY

export LEAN_PATH="$PLATFORM_BUILD:$BASE_PATH"
for m in Defs Reflection TwoMatching Main; do
  "$LEAN" "${FLAGS[@]}" \
    -o "$PLATFORM_BUILD/Definitions/Def_SumPerm_$m.olean" \
    "prove2me_workspace/Definitions/Def_SumPerm_$m.lean"
done

# A Thm_ file is intentionally a sorry stub. Reject every other diagnostic.
: > "$BUILD/stub-diagnostics.log"
while IFS= read -r n; do
  if ! "$LEAN" -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -o "$PLATFORM_BUILD/Theorems/Thm_$n.olean" \
      "prove2me_workspace/Theorems/Thm_$n.lean" \
      >> "$BUILD/stub-diagnostics.log" 2>&1; then
    cat "$BUILD/stub-diagnostics.log"
    exit 1
  fi
done < "$BUILD/node-order.txt"
python3 - <<'PY'
from pathlib import Path
lines=[x for x in Path('.scratch/prove2me-platform-v4-33-1/stub-diagnostics.log').read_text().splitlines() if x.strip()]
bad=[x for x in lines if 'warning: declaration uses `sorry`' not in x]
assert not bad, '\n'.join(bad)
assert len(lines)==29, len(lines)
print('Stub diagnostics: exactly 29 intentional sorry warnings')
PY

while IFS= read -r n; do
  "$LEAN" "${FLAGS[@]}" \
    -o "$PLATFORM_BUILD/Solutions/Sol_$n.olean" \
    "prove2me_workspace/Solutions/Sol_$n.lean"
done < "$BUILD/node-order.txt"

python3 - <<'PY'
import json
from pathlib import Path
p=json.load(open('papers/sum-permutation-classification/prove2me/upload_plan.json'))
for n in p['nodes']:
    own='import Theorems.Thm_'+n['name'].replace('.','_')
    st=Path('prove2me_workspace',n['theorem_file']).read_text()
    so=Path('prove2me_workspace',n['solution_file']).read_text()
    assert own not in so, (n['name'],'imports its own target')
    assert '\ntheorem solution' in so, n['name']
    assert '\ntheorem '+n['name'] in st, n['name']
    assert '\nlemma solution' not in so and '\nlemma '+n['name'] not in st, n['name']
    assert 'sorry' not in so and 'admit' not in so and 'axiom' not in so, n['name']
print('Solution safety: 29/29 top-level theorem solution; no holes or own-target imports')

names=[n['name'] for n in p['nodes']]
name_list=',\n    '.join('`'+n for n in names)
code='''
open Lean
open SumPerm

run_meta do
  let names : List Name := [
    '''+name_list+''']
  for n in names do
    let some ci := (← getEnv).find? n | throwError "missing declaration {n}"
    IO.println s!"{n}: {← Lean.Meta.ppExpr ci.type}"
'''
Path('.scratch/prove2me-platform-v4-33-1/types-original.lean').write_text('import SumPerm.Main\n'+code)
Path('.scratch/prove2me-platform-v4-33-1/types-platform.lean').write_text(
    '\n'.join('import Theorems.Thm_'+n.replace('.','_') for n in names)+'\n'+code)
PY

LEAN_PATH="$ORIGINAL_BUILD:$BASE_PATH" "$LEAN" "$BUILD/types-original.lean" > "$BUILD/types-original.txt"
LEAN_PATH="$PLATFORM_BUILD:$BASE_PATH" "$LEAN" "$BUILD/types-platform.lean" > "$BUILD/types-platform.txt"
diff -u "$BUILD/types-original.txt" "$BUILD/types-platform.txt"
printf '%s\n' 'Elaborated types: identical (29/29)'
printf '%s\n' 'ALL GENERATED UPLOAD CHECKS PASSED ON LEAN 4.33.1 / MATHLIB 0df444a'
