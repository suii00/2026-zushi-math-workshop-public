#!/usr/bin/env bash
# Rebuild the Stage 1/2 inputs consumed by generate_upload.py.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"
cd "$ROOT"
WORK=.scratch/prove2me-sumperm
BUILD="$ROOT/.scratch/prove2me-sumperm-source-build"
mkdir -p "$WORK" "$BUILD/SumPerm"
export LEAN_PATH="$BUILD:${LEAN_PATH:-}"
for m in Defs Interval Reflection TwoMatching Main; do
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -o "$BUILD/SumPerm/$m.olean" "SumPerm/$m.lean"
done
cp .skill/prove2me/scripts/extract_decl_graph.lean "$WORK/extract_decl_graph.lean"
cp .skill/prove2me/scripts/extract_sketch_info.lean "$WORK/extract_sketch_info.lean"
python3 - <<'PY'
p='.scratch/prove2me-sumperm/extract_decl_graph.lean'
s=open(p).read()
assert s.count('import SumSquares') == 1
assert s.count('let projPrefix := `SumSquares') == 1
s=s.replace('import SumSquares','import SumPerm.Main').replace('let projPrefix := `SumSquares','let projPrefix := `SumPerm')
open(p,'w').write(s)
PY
(cd "$WORK" && lean extract_decl_graph.lean)
for m in Defs Interval Reflection TwoMatching Main; do
  lean --run "$WORK/extract_sketch_info.lean" "SumPerm/$m.lean" SumPerm > "$WORK/$m.sketch.jsonl"
done
python3 - <<'PY'
import json
from pathlib import Path
w=Path('.scratch/prove2me-sumperm')
rows=[json.loads(x) for x in (w/'decl_graph.jsonl').read_text().splitlines()]
assert len(rows)==82
assert sum(r['startLine']>0 for r in rows)==69
print('Stage 1/2 extraction: 82 rows, 69 source declarations')
PY
