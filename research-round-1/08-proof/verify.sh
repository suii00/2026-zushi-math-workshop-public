#!/bin/sh
set -eu
cd "$(dirname "$0")"
build_dir=$(mktemp -d)
trap 'rm -f "$build_dir/Cube.olean"; rmdir "$build_dir"' EXIT
lean --version
python3 - <<'PY'
from pathlib import Path
import hashlib
import re
word = Path("../05-08/08-word-3749.txt").read_bytes()
assert word.endswith(b"\n") and len(word) == 3750 and set(word[:-1]) == set(b"ab")
value = re.search(r"^def word3749 : Nat := (0x[0-9a-f]+)$",
                  Path("Witness.lean").read_text(), re.MULTILINE)
assert value and sum((c == ord("b")) << i for i, c in enumerate(word[:-1])) == int(value[1], 16)
print("Lean literal matches all 3749 letters; SHA-256 (file):", hashlib.sha256(word).hexdigest())
PY
python3 ../05-08/verify_08.py ../05-08/08-word-3749.txt
lean -o "$build_dir/Cube.olean" Cube.lean
LEAN_PATH="$build_dir" lean Witness.lean
