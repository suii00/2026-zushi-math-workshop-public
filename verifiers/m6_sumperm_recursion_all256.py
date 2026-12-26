#!/usr/bin/env python3
"""Check reflection recursion for every periodically extended length-8 word."""
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "verifiers" / "m6_sumperm_verify.py"
spec = spec_from_file_location("sumperm_verify_source", SOURCE)
assert spec is not None and spec.loader is not None
verifier = module_from_spec(spec)
spec.loader.exec_module(verifier)

failures = []
for word in product([0, 1], repeat=8):
    ok, bad = verifier.check_recursion(list(word), maxn=60)
    if not ok:
        failures.append((word, bad))
        print("FAIL", word, bad)
print("source:", SOURCE)
print("patterns checked:", 256)
print("periodic extension: each length-8 word is repeated by canonical_set")
print("reflection recursion + involution + sum condition, n <= 60: failures =", len(failures))
if failures:
    raise SystemExit(1)
print("ALL 256 RECURSION CHECKS PASSED")
