# Sprint 1 (`sprint-p14/`) Reproduction Guide

## Compiler & Environment Requirements
- **C++ Standard**: Tested and verified on all 19 retained `.cpp` files with **`clang++ -O2 -std=c++20`**.
  ```bash
  bin=$(mktemp) && clang++ -O2 -std=c++20 sprint-p14/<file>.cpp -o "$bin" && "$bin" && rm -f "$bin"
  ```
- **Machine-Checked Core**: All general cut reduction theorems (`Lemma 3`, `Leaf-Boundary Island Lemma`, `Lemma 3B`, `Lemma 3C`, `Type-2 Absorption`, `5-Band Edge-Split Type-2 Absorption`) are formally verified in Lean 4.36 under [../lean/problem14-cut-reductions/](../lean/problem14-cut-reductions/lakefile.toml).
- *(Verification Scope Note: Per-configuration chord/partition C++ checks enumerate planar girth-$\ge 5$ chord sets and non-crossing partitions deterministically; they are C++ checks rather than Lean proofs per configuration.)*

## Saved Verification Logs (`logs/`)
- [logs/verify_spherering_l3.log](logs/verify_spherering_l3.log) — Explicit MC-free witness `SphereRing(2,0)` (`n=26, m=40`) & Lemma 3 cut (`exit=0`)
- [logs/verify_h12_lemma3.log](logs/verify_h12_lemma3.log) — `H_12` Lemma 3 verification (`exit=0`)
- [logs/verify_b1_strong.log](logs/verify_b1_strong.log) — `B1-strong` initial pure-L3 check (`exit=0`, `SA-FAIL=10` under pure L3; those `10` cases are closed via Lemma 3C in [../sprint-p14-d3/logs/p14d3_ledger_check_b1strong.log](../sprint-p14-d3/logs/p14d3_ledger_check_b1strong.log): `380/380`, `L3=370, L3C=10, FAIL=0`).

## Retained Source Files (19 `.cpp` + 4 `.py`)
All 19 `.cpp` files compile cleanly with `clang++ -O2 -std=c++20`:
- Cut & structural verifiers: `lemma3_t4.cpp`, `lemma3_tester.cpp`, `lemma3_verify_r8.cpp`, `bft_decent_verifier.cpp`, `test_lemma3b.cpp`, `test_lemma3c.cpp`, `verify_b1_strong.cpp`, `verify_h12_lemma3.cpp`, `verify_h16_lemma3.cpp`, `verify_spherering_l3.cpp`, `verify_wave7_allchords.cpp`
- Wave suites & CE hunter: `p14_hunter.cpp`, `test_wave4_batch2.cpp`, `test_wave4_configs.cpp`, `test_wave4_h12_h16_variants.cpp`, `test_wave6_r18_and_h16var.cpp`, `test_wave7_batch2.cpp`, `test_wave7_batch3.cpp`, `test_wave7_residuals.cpp`
- Python scripts: `analyze_2forest.py`, `test_2forest_trials.py`, `test_dsa_and_2forest.py`, `test_global_decomps.py`
