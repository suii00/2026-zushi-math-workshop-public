# Priority 3 (`sprint-p14-d3/`) Reproduction Guide

## Compiler & Environment Requirements
- **C++ Standard**: Tested and verified on all 25 retained `.cpp` files with **`clang++ -O2 -std=c++20`**.
  ```bash
  bin=$(mktemp) && clang++ -O2 -std=c++20 sprint-p14-d3/<file>.cpp -o "$bin" && "$bin" && rm -f "$bin"
  python3 sprint-p14-d3/p14d3_ledger_audit.py
  ```
- **Verification Scope Distinction**:
  - `Lean 4.36`: General cut theorem **Candidate A** (`Problem14.edge_split_type2_absorption`) is verified in [../lean/problem14-cut-reductions/EdgeSplitType2.lean](../lean/problem14-cut-reductions/EdgeSplitType2.lean).
  - `Exhaustive C++ checks`: Per-configuration checks enumerate planar chord sets on the listed outer vertices × all non-crossing partitions of $W$, testing exact `Lemma 3`/`3B`/`3C`/`CandAChecker` conditions (with `check_homomorphic_ids` checking single-vertex boundary pinching only).
  - `AdvG1=...` / `500/500` / `900/900`: **Non-exhaustive random adversarial sanity checks** on sampled outer graphs $G_1$ verifying the C++ checker implementation has no bug.

## Saved Verification Logs (`logs/`)
- [logs/p14d3_ledger_audit.log](logs/p14d3_ledger_audit.log) — Discharging Pattern & LP Audit (`377` 5-face, `92` 6-face, `exit=0`)
- [logs/p14d3_ledger_check_b1strong.log](logs/p14d3_ledger_check_b1strong.log) — `B1-strong` all-14-chords pure L3+L3C (`380/380`, `exit=0`)
- [logs/p14d3_ledger_test_c1_p2.log](logs/p14d3_ledger_test_c1_p2.log) — `C1` with second needy face (`845/845`, `1049/1049`, `exit=0`)
- [logs/p14d3_cut_step1.log](logs/p14d3_cut_step1.log) — `R16b` Embedding A all 6 chord sets (`25/25`, `exit=0`)
- [logs/p14d3_cut_verify_c1_r16b.log](logs/p14d3_cut_verify_c1_r16b.log) — `C1` Fail #1/#2 planar-separated check (`exit=0`)
- [logs/p14d3_gap24_gap2.log](logs/p14d3_gap24_gap2.log) — Gap 2 `G2-1a..h`, `G2-2a..b`, `G2-3a..b` (`FAIL=0`, `exit=0`)
- [logs/p14d3_gap24_gap4.log](logs/p14d3_gap24_gap4.log) — Gap 4 (`4a–4e` neutral `(4,4)`-neighbor suites, ~79s, `exit=0`; note the base runs `4d-i` (`FAIL=2`) and `4e-sub1` (`FAIL=8`) in this file are superseded/closed for neutral `(4,4,3,3,3)` and `(4,4,3,3,3,3)` `(4,4)`-neighbors in [logs/p14d3_gap24_leftovers.log](logs/p14d3_gap24_leftovers.log))
- [logs/p14d3_gap24_leftovers.log](logs/p14d3_gap24_leftovers.log) — Closes `4d-i` (`4d-i + F3`: `414/414`, `1089/1089` via L3 + `CandA`, `FAIL=0`), `4e-sub1` (`4e-sub1 + F5`: `2425/2425`, `6774/6774`, `FAIL=0`), and `4c-iv` (`12080/12080`, `FAIL=0`) (~59s, `exit=0`)
- [logs/p14d3_gap13_verify_clean.log](logs/p14d3_gap13_verify_clean.log) — Clean `1b/1c/1d H_20`, `Gap 3 (2,3)` 6-face (`4013/4013`), `H_15` (`exit=0`)

## Retained Source Files (25 `.cpp` + 1 `.py`)
All 25 `.cpp` files compile cleanly with `clang++ -O2 -std=c++20`:
- Cut theorem & No-Go checks: `p14d3_cut_r16b_extra.cpp`, `p14d3_cut_step1.cpp`, `p14d3_cut_test_candA.cpp`, `p14d3_cut_verify_all.cpp`, `p14d3_cut_verify_all2.cpp`, `p14d3_cut_verify_c1_r16b.cpp`
- Discharging ledger checks: `p14d3_ledger_audit.py`, `p14d3_ledger_check_b1strong.cpp`, `p14d3_ledger_check_gaps.cpp`, `p14d3_ledger_check_gaps2.cpp`, `p14d3_ledger_check_gaps3.cpp`, `p14d3_ledger_test_c1_p2.cpp`
- Gap 1 & Gap 3 checks: `p14d3_gap13_complete_audit.cpp`, `p14d3_gap13_diag2.cpp`, `p14d3_gap13_enum.cpp`, `p14d3_gap13_explore.cpp`, `p14d3_gap13_extra.cpp`, `p14d3_gap13_g1mod_test.cpp`, `p14d3_gap13_g3_diag.cpp`, `p14d3_gap13_h20_test.cpp`, `p14d3_gap13_ring_allchords.cpp`, `p14d3_gap13_verify_clean.cpp`
- Gap 2 & Gap 4 checks: `p14d3_gap24_4e_sep.cpp`, `p14d3_gap24_gap2.cpp`, `p14d3_gap24_gap4.cpp`, `p14d3_gap24_leftovers.cpp`
