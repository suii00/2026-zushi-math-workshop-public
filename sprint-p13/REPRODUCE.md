# Sprint 2 (`sprint-p13/`) Reproduction Guide

## Compiler & Environment Requirements
- **C++ Standard**: **`-std=c++20` is REQUIRED** (`fs_solver.hpp` uses `std::popcount` from `<bit>`, which fails under C++17).
- **Recommended Command**:
  ```bash
  bin=$(mktemp) && clang++ -O2 -std=c++20 -I sprint-p13 sprint-p13/<file>.cpp -o "$bin" && "$bin" && rm -f "$bin"
  ```
- **Shared Header**: [fs_solver.hpp](fs_solver.hpp) (exact Fool's Solitaire solver & invariant helpers; unit-tested by [test_solver.cpp](test_solver.cpp)).
- **Machine-Checked Core**: Note that the All-Trees Theorem itself is independently formalized in Lean 4.36 at [../lean/problem13-all-trees/AllTrees.lean](../lean/problem13-all-trees/AllTrees.lean).

## Saved Verification Logs (`logs/`)
- [logs/test_solver.log](logs/test_solver.log) — Unit test for `fs_solver.hpp` (`exit=0`)
- [logs/verify_all_lemmas.log](logs/verify_all_lemmas.log) — Exhaustive check of tree / connected lemmas (`exit=0`)
- [logs/test_4pocket_k33.log](logs/test_4pocket_k33.log) — Explicit 26-vertex 2-connected bipartite `4-pocket K33-e` SHW separation (`exit=0`)
- [logs/w6_check_all_trees_two_holes.log](logs/w6_check_all_trees_two_holes.log) — Arbitrary two-hole tree lemma check (`exit=0`)
- [logs/w6_check_outerplanar.log](logs/w6_check_outerplanar.log) — 2-connected bipartite outerplanar checks (`exit=0`)

## Retained Source Files (23 `.cpp` + 1 `.hpp` + 5 `.py`)
All 23 `.cpp` files compile cleanly with `clang++ -O2 -std=c++20`:
- `fs_solver.hpp`, `test_solver.cpp`, `verify_all_lemmas.cpp`, `audit_n7.cpp`
- `explore_both_mechanisms.cpp`, `test_greedy_alg.cpp`, `test_bip_algorithms.cpp`, `test_bip_shw_deg3.cpp`, `test_delta3_m1.cpp`, `test_delta3_shw_ge3.cpp`, `test_4pocket_k33.cpp`
- `w5_check_2conn_props.cpp`, `w5_check_l2_noncut.cpp`, `w5_check_p2.cpp`, `w5_check_tight_l2.cpp`, `w5_verify_2conn_h1_h2_n7.cpp`, `w5_verify_block_cut_n7.cpp`, `w5_verify_leaf_block_cases_n6.cpp`
- `w6_check_all_trees_two_holes.cpp`, `w6_check_cycles_and_exhaustive.cpp`, `w6_check_outerplanar.cpp`, `w6_check_trees_n8.cpp`, `w6_test_cycle_vertex_cactus.cpp`, `w6_test_unicyclic_cactus.cpp`
- Python checks: `verify_all_families.py`, `verify_constructions.py`, `verify_hub_and_even_theta.py`, `verify_hub_and_even_theta2.py`, `verify_hub_star_and_even_theta.py`
