# Sprint 3 (`sprint-p04-p02/`) Reproduction Guide

## Compiler & Environment Requirements
- **C++ Standard**: Tested and verified on all 11 retained `.cpp` files with **`clang++ -O2 -std=c++20`**.
  ```bash
  bin=$(mktemp) && clang++ -O2 -std=c++20 sprint-p04-p02/<file>.cpp -o "$bin" && "$bin" [args] && rm -f "$bin"
  ```
- **Lean 4.36 Package**: Full 7-module formalization under [lean/](lean/lakefile.toml) (no Mathlib, zero `sorry`, standard axioms only).
- **Parameterized Binaries (Exact CLI Args)**:
  - `p04_diag8_deep <B> <W>`: Computes rows `b=0..B` up to `A=2^W` (defaults `128 22`; report & log use `64 21`).
  - `p04_48k_rays <N>`: Streams P04 up to `N` (default `32768`; report used `49153`).
  - `p02_g2_deep <B> <W>`: Computes `G(2, b, c)` for `b=2..B`, `c=0..2^W-1` (defaults `80 21`).

## Saved Verification Logs (`logs/`)
- [logs/p04_box_max.log](logs/p04_box_max.log) — Box max / `b*(a)` check (`N=8192`, `exit=0`)
- [logs/p04_diag8_deep.log](logs/p04_diag8_deep.log) — `p04_diag8_deep 64 21` diagonal `d=8` saturation & period `3840` (`exit=0`)
- [logs/p04_wave4_check.log](logs/p04_wave4_check.log) — `(P(0), P(1))` boundary crossing count (`<= 4`) vs `n >= 2` tail growth (`exit=0`)
- [logs/p04_2sync_test.log](logs/p04_2sync_test.log) — 2-synchronized finite-depth patch diversity (`77/77`, `154/155`, `exit=0`)

*(Longer runs such as `p04_51_70_exact.cpp` (`A=28M`), `p04_deep_ladder.cpp` (`A=150M`), and `p02_g2_deep25.cpp` (`C=33.5M`) are retained cleanly for standalone reproduction with `-O2 -std=c++20`.)*

## Retained Source Files (11 `.cpp`)
- P04: `p04_2sync_test.cpp`, `p04_48k_rays.cpp`, `p04_51_70_exact.cpp`, `p04_angle2_search.cpp`, `p04_box_max.cpp`, `p04_deep_ladder.cpp`, `p04_diag8_deep.cpp`, `p04_wave4_check.cpp`
- P02: `p02_g2_deep.cpp`, `p02_g2_deep25.cpp`, `p02_g2_ind.cpp`
