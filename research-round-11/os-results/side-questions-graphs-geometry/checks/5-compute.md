# Entry #5 — recomputation

Both commands below exited 0 in the original cloud workspace. Only
[verify_density_f10.py](verify_density_f10.py) is bundled. Run it from
this directory with `bash reproduce.sh`. The [m1 output](m1_verify_rerun.log)
comes from a separate script held in the cloud workspace.

```sh
python3 .ultramath/graphs-geometry/m1/verify.py
python3 research/side-questions-graphs-geometry/checks/verify_density_f10.py
```

The m1 verifier found 86 nondecreasing paths and endpoint multiplicity 1.
The independently written verifier found 85 simple cycles, all with two local
minima, and separately checked the original definition directly: 86 increasing
paths with endpoint multiplicity 1. It also checked that G minus the low-label
matching has exactly the two-C4-and-connecting-path structure used in the hand
proof, and that exactly 14 cycles have at most one low-matching edge.

A separate run of m1's distinct label order was checked against BFT's cycle
criterion by a fresh script: all 85 cycles again had at least two local minima.
Direct arithmetic gives `b(10)=15`; MMP Theorem 1 gives `f(10)<=16.60964...`,
so integrality gives the exact value `f(10)=16`.

The matching-join arithmetic was also checked symbolically:
`m_k=(16+5k)2^k`, `b(10*2^k)=(15+5k)2^k`, hence their difference is `2^k`.
This computation is auxiliary; the matching-join and pop-count recurrences are
proved in `5-proof.md`.
