# Single-position MOD9 and MOD45 in row 35

The Lean kernel verifies two literal projections from modular counting to a single losing-position test in fixed row 35 of three-heap Nim with a pass. Each projection works on every finite input list, including an empty list. The previous rows have odd periods dividing 15, so a bounded Boolean combination of queries to those rows cannot compute either modulus. [Lean theorems](GameCounting35.lean) · [Kernel output](game35-lean.log) · [Row periods](../fixed-rows/generated.log) · [Projection bound](audit-bounded-projections.md)

| Modulus | Initial high word | Appended block for bit $x_i$ | Queried heaps after 35 |
| ---: | ---: | --- | --- |
| 9 | 65 | Six bits of value $5x_i$ | $1024z+1,\ 1024z+19$ |
| 45 | 41 | Twelve bits of value $x_i$ | $2048z+1010,\ 2048z+1027$ |

For modulus 9 the high word is $z=5y$, with $y$ starting at 13 and updated by $y\leftarrow64y+x_i$. The certified row word gives a losing position exactly when $y\equiv4\pmod9$. For modulus 45 the high word starts at 41 and updates by $z\leftarrow4096z+x_i$. The row word gives a losing position exactly when $z\equiv41\pmod{45}$. The two widths ensure $64\equiv1\pmod9$ and $4096\equiv1\pmod{45}$. In both cases the low heap tails fit inside their allotted bits, so each output bit is a constant or an input bit.

The Lean proof checks the 9 or 45 residues on the certified block table and uses the row period 46,080 to pass from each residue to all subsequent heights. It then applies the existing binary-block counting lemma to arbitrary input lengths. [Block table certificate and replay](../fixed-rows/block37.md) · [Binary-block counting lemmas](CountingProjection.lean)

With the block table and `CountingProjection.olean` on the Lean search path, replay with

```sh
lean research-round-16/pass/circuits/GameCounting35.lean
```
