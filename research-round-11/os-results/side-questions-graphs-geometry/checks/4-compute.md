# Entry #4 — recomputation

These commands ran in the original cloud workspace. The two scripts are
not bundled. The saved outputs are [m7](m7_verify_rerun.log) and
[m5](m5_verify_rerun.log). See the [reproduction notes](../../README.md).

```sh
(cd .ultramath/graphs-geometry/m7 && python3 verify_certificates.py) \
  > research/side-questions-graphs-geometry/checks/m7_verify_rerun.log
python3 .ultramath/graphs-geometry/m5/notes/verify_examples.py \
  > research/side-questions-graphs-geometry/checks/m5_verify_rerun.log
```

Both exited 0. The first checked the exact two dual jump sequences for every
`1<=p,q<=7`, not a random sample. The second exhaustively recomputed the game
for the smallest complete-join example and for `K_3 square K_3`, reproducing
`F=3` to `F=2` after the edge deletion and product value 3, respectively.

The non-isomorphism count was separately re-derived by hand:
`1<=p<=q` and `p+q=n-3` gives `floor((n-3)/2)` pairs. The unique triangle,
its unique degree-two vertex, and the two remaining degrees prevent all other
identifications. The script does not and is not claimed to establish the
all-parameter statement.
