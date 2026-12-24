# Minimum widths for equal-residue binary blocks

Fix an odd high-word period $q$ and a target $m>1$ dividing $q$. Give each input a contiguous block of the same width $k$. The block may depend on its position and on its own input bit. In this encoding model the high word must be congruent to $r+\beta\sum_i x_i$ modulo $q$, with $\beta$ of additive order $m$. The fixed leading word may depend on the input length and sets the phase $r$. The calculation gives exact minimum widths for this model. [Verifier](audit_uniform_blocks.py) · [Exact results and witness parameters](audit-uniform-blocks.log)

Let $R=2^k$ and number the blocks from the low end. If the block at index $i$ changes by $h_i$ when its bit changes from zero to one, varying just that bit gives the necessary condition $h_i\equiv\beta R^{-i}\pmod q$. With positive input literals, the achievable changes are all integers from zero to $R-1$. Allowing complemented input literals gives every integer from $-(R-1)$ to $R-1$. For example, realize a negative change $-h$ by a block with value $h(1-x_i)$. Its constant contribution goes into the phase, which can be set by a fixed leading word because $R$ is invertible modulo $q$. Choosing a sufficiently large representative of that leading residue also puts the query beyond the row preperiod.

The inverse-radix orbit of $\beta$ is finite. Every residue of the orbit must have a representative in the appropriate digit interval for the encoding to work at every input length. This is sufficient by selecting these representatives in repeating order. Thus for each width, exhaust the slopes $(q/m)u$ with $\gcd(u,m)=1$ and check the largest required positive or balanced residue in its orbit. In the game applications, the chosen displacement fibre has one accepted residue on a coset of the order-$m$ subgroup. The fixed prefix sets the intercept to this accepted residue. [Certified row 35 fibres](row35-counting.md) · [Certified row 37 fibre](GameCounting225.lean)

| Fixed row | Target $m$ | High-word period $q$ | Positive literals | Positive and complemented literals |
| ---: | ---: | ---: | ---: | ---: |
| 10 | 5 | 5 | 2 | 2 |
| 27 | 3 | 15 | 4 | 3 |
| 27 | 15 | 15 | 4 | 3 |
| 35 | 9 | 45 | 6 | 3 |
| 35 | 45 | 45 | 6 | 5 |
| 37 | 25 | 225 | 8 | 7 |
| 37 | 75 | 225 | 8 | 7 |
| 37 | 225 | 225 | 8 | 7 |

For example, row 35's MOD9 encoding with complemented literals alternates changes $5$ and $-5$ in three-bit blocks because $8\cdot(-5)\equiv5\pmod{45}$. The least positive-only width for that fibre is six. For MOD225 the eight-bit construction has a positive-digit witness whose largest digit is 211. A seven-bit signed orbit has largest required magnitude 112, and every signed six-bit orbit requires a magnitude greater than 63. The search also reports the minima for the abstract case $q=m$ for every listed target. Widths in this table assume one equal-width block per input with the same effective coefficient modulo $q$. Joint blocks containing several input bits and other position encodings can use fewer bits per input. [Eight-bit Lean construction](PackedCounting225.lean)

```sh
python3 -B research-round-16/pass/circuits/audit_uniform_blocks.py
```
