# Sharp asymptotic rate for signed MOD225 packing

Assign each input bit a disjoint set of binary positions, each containing that bit or its complement. Require the effective coefficient of every input bit to be the same unit modulo 225. Across any $T$ complete 60-position periods, such a packing has at most $\lfloor53T/2\rfloor$ independent input bits. The exact density $53T/2$ is attained precisely when $30$ divides $T$. The first attaining block packs 795 input bits in 1,800 positions. The asymptotically optimal rate in this model is $120/53$ positions per input bit, with a fixed leading phase and fixed low heap tails allowed. [Exact certificate and verifier](audit_repeated_packing225.py) · [Replay output](audit-repeated-packing225.log)

For every positive integer $T$, the exact maximum is $\lfloor 53T/2\rfloor$, except that one must be subtracted when $T$ is even and is not divisible by 30. The lower certificates also cover all odd remainders modulo 30. [Exact formula and finite constructions](packing-attainment225.md) · [Lean verification of the optimal layout against the game](OptimalCounting225.lean) · [Kernel output](optimal225-lean.log)

## Upper bound by weights on the residues

The powers of two modulo 225 have order 60. The 60 powers and their negatives are exactly the 120 units, with no repeats. Therefore a cyclic shift of the bit indices in each period, together with a possible reversal of every sign, reduces the common unit coefficient to 1. For a coefficient residue $r$ assign the weight of its unit magnitude $\min(r,225-r)$. The certificate uses integer weights from one to four, and the weights of the sixty columns in one period sum to 106.

The finite verification treats a signed support as a walk on the 225 residues. Using a bit of unit magnitude $a$ moves by $a$ or $-a$ and costs its assigned weight. The shortest walk from 0 to 1 costs four. Thus even a support spanning many periods must pay at least four. Disjoint support sets in $T$ periods share at most $106T$ total weight, proving the bound. This includes the upper bound 26 for one period. A separate single-period audit also reaches 26 by direct enumeration. [Independent one-period replay](audit-joint-packing225.log)

## Which block sizes attain the exact density

Equality at $53T/2$ forces the use of every position, since every column has positive weight, and each used support has cost exactly four. The modular certificate gives each unit magnitude a second, signed integer weight and a tag modulo 15. The second weights sum to zero per period and are nonnegative on every cost-four support with coefficient 1. Hence equality uses only supports whose second weight is zero. Such supports all have tag zero modulo 15, while the sum of tags per full period is one. Therefore $T\equiv0\pmod{15}$. Integrality of $53T/2$ also forces even $T$, so $30$ divides $T$. The independent replay checks this over all residue walks of exact cost at most four, carrying the coefficient, second weight and tag in its state. This includes arbitrary repetition of unit magnitudes. In particular, the two-period maximum is 52, achieved by repeating the one-period construction. [Independent modular verifier](audit_repeated_packing_congruences225.py) · [Replay output](audit-repeated-packing-congruences225.log)

## Attaining the rate

The lower certificate contains 54 signed support types with integral multiplicities. Each type sums to 1 modulo 225 and uses exactly four units of weight. Every unit magnitude occurs exactly 30 times, so the verifier assigns every occurrence to a distinct physical position among the 30 periods, reversing the sign when the exponent has the other residue of the signed pair. The resulting 795 sets use all 1,800 positions. The verifier checks the actual power-of-two sum of each set.

A positive coefficient at a position uses the input bit there, and a negative coefficient uses its complement. The complement adds a fixed offset independent of the input. The leading binary word cancels that offset modulo 225 and places the query above the preperiod. Concatenating 1,800-position blocks preserves every coefficient modulo 225 because $2^{1800}\equiv1\pmod{225}$. A partial last group can be filled with constant zero inputs. The certified row-37 fibre therefore turns the packing into a literal projection for MOD225 at every input length. [Fixed row-37 game theorem](GameCounting225.lean)

The common-coefficient hypothesis is necessary when wiring into this singleton fibre. Suppose the shared high word $z$ always lies in the certified periodic range and its output is accepted just when $z\equiv6\pmod{225}$. If a literal projection on $n\ge m+1$ inputs realizes MOD$_m$, write $z=z_0+\sum_i \beta_i x_i$. The all-zero assignment gives $z_0\equiv6$. For any two indices $i,j$ take two assignments of weight $m$ that differ only by swapping their values at $i,j$. Both are accepted, so $\beta_i\equiv\beta_j\pmod{225}$. The common residue has additive order exactly $m$ because the weights from 1 through $m-1$ are rejected and weight $m$ is accepted. Thus the position bounds apply to arbitrary literal wiring of the shared high word for this query, with positions counted once in that word. Padding up to the next 60-position boundary handles a final incomplete period with bounded overhead.

## Proper divisors of 225

For $m\in\{3,5,9,15,25,45,75\}$, take the common coefficient $g=225/m$ in the same row-37 fibre. Every binary position has a unit coefficient modulo 225, so an input with prescribed nonunit coefficient needs at least two positions. This bound is attained for each proper divisor. [Exact two-position construction](audit_nonunit_packing225.py) · [Replay output](audit-nonunit-packing225.log)

On unit residues retain the edges from $a$ to $a+g$ modulo 225 when both endpoints are units. Each edge gives a signed two-position support with coefficient $g$, by subtracting its first endpoint from its second. The original cycles before deleting nonunits are the cosets modulo $g$. Negation pairs distinct cosets containing units because $g>1$ is odd, so retaining one coset per pair identifies the vertices with the signed unit magnitudes available in one period. If $g$ contains exactly one of the primes 3 and 5, the missing prime $p$ removes every $p$-th vertex along each retained cycle. This leaves paths on $p-1$ vertices, which have even size and can be paired along the path in one period. If both primes divide $g$, every vertex in a retained coset is a unit. Take every edge of each cycle once across two periods, using two distinct copies of each magnitude. This gives 30 inputs per 60 positions for $m=9,25,45,75$, and 60 inputs per 120 positions for $m=3,5,15$.

## Unit coefficients with positive literals

With positive input literals alone, cyclic shifts reduce the common unit coefficient to either $1$ or $-1$. The positive powers of two modulo 225 give exactly the 15 representatives of each residue class in $1,2,4,8$ modulo 15. Give each position its least residue modulo 15 as a weight. A support for $-1$ then weighs at least 14, with total weight 225 per period. For common coefficient $1$, raise the weight of the position type $2^0$ from one to 16. A support of original weight one must be a singleton, and the only such singleton with coefficient $1$ modulo 225 is precisely that position type. All other supports for $1$ have original weight at least 16 because it is congruent to one modulo 15. The increased total weight is 240 per period, giving an upper bound of 15 inputs per period for coefficient $1$. Thus the larger bound $225/14$ per period applies to positive-literal packing over both unit classes. [Verifier](audit_positive_packing225.py) · [Replay output](audit-positive-packing225.log)

To attain it, take the templates $(4,4,4,2)$ once, $(8,4,2)$ eleven times, $(8,2,1,1,1,1)$ twice, and $(8,1,1,1,1,1,1)$ once. Each template has sum 14, and together they use each residue class $1,2,4,8$ exactly 14 times. Expand a template $(r_i)$ into 15 supports by replacing every entry with $r_i+15((t_i+s_i k)\bmod15)$ for $k=0,\ldots,14$. Choose $\sum_i t_i=14$ and slopes $s_i$ that are units modulo 15 and sum to zero. An even number of entries allows pairs $(1,-1)$, and for an odd number one can first use $(1,1,-2)$. Every support sums to $-1$ modulo 225, and each expanded entry visits all representatives of its class. The resulting 225 supports use all 840 positions across fourteen periods. The positive-only asymptotic minimum is therefore $56/15$ positions per input. The exact density $225T/14$ is attained precisely at multiples of fourteen periods, by coprimality and the repeating construction.

## Nonunit coefficients with positive literals

For the proper moduli, the same template lift is exact. The common coefficient $\beta$ has additive order $m$ modulo 225. After rotating positions, its residue modulo 15 is 0 when $m=3,5,15$, 3 when $m=25,75$, and 5 when $m=9,45$. In the respective cases, assign to each column of residue $r$ the least positive residue of $r$, $4r$, or $8r$ modulo 15. These assignments permute the weights $1,2,4,8$ and cost 225 per period. Any support has positive total weight congruent to 0, 12, or 10, respectively. This gives the lower bounds on positions per input in the table.

| Modulus $m$ | Template multiplicities | Columns per input |
| --- | --- | ---: |
| 3, 5, 15 | One $(1,2,4,8)$ | $4$ |
| 9, 45 | Two $(1,4)$ and one $(2,2,8,8)$ | $8/3$ |
| 25, 75 | Twelve $(1,2)$, two copies of a six-entry tuple of eights, and one twelve-entry tuple of fours | $16/5$ |

For a template with sum $s$, the lift now chooses $\sum_i t_i=(\beta-s)/15$. Every lifted template has coefficient $\beta$ modulo 225 and visits all representatives of every displayed residue class. The templates in each table row use every residue class equally often. They attain the bound in one, two or twelve periods, respectively, in the certified row-37 singleton fibre. [Exact replay of all positive-literal cases](audit-positive-packing225.log)

```sh
python3 -B research-round-16/pass/circuits/audit_repeated_packing225.py
python3 -B research-round-16/pass/circuits/audit_repeated_packing_congruences225.py
python3 -B research-round-16/pass/circuits/audit_nonunit_packing225.py
python3 -B research-round-16/pass/circuits/audit_positive_packing225.py
```
