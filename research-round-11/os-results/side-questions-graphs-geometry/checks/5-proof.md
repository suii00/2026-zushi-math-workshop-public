# Problem 14, lane D: good/unique-path edge-labellings

## Main outcomes

1. **The published candidate identity `f(n)=b(n)` is false at `n=10`.** An explicit 10-vertex graph with 16 edges and labels `1,...,16` is good. The exhaustive certificate in `verify.py` checks the original definition directly. Together with Mehrabian–Mitsche–Prałat (MMP), Theorem 1, this gives **f(10)=16**, whereas **b(10)=15**.
2. The same paper's matching-join construction then gives good graphs on `n=10*2^k` vertices with **b(n)+n/10** edges. Thus the proposed construction is suboptimal by a linear amount on an infinite family, not just at one order.
3. A routine asymptotic corollary of Mehrabian's own Theorem 5 improves the stated `40*Delta` girth bound to girth at least `(2e+epsilon)*Delta` for each fixed `epsilon>0` and sufficiently large `Delta`. This does **not** improve the `O(Delta)` rate or determine the optimal dependence.

No novelty claim is made. The counterexample and the last corollary were not seen in the literature checked, listed at the end.

## Definitions and classes

A labelling is **good** (later called a **unique-path labelling**) if, for every ordered pair of vertices `(u,v)`, there is at most one nondecreasing `u-v` path. Let `f(n)` be the maximum number of edges in a good `n`-vertex graph and let `b(n)=sum_{j=0}^{n-1} s_2(j)`, where `s_2(j)` is the binary digit sum. Classes below are: **(a)** theorem-friendly weak/uniform/asymptotic/finite question; **(b)** small-computation counterexample plausible; **(c)** already solved or nearly immediate; **(d)** comparable to the main problem.

## 1. Exact source question and the counterexample

**Source.** A. Mehrabian, D. Mitsche, P. Prałat, *On the Maximum Density of Graphs with Unique-Path Labelings*, SIAM J. Discrete Math. 27(3) (2013), 1228–1233, Section 3, “Concluding Remarks.”

> “that is, in fact `f(n)=b(n)`?”

URLs: [published-copy PDF](http://math.torontomu.ca/~pralat/papers/2013_edge-labellings.pdf), [arXiv:1211.2641](https://arxiv.org/abs/1211.2641), [DOI](https://doi.org/10.1137/120898528). In the arXiv v1 pagination this is Section 3, pages 9–10; in the linked eight-page published-copy PDF it is Section 3, page 7.

**Quantifier shape.** `forall n: f(n)=b(n)`, a proposed exact equality for every positive integer `n`. It is weaker than the main planar-girth-5 conjecture, but the identity is not an asymptotic statement.

**Classification/status.** Class **(b)**, now **resolved negatively below** by an explicit finite certificate. The general second-order question remains open; see Section 3.

### Theorem 1. `f(10)=16>b(10)=15`.

Let `G` have vertices `0,...,9`. The following list gives **all 16 edges in increasing label order**, with the first edge labelled 1 and the last labelled 16 (`uv` denotes `{u,v}`):

```
05, 17, 38, 49, 19, 09, 26, 58,
15, 28, 36, 47, 48, 06, 27, 39.
```

For example, `05` has label 1, `17` has label 2, and `39` has label 16. There are no repeated edges, and every label is used exactly once.

The original cloud certificate `m1/verify.py` is not bundled. Its [output](m1_verify_rerun.log) is archived here. The [bundled verifier](verify_density_f10.py) checks a different label order on the same graph, as described in [the computation notes](5-compute.md).

The original script uses only the Python standard library. Its function `extend(source,v,visited,last_label)` implements the following recursion:

* its state is precisely an increasing simple path from `source` to `v`, its visited vertex set, and its last edge label;
* it tries every unvisited neighbour whose edge has a larger label, so it enumerates every increasing simple path exactly once;
* whenever it reaches `v != source`, it increments the path count for `(source,v)` and aborts if that count exceeds one.

Because all 16 labels are distinct, every nondecreasing path is in fact strictly increasing, so this enumeration matches the source definition. (Under the standard meaning of a path, no repeated vertices have to be considered.) The following command ran in the cloud m1 directory.

```
python3 verify.py
```

It exited successfully with this output.

```
16 edges; 10 vertices; strict labels 1,...,16
nondecreasing paths enumerated: 86
maximum path multiplicity for an ordered pair: 1
```

Hence `G` is good and `f(10)>=16`. This is a constructive counterexample, not a numerical estimate: correctness of the finite recursion is the proof. As an independent structural check during preparation, all 85 unoriented simple cycles (170 oriented representations) were generated, and every one had at least two local minima, agreeing with BFT Lemma 2.1. No solver result is assumed by the final proof. Additionally, an independent NetworkX run first materialized all 3,892 simple paths without reference to labels; filtering that list produced exactly the same 86 increasing paths and no repeated ordered endpoint pair.

Directly from the digit-sum definition,

```
b(10) = 0+1+1+2+1+2+2+3+1+2 = 15.
```

Finally, MMP **Theorem 1** (Section 1, page 2 of both the arXiv text and linked published copy) states, for every positive integer `n`, that `f(n) <= n log_2(n)/2`. At `n=10`, its hypotheses are exactly those here and give `f(10) <= 16.60964...`; integrality gives `f(10)<=16`. Thus `f(10)=16`.

**Quantifier check.** This single order `n=10` refutes the source's implicit universal identity exactly; there is no change of graph family, notion of path, or density definition.

### Infinite-family consequence

The following is a **derived consequence**, not a separately sourced question.

Define `H_0=G`. To form `H_{k+1}`, take two disjoint copies of `H_k`, add a perfect matching pairing each vertex with its copy, retain the two internal good labellings, and give the new matching edges distinct labels larger than every internal label.

**Join proof.** In a nondecreasing path, after a cross edge no internal edge can follow, since all internal labels are smaller. Two matching edges cannot be consecutive. Therefore a path using a cross edge must end at that edge. For fixed endpoints, its final cross edge is unique (or nonexistent); deleting it leaves a path inside one copy, unique by induction. A cross-edge path and an internal path cannot have the same endpoints because they finish in different copies. Hence `H_{k+1}` is good.

Let `n_k=10*2^k` and `m_k=|E(H_k)|`. Direct induction using `m_0=16` and `m_{k+1}=2m_k+10*2^k` gives

```
n_k = 10*2^k,       m_k = (16+5k)*2^k.
```

On the other hand, write each `0<=j<n_k` uniquely as `j=q*2^k+r`, with `0<=q<=9` and `0<=r<2^k`. Then `s_2(j)=s_2(q)+s_2(r)`. The first contribution is `2^k b(10)=15*2^k`. In the second, each of the `k` binary positions is 1 in exactly `2^(k-1)` values of `r`, so it contributes `10*k*2^(k-1)=5k*2^k`. Consequently

```
b(n_k)=(15+5k)*2^k,       m_k-b(n_k)=2^k=n_k/10.
```

Therefore, for every `k>=0`,

```
f(10*2^k) >= b(10*2^k) + 2^k.
```

This strictly concerns MMP's **construction-specific** function `b(n)`; it does not assert a general lower bound matching `f(n)` up to the same constant, and it does not determine the second-order term.

## 2. The maximum-degree/girth side direction

**Source.** MMP, Section 3, “Concluding Remarks,” same URLs and pages as above.

> “improving the dependence on `Delta` is an interesting research direction.”

Immediately before this, the paper records the bound girth at least `40*Delta` as sufficient.

**Quantifier shape.** Find a smaller uniform function `g(Delta)` such that every graph of maximum degree at most `Delta` and girth at least `g(Delta)` is good. **Class (a).**

**Immediate partial answer.** Mehrabian, *On the density of nearly regular graphs with a good edge-labelling*, **Theorem 5** (arXiv v1 page 4), proves goodness whenever girth is at least `2k`, maximum degree is at most `Delta`, and

```
4*e*k^2*(Delta-1)^(k-1) < k!.
```

URL: [arXiv:1110.2391](https://arxiv.org/abs/1110.2391), [DOI](https://doi.org/10.1137/11085414X).

**Corollary.** For every `c>e`, there is `Delta_0(c)` such that, for `Delta>=Delta_0(c)`, every graph of maximum degree at most `Delta` and girth at least `2c*Delta` is good.

**Proof.** Take `k=floor(c*Delta)` and apply Theorem 5. Stirling's formula gives `log(k!)=k log k-k+O(log k)`. Thus the logarithm of the left side minus `log(k!)` is

```
O(log k) + (k-1)log(Delta-1) - k log k + k
  = -k(log(k/Delta)-1) + O(log k).
```

Since `k/Delta -> c>e`, this tends to `-infinity`; in particular the required strict inequality holds for sufficiently large `Delta`. Also `2k<=2c*Delta`, so the girth hypothesis of Theorem 5 is met. QED.

**Source-quantifier/status caveat.** This is only a constant-factor improvement from `40*Delta` to any constant above `2e`; the requested optimal dependence is **NOT YET** determined. The missing improvement is a genuinely sublinear bound, a smaller optimal linear constant, or a lower bound showing such improvements impossible. The argument is an immediate application of an existing theorem and should be classified as low-novelty technical bookkeeping, not a new method.

## 3. Other sourced items encountered in this lane

The original DAM-2012 paper's full question census belongs to another lane; the following are the side statements in BFT/M/MMP and the later follow-up read here.

| Item, exact short quotation and location | Quantifier and current status | Class |
|---|---|---|
| **Main Problem 14.** “whether 6 can be replaced with 5” — MMP Section 3. | For every planar graph of girth at least 5, does a good labelling exist? Open in the literature checked; not attempted here. Known girth-6 result is MMP's cited Araújo et al. result. | (d) |
| “every graph with girth at least g has a good edge-labeling” — Bode–Farzad–Theis (BFT), footnote 1, page 3, [arXiv:1109.1125v3](https://arxiv.org/abs/1109.1125). | Whether one finite girth threshold works for all graphs. **False:** Mehrabian, Corollary 4, arXiv:1110.2391 page 4, constructs a bad graph of girth `g` for every `g>=3`. | (c) |
| “number ... of critical graphs with girth at least five ... is finite” — BFT **Conjecture 7.1**, Section 7, page 22. | For every `c<4`, finitely many nonisomorphic critical graphs with girth at least 5 and average degree at most `c`. BFT itself declares `c=3` settled immediately after the conjecture; no resolution for `3<c<4` was seen. **NOT YET** beyond that case. | (a), promising but hard |
| “There is no critical graph with average degree less than 3” — BFT **Conjecture 7.2**, Section 7, page 22. | Universal classification with exactly `C_3`, `K_{2,3}`, and BFT Figure 1 excepted. BFT Theorem 1.2 excludes the girth-at-least-5 case. No full classification was seen. **NOT YET.** | (d) |
| “investigate the second order term of the function `f(n)`” — MMP Section 3. | Determine `f(n)-n log_2(n)/2`. My family only improves the lower error for the specific sequence `n=10*2^k`: `f(n)>=b(n)+n/10`. The exact term is **NOT YET** determined. | (a), rank 1 for further work |
| “if G is good then G is `f(tw)`-good” — de Andrade–Araújo–Morelle–Sau–Silva, **Question 1**, “Further research,” page 4, [arXiv:2408.15181v2](https://arxiv.org/abs/2408.15181). | Uniform in every good graph: bound the number of labels by a function only of treewidth. The cited current version explicitly presents it as open; not attempted. | (a) |
| “if G is good then G is `f(Delta)`-good” — same paper, **Question 2**, page 4. It adds the proposed identity `f=identity`. | Uniform label bound by maximum degree only. Open there; not attempted. The identity strengthening would be a possible small-counterexample target, but no counterexample is claimed here. | (a); identity also (b) |
| “FPT parameterized by the size of a modulator to paths with at most four vertices?” — same paper, **Question 3**, page 4. | Asks about GEL or `c`-GEL under that parameter. Open there; not attempted. | (a) |

**Quantifier mismatch to keep visible.** BFT Theorem 1.2 states average degree **strictly less than 3**, whereas Conjecture 7.1 says “at most `c`.” The report relies on BFT's own separate sentence “This paper settles the case `c=3`” rather than silently deducing the non-strict case from the strict theorem.

**Failed extensions / missing lemmas.** The MMP matching recurrence propagates an excess over `b(n)` but gives no corresponding upper estimate on arbitrary orders, so it cannot determine the second-order term. Mehrabian's Theorem 5 is exponential in `k` through both `k!` and `(Delta-1)^(k-1)`; balancing those factors yields linear, not sublinear, girth in `Delta`. BFT's discharging proof is driven by positive charge `sum(6-2d(v))>0` when average degree is below 3, so it does not directly extend to `c>3`; extending it needs a genuinely new reducible configurations or charging scheme.

## 4. Literature/search record and limitations

Full texts read locally from these public sources:

* BFT: https://arxiv.org/pdf/1109.1125 (v3, 23 pages plus appendix), especially Conjecture 1.1, footnote 1, Theorem 1.2, Lemma 2.1, Section 7.
* Mehrabian: https://arxiv.org/pdf/1110.2391 (v1), especially Corollary 4 and Theorem 5.
* MMP: http://math.torontomu.ca/~pralat/papers/2013_edge-labellings.pdf and https://arxiv.org/pdf/1211.2641, especially Theorem 1, Lemma 1 and Section 3.
* de Andrade et al.: https://arxiv.org/pdf/2408.15181 (v2), especially pages 1–4 and the three numbered Further Research questions.
* West REGS status page found and compared in search results: https://faculty.math.illinois.edu/~west/regs/goodlab.html ; direct full-page fetches timed out twice, so no quotation here depends on it.
* OpenAlex records and citing-work lists for MMP (`W1969856863`, DOI 10.1137/120898528): three citing records were returned, of which the relevant research follow-up was the parameterized-complexity paper above. This citation index is not assumed exhaustive.

Search terms used included: `"On the Maximum Density of Graphs with Unique-Path Labellings"`, `"f(n) = b(n)" "good edge-labeling"`, `"good edge-labeling" "second order term"`, `"On the density of nearly regular graphs" arxiv`, `"good edge-labeling" "40" girth maximum degree`, and `site:zbmath.org` with the MMP/BFT titles. The zbMATH-formulated searches returned no usable record. Semantic Scholar returned HTTP 429 and was not used further.

No inaccessible paper's content is guessed. The SIAM publisher PDFs were not required: the full author/arXiv texts identified above were obtained and read. Claims of open status mean only **not seen resolved in this checked literature**, not novelty or exhaustiveness.
