# Side-question proofs, counterexamples and exact open gaps

> This report describes a cloud run. The referenced Python scripts, Lean sources and build artifacts are not bundled. See the [archive inventory](../README.md).

**Status: REFUTED as the ledger goal (#2, gate passed); additional PROVED / REFUTED / NOT YET results are separated below.**

The ledger's goal was to settle at least one explicitly sourced side question rather than merely extend numerical tables. Entry #2 is the refutation of Larsson–Manabe–Miyadera Conjecture 3(b), equation (36). It passed the gate as follows (verbatim output):

```text
REFUTED #2. The argument was checked by: model.
  model: PASS: source quantifiers, full game recursion, every mex value, terminal/pass edge case and optional scaling were read against the clean proof and primary PDF; no gap found
  compute: PASS: fresh bottom-up recursion reproduced g and h, both mex values at x=6 and scaled cases a=1..20; final script run exit 0
```

No newness or publication-priority claim is made. “本報告” identifies arguments and counterexamples checked in this run. A later result already present in the literature is classified as a sourced resolution instead. The main conjectures named in the task remain open unless a section here expressly says otherwise.

## Result index and review status

| Ledger | Problem and exact scope | Status | Checks in force |
|---|---|---|---|
| #2 | 04 LMM Conjecture 3(b)/(36) | **REFUTED** | model, compute; goal gate |
| #3 | 07 Conjecture 4 equality + Theorem 8(b) list | **REFUTED** | model, compute |
| #4 | 03 Auxiliary `BB-3` assertion in Theorem 19's proof, not Theorem 19 itself | **REFUTED** | model, compute |
| #5 | 03 derived fourth branch $z_1(c-4)\ge8$ | **PROVED** | model, compute |
| #38 | 03 corrected auxiliary `BB-4` family | **PROVED** | model, compute |
| #14 | 05 derived long-shuffle-square avoidance for every $k\ge4$ | **PROVED** | model, compute |
| #15 | 02 Bardoe two-heap formula + derived three-heap P criterion | **PROVED** | model, compute |
| #18 | 07 corrected complete $n=4$ list in Theorem 8(b) | **PROVED** | model, compute |
| #25 | 05 typical deletion distance, using He–Post Theorem 1.2 | **PROVED** | model, compute |
| #26 | 05 corrected recognition classes (containment/free) | **PROVED** | model; no numerical claim needed a machine computation |
| #30 | 01 ES/Horrocks doubling converse | **REFUTED** | model, compute, lean (**native_decide trust present**) |
| #34 | 06 Rao additive-square side remark, six positive integers | **PROVED** | model, compute, clean Lean rebuild |

No ledger entry uses an OPEN statement as a justification. Entry #16 was retracted solely for a typographical error in the displayed four-word list and replaced by #18. The rejected CN(7,4)/Conjecture-1 argument is not present as a result because CN(7,4) is outside the conjectured families.


---

# 01 — Simplicial Nim：倍加の逆向き

# Clean proof for ledger entry 30

# Problem 01 side result: the doubling converse in simplicial Nim

## Status: REFUTED (with a formally checked finite certificate)

**Source question.** Ehrenborg–Steingrímsson, *Playing Nim on a simplicial complex*, Electron. J. Combin. 3 (1996), #R9, §9, Question 9.1, p. 30, asks, after “Is the position $2\cdot n$ also a zero position on $\Delta$?”, **“Is the converse true?”** The converse is: for every finite simplicial complex $\Delta$ and every position $x$, if $2x$ is a zero (=P-)position, must $x$ be one?

Horrocks, *Winning Positions in Simplicial Nim*, Electron. J. Combin. 17 (2010), #R84, §6, Question 29, p. 12, refuted the forward implication and stated: **“We have not been able to settle the converse question.”** This note settles precisely that remaining converse, not any other part of Question 9.1.

## Counterexample

Let $G$ be the graph on vertices $\{0,1,2,3,4,5\}$ with edges

$$
E(G)=\{03,13,04,14,24,05,15,35\}.
$$

Equivalently, start with $K_{2,3}$, with parts $\{0,1\}$ and $\{3,4,5\}$, add edge $35$, and attach leaf $2$ to $4$. The graph is connected.

Let $\Delta=\Delta(G)$ be Horrocks's **graph complex** (Definition 13, p. 7): its maximal faces are the eight edges. Thus a legal move removes a positive total number of tokens either from one vertex or from the two endpoints of one edge, with arbitrary amounts removed from those one or two heaps. This is exactly Ehrenborg–Steingrímsson's simplicial Nim on a finite complex; it is not the clique complex, so the graph triangles $035$ and $135$ are not playable faces.

Write $\mathbf1=(1,1,1,1,1,1)$ and $r=(1,1,1,1,0,1)$.

**Theorem.** In $\Delta$,

- $\mathbf1$ is an N-position;
- $2\mathbf1=(2,2,2,2,2,2)$ is a P-position.

Moreover, removing the token at vertex $4$ is a legal move $\mathbf1\to r$, and $r$ is a P-position. Consequently $2\mathbf1\in P$ but $\mathbf1\notin P$, refuting the stated converse.

## Proof

Restrict to the finite box $B=\{0,1,2\}^6$, which has $3^6=729$ positions. Every legal option of a position in $B$ remains in $B$. Recursively process positions in increasing order of their token total and put $p$ in $R$ exactly when it has no legal option in $R$. A legal move strictly decreases the token total, so this definition is well-founded.

A standard induction on the token total proves $R=P_B$. If $p\in R$, every option is outside $R$ and hence is an N-position by the induction hypothesis, so $p$ is a P-position. If $p\notin R$, the recursive rule gives an option $q\in R$, which is a P-position by induction, so $p$ is an N-position. The base is the terminal zero position, which belongs to $R$.

The attached Lean certificate defines the same 14 playable faces (six singletons and eight edges), enumerates all $729$ positions, and proves the exact recurrence

$$
 p\in R\quad\Longleftrightarrow\quad
 \text{there is no legal move from $p$ to a member of $R$}
$$

for **every** $p\in B$. It also checks $r,2\mathbf1\in R$, $\mathbf1\notin R$, and the legal move $\mathbf1\to r$. A separately implemented integer-only Python checker recomputes the outcomes and audits both P-set axioms on the entire box. Therefore $r$ and $2\mathbf1$ are P-positions and the move from $\mathbf1$ to $r$ proves $\mathbf1$ is an N-position. $\square$




## 残る範囲と検証上の注意

Horrocks Question 29の前向きは既にHorrocksが反証しており、ここで決着したのは**その逆向きだけ**である。Ehrenborg–Steingrímssonの他の問いやCircular Nim CN(6,2)は対象外である。

Leanの5つの関連定理は全て、通常論理公理のほかに各定理の `_native.native_decide.ax_1_1` を持つ。したがって**Lean部分をkernel-onlyとは呼ばない**。別に書いた `checks/recompute_converse.py` は、 Leanに依存せず、全729局面の選択肢と帰納を検査する。両実装とも exit 0、P-position数70、全面再帰PASSであった。


---

# 02 — Gale’s Nim：2山予想と派生3山判定

# Clean proofs for ledger entry 15

# Problem 02: proofs of two sourced small-heap questions

## Scope and source fidelity

“Gale's Nim” below has the same move rule as Nim, but a position with at
most one nonempty heap is terminal; the player who moved last wins. This is
the `k=1` convention in Matthew Bardoe's `GalesNim` class and agrees with
A8 in R. J. Nowakowski, *Unsolved problems in combinatorial games*, Games
of No Chance 6 (2025), p. 63, PDF p. 9.

The explicit conjecture addressed here is in Matthew Bardoe's public
repository `mbardoe/CombinatorialGameTheory`, `README.md`, at commit
`7a8f0ed5bde3ea1c3aaab01e7abb42eac5f9d8c6`, section
“Gale's Nim Conjectures / Two Pile games”. The current main-branch file
was checked to be identical to this pinned version. It says:

> “The value of a two pile game a b is (a-1)^(b-1)+1”

and immediately adds:

> “There are no two pile games with value 0.”

I read the formula as \(1+((a-1)\oplus(b-1))\), where \(\oplus\) is XOR;
this agrees with the repository's implementation. The second, three-heap
statement below is explicitly **derived** from the repository heading
“Three pile games with value 0” and its listed examples, not attributed to
Bardoe as a universally quantified conjecture.

No novelty claim is made. The proof below was not found in the searched
sources listed in `questions.md`.

## XOR reduction lemma

Let \(u,v\) be nonnegative integers and \(w=u\oplus v\). Among the numbers
\(u'\oplus v\) with \(0\le u'<u\) and \(u\oplus v'\) with \(0\le v'<v\),
none equals \(w\), and every integer \(t\) with \(0\le t<w\) occurs.

**Proof.** Uniqueness of XOR cancellation gives
\(u'\oplus v=u\oplus v\Rightarrow u'=u\), and similarly in the other
coordinate, so the reduction sets omit \(w\). Fix \(t<w\), and let \(k\)
be the most significant bit at which \(t\) and \(w\) differ. Since \(t<w\),
bit \(k\) is 1 in \(w\) and 0 in \(t\); hence it is 1 in exactly one of
\(u,v\), say \(u\). Put \(u'=t\oplus v\). Above bit \(k\), \(u'\) agrees
with \(u\); at bit \(k\), \(u'\) has 0 while \(u\) has 1. Thus \(0\le
u'<u\), and \(u'\oplus v=t\). The other case is identical. QED.

## Theorem 1 — Bardoe's two-heap conjecture: PROVED

For all positive integers \(a,b\), the Sprague–Grundy value is
\[
\boxed{G(a,b)=1+((a-1)\oplus(b-1))}.
\]
Consequently every positive two-heap position is an N-position and no such
position has value 0. A winning move is deletion of either heap, which
ends the game immediately.

**Proof.** Induct on \(a+b\). A deletion reaches the terminal value 0,
while positive proper reductions retain two heaps. By induction, the set
of option values at \((a,b)\) is therefore
\[
\{0\}\cup\{G(x,b):1\le x<a\}\cup\{G(a,y):1\le y<b\}.
\]
Set \(u=a-1\), \(v=b-1\), and \(w=u\oplus v\). By the induction formula
this option set is
\[
\{0\}\cup\{1+(u'\oplus v):0\le u'<u\}
       \cup\{1+(u\oplus v'):0\le v'<v\}.
\]
The XOR reduction lemma shows that \(1+w\) is absent. It also shows that
for every \(t\in\{0,\dots,w-1\}\), the value \(1+t\) is present. Together
with the initial 0, all integers \(0,1,\dots,w\) occur, while \(w+1\)
does not. Hence the mex is \(w+1\), as claimed. The base \(a=b=1\) is
included in the same argument: both reduction families are empty and the
mex of \(\{0\}\) is 1. QED.

## Theorem 2 — derived three-heap P-position criterion: PROVED

For all positive integers \(a,b,c\) in the same game,
\[
\boxed{(a,b,c)\text{ is P}\iff (a-1)\oplus(b-1)\oplus(c-1)=0.}
\]
This verifies and completes the pattern in the repository's heading
“Three pile games with value 0”; it is a derived result, not a quotation
of a universal claim from that source.

**Proof.** Induct on \(a+b+c\). Deleting any heap leaves a positive
two-heap position, which is N by Theorem 1. Thus deletion options never
enter a P-position.

Write \(u=a-1,v=b-1,w=c-1\). Positive proper reductions are exactly the
ordinary Nim reductions of one of \(u,v,w\), with the reduced coordinate
still allowed to be 0. If \(u\oplus v\oplus w=0\), any such reduction
makes the XOR nonzero, and every deletion is N, so the position is P.
If the XOR is nonzero, the XOR reduction lemma applied with the third
coordinate regarded as \(0\oplus z\) (or just the usual highest-set-bit
argument) supplies a reduction of one coordinate that makes the XOR zero.
Concretely, put \(S=u\oplus v\oplus w\), choose a heap whose shifted size
has the highest set bit of \(S\), and replace its shifted size \(u\) by
\(u'=u\oplus S\) (equivalently \(v\oplus w\)). Then \(u'<u\) and
\(u'\oplus v\oplus w=0\), so the corresponding positive-heap reduction
reaches a P-position. The base \((1,1,1)\) is included: its shifted XOR
is 0 and every move deletes a heap. QED.

For example, this gives \((1,t,t)\), \((2,2s+1,2s+2)\), and the listed
positions \((2,3,4),(3,5,7),(3,6,8)\) as P. \((2,3,4)\) has
\(1\oplus2\oplus3=0\).

## Finite checks (not used as proof)

`verify_side_results.py` independently implements the game recursion and
checks Theorem 1 for all \(10{,}000\) ordered pairs \(1\le a,b\le100\) and
Theorem 2 for all \(27{,}000\) ordered triples \(1\le a,b,c\le30\).
The six printed two-heap samples are direct mex calculations. These finite
checks test the implementation only; the unbounded assertions are the
inductions above.




## 残る穴

2山のGrundy公式は完全に解いたが、3山の**全Grundy値**や4山の公式、一般$(h,k)$は示していない。外部公開リポジトリの4山P/N分類は未査読資料として別枠で参照した。その数学的内容を読解し有限検査したが、これを査読済み文献として扱わない。Brouwer/Guy元資料とMeadows–Conoverの(4,2) full proofは未入手。


---

# 03 — Global Fibonacci Nim：補助主張の反例と一つの完全分岐

# Clean proof for ledger entry 4

## Statement

On p. 11 of Larsson–Rubinstein-Salzedo, arXiv:1509.08527v1, the proof of Theorem 19 lists
$$(0,1,z;6)\in\mathcal P\quad\text{if }z\in BB-3\subset AB-2\subset B-1.$$
This auxiliary assertion is false at $z=2$. Theorem 19 itself is not thereby refuted.

From p. 9, $BB-1=\{n:z_1(n-4)\ge8\}=\{4,12,17,25,\dots\}$.
Hence $BB=\{5,13,18,26,\dots\}$ and $2\in BB-3$.
Also $AB-2=\{n:z_1(n-1)\ge5\}$. At $z=2$, $z_1(z-1)=z_1(1)=1<5$,
so $2\notin AB-2$. Thus the displayed inclusion fails.

The game assertion fails too. In $(0,1,2;6)$, remove one stone from the 2-pile, obtaining
$(0,1,1;2)$ with cap 2. The latter is P: either legal move empties one of the two singleton
piles and sets cap 2, after which the opponent empties the other; there is no other move.
Therefore $(0,1,2;6)$ is N.


# Clean proof for ledger entry 5

## Derived branch of the $(3,4,c)$ first-win law

If $z_1(c-4)\ge8$, then removing all three stones from the 3-pile of $(3,4,c;\infty)$
is a legal winning move, reaching $(0,4,c;6)\in\mathcal P$.

This is explicitly a derived partial result, not a complete proof of Question 21 or of
all four branches of Theorem 19.

## Proof

The initial removal is legal at infinite cap and sets the new cap to $2\cdot3=6$.
Apply LRS Theorem 10 to the two nonzero piles, written $(m,m+k;r)=(4,c;6)$,
so $m=4$ and $k=c-4$. Since $F_5=5\le6<8=F_6$, its parameter is $t=5$.

If $z_1(k)=8=F_{t+1}$, case (3) applies because $m=4<5=F_t$. Otherwise the hypothesis
$z_1(k)\ge8$ gives $z_1(k)\ge13=F_{t+2}$ (including $z_1(0)=\infty$), so case (2) applies.
In both cases $(4,c;6)\in\mathcal P$, which is precisely the destination reached.

Sanity examples: $c=4$ reaches equal piles $(4,4;6)$ with $z_1(0)=\infty$;
$c=12$ has $z_1(8)=8$ and uses case (3).

## Exact source-hypothesis comparison

LRS Theorem 10, pp. 5–6, classifies $(m,m+k;r)$ for $F_t\le r<F_{t+1}$ and uses exactly
the case split cited above. Lemma 12 and Theorem 13 are not required separately here.
The remaining three branches of the first-win law are not covered by this argument.


## BB-3の最小修正案としてのBB-4

### 2. The required correction is `BB-4` (PROVED using LRS Theorem 10)

**Corrected auxiliary lemma.** If $z\in BB-4$, equivalently $z_1(z-1)\ge8$, then $(0,1,z;6)\in\mathcal P$. In addition,
$$BB-4\subset AB-2\subset B-1.$$

**Proof.** The set equivalences follow directly from the paper's definitions
$$BB-1=\{n:z_1(n-4)\ge8\},\quad AB-2=\{n:z_1(n-1)\ge5\},\quad B-1=\{n:z_1(n-1)\ge3\}.$$
The inclusions are immediate. For the game assertion, $z\ge1$, so write the nonzero piles as $(m,m+k;r)=(1,z;6)$, with $m=1$, $k=z-1$. LRS Theorem 10, pp. 5–6, applies with $t=5$, since $F_5=5\le6<8=F_6$. If $z_1(k)=8=F_6$, case (3) applies because $m=1<5=F_5$. Otherwise $z_1(k)\ge13=F_7$ (including $\infty$), and case (2) applies. In either case the position is $\mathcal P$. All Theorem 10 hypotheses ($m,k\ge0$ and a finite $r$ determining $t$) are satisfied. $\square$

This is exactly the family needed later on p. 11: there $z\in BB-1$, and the response reaches a third coordinate $z-3\in BB-4$.



## (3,4,c) Zeckendorf法則全体: **NOT YET**

第4分岐は全cで証明できたが、以下は未完成である。

- $(3,3,n;2)$ for $n\in B-2$;
- $(2,4,n;2)$ for $n\in AB-2$;
- $(1,4,n;4)$ for $n\in AB-1$.

これら3族がPであることと、各合法手に対して同じ候補P族または二山Pへの応手があることを、総石数帰納など一つの健全な指標で同時に示す必要がある。例えば $(3,3,5;2)\to(3,3,3;4)$ という手は同じ形のままでは閉じず、$(3,3,0;6)$のような二山Pに反撃する必要がある。Theorem 19全体の反証ではなく、**証明sketchの局所誤りとその一部修正**を示したに留まる。Question 21が求める「(3,4)以外のpair」も未解決。

---

# 04 — Subtraction Nim with a Pass：Conjecture 3(b)の反例

# Clean proof for ledger entry 2

## Statement refuted

Larsson–Manabe–Miyadera, arXiv:2605.14321v1, Conjecture 3(b), contains equation (36):
for every $a,n\in\mathbb N$ and $S=\{a,(2n+1)a,(2n+3)a\}$, it asserts, whenever
$x\ge a(2n+3)+1$, that
$$G(x,1)=\operatorname{mex}\{G(x-s,1):s\in S,\ s\le x\}.$$
The source's Definition 9 and equation (16) define a legal pass $(x,1)\to(x,0)$ whenever
the position is not terminal. The claim is false already for $a=n=1$, $x=6$.

## Complete counterexample

Take $S=\{1,3,5\}$ and put $g(x)=G(x,0)$, $h(x)=G(x,1)$. The game definition gives
$$g(x)=\operatorname{mex}\{g(x-s):s\in S,\ s\le x\},$$
$$h(0)=0,\qquad h(x)=\operatorname{mex}(\{h(x-s):s\in S,\ s\le x\}\cup\{g(x)\})$$
for $x\ge1$. Since all elements of $S$ are odd, induction gives $g(x)=x\bmod2$.
Directly,
$$\begin{aligned}
h(1)&=\operatorname{mex}\{h(0),g(1)\}=\operatorname{mex}\{0,1\}=2,\\
h(2)&=\operatorname{mex}\{h(1),g(2)\}=\operatorname{mex}\{2,0\}=1,\\
h(3)&=\operatorname{mex}\{h(2),h(0),g(3)\}=\operatorname{mex}\{1,0,1\}=2,\\
h(4)&=\operatorname{mex}\{h(3),h(1),g(4)\}=\operatorname{mex}\{2,2,0\}=1,\\
h(5)&=\operatorname{mex}\{h(4),h(2),h(0),g(5)\}=\operatorname{mex}\{1,1,0,1\}=2.
\end{aligned}$$
Thus
$$h(6)=\operatorname{mex}\{h(5),h(3),h(1),g(6)\}
=\operatorname{mex}\{2,2,2,0\}=1,$$
whereas equation (36) asserts
$$h(6)=\operatorname{mex}\{2,2,2\}=0.$$
This is a contradiction, and $6=a(2n+3)+1$ is exactly the stated threshold.

For arbitrary $a\ge1$ and $n=1$, states $(ay,p)$ under $S_a=\{a,3a,5a\}$ have exactly
the scaled game graph of the preceding game, including the pass. Hence the same
argument gives counterexamples at $x=6a$, and $6a\ge5a+1$. This scaling extension is
not needed for the refutation.



## 残る範囲

反例は式(36)の全称主張を直接否定するが、式(35)、式(37)、eventual loop、Conjecture 3(a)/(iii)、traditional three-pile Nimの分類を別々に解いたものではない。別の提出候補 $S=\{2,4,6\}$ に基づく「奇数位置はmoveless」という議論は、2を減じられるため偽であり、破棄した。


---

# 05 — Shuffle squares：長因子版、典型距離、認識複雑性

# Clean proof for ledger entry 14

# Problem 05: avoidance of all sufficiently long shuffle-square factors

**Status: PROVED for the explicitly labelled derived question below.** The original four-letter conjecture remains **NOT YET** settled here.

## Source and derived question

Bulteau–Jugé–Vialette, *On shuffled-square-free words*, TCS 941 (2023), §5 (author manuscript p. 15), says:

> “We conjecture that there exist infinite shuffled-square-free words over an alphabet of size 4”

Here a word in $S_k(n)$, a *shuffle square of semi-length $n$*, has length $2n$ over $[k]$ and its positions can be partitioned into two identical subsequences. A shuffled-square-free word has no nonempty factor of this form.

**Derived question D05 (long-factor weakening, not the source conjecture).** Does there exist, for $k=4$, a threshold $N$ and an infinite word having no factor in $S_k(n)$ for any $n\ge N$? Factors of semi-length below $N$ are expressly allowed. This is the avoidance-length-threshold weakening of the verbatim source statement above.

We prove the following more general statement.

**Theorem D05.** For every integer $k\ge4$ there is an integer $N=N(k)$ and a one-sided infinite word over $[k]$ none of whose factors belongs to $\bigcup_{n\ge N}S_k(n)$.

This is nonconstructive. It makes no assertion about polynomial-time generation, and it does not solve the original conjecture, which is the case $N=1$.

## 1. An explicit probability bound for shuffle squares

The following encoding is due to Bukh–Zhou, *Twins in words and long common subsequences in permutations*, Israel J. Math. 213 (2016), §4, Lemmas 17–20 (arXiv:1307.0088, manuscript pp. 8–10). A pair of twins is *monotone* when the $i$th letter of the first twin precedes the $i$th letter of the second for every $i$. Their lexicographic minimization argument (Lemmas 17–18) shows that monotone regular twins can always be chosen.

For a full shuffle square $w$, record first/second-twin membership by a word $R\in\{1,2\}^{2n}$. There are no zeros, and $R$ has $n$ letters of each kind. Let $p(R)$ be the number of adjacent occurrences of $21$. Lemma 20 gives at most ${n\choose p}^2$ words $R$ with $p(R)=p$ (we discard their additional prefix restriction). For fixed $R$, Lemma 19 gives probability exactly
$$k^{-n}(1-1/k)^p$$
that a uniform random word in $[k]^{2n}$ contains regular twins with this membership word. Blue (paired) positions account for $k^{-n}$ and red ($21$) transitions for $(1-1/k)^p$. These are precisely the hypotheses of Lemmas 19–20 with $m=n$, $z=0$ and no zero-labelled positions.

Consequently, if $p_{k,n}:=|S_k(n)|/k^{2n}$, a union bound gives
$$
\begin{aligned}
p_{k,n}
&\le k^{-n}\sum_{p=0}^n {n\choose p}^2(1-1/k)^p\\
&\le k^{-n}\left(\sum_{p=0}^n {n\choose p}(1-1/k)^{p/2}\right)^2\\
&=k^{-n}(1+\sqrt{1-1/k})^{2n}
=\left(\frac{\sqrt k+\sqrt{k-1}}k\right)^{2n}. \tag{1}
\end{aligned}
$$
The second line merely expands the square and drops nonnegative cross-terms. Equivalently,
$$|S_k(n)|\le k^n(1+\sqrt{1-1/k})^{2n}.$$
This is an explicit form of the estimate later recalled as He–Post, *Asymptotically half of binary words are shuffle squares*, arXiv:2512.12077v1, Theorem 5.1 (§5, p. 20), attributed there to the Bukh–Zhou argument.

For $k\ge4$, put
$$q_k:=\frac{\sqrt k+\sqrt{k-1}}k<1,\qquad a_k:=q_k^2<1.$$
Indeed, $\sqrt k+\sqrt{k-1}<2\sqrt k\le k$. Thus (1) becomes the clean exponential bound
$$p_{k,n}\le a_k^n. \tag{2}$$

## 2. Weighted local lemma calculation

We use the standard asymmetric Lovász Local Lemma (LLL): for finitely many bad events $A$, if numbers $0\le x_A<1$ satisfy
$$\Pr(A)\le x_A\prod_{B\sim A}(1-x_B),$$
where $B\sim A$ ranges over a graph containing all dependencies, then with positive probability no bad event occurs. This is Alon–Spencer, *The Probabilistic Method*, 4th ed.; the identical grouped form is Grytczuk–Pawlik–Pleszczyński, *More Variations on Shuffle Squares*, Symmetry 15 (2023), Lemma 1, p. 4.

Fix $k\ge4$, write $a=a_k$, and choose any $\theta\in(a,1)$. For $N\ge1$ define
$$U_N:=\sum_{m\ge N}\theta^m,\qquad V_N:=\sum_{m\ge N}m\theta^m.$$
Both tend to zero as $N\to\infty$. Choose $N$ large enough that
$$\theta^N\le1/2,\qquad c_N:=\log(\theta/a)-4U_N>0,\qquad Nc_N\ge4V_N. \tag{3}$$
Such an $N$ exists because $\log(\theta/a)>0$ and $U_N,V_N\to0$.

Now fix an arbitrary finite length $L$, and sample a uniform random word of length $L$. For every interval $I=\{i+1,\ldots,i+2n\}$ inside the word with $n\ge N$, let $E_I$ be the event that its factor is a shuffle square. By (2), $\Pr(E_I)\le a^n$. Assign $x_{E_I}:=\theta^n$.

Each event depends only on the independent letters in its interval, so it is mutually independent of any family of events whose intervals are all disjoint from that interval. For intervals of lengths $2n$ and $2m$, there are at most $2n+2m-1$ possible translates of the second interval meeting the first. We include all intersecting integer intervals, whether or not they occur in the finite collection (and also the event itself), in the dependency product; this only makes the LLL hypothesis stronger. Since $1-y\ge e^{-2y}$ for $0\le y\le1/2$, and $\theta^m\le1/2$ for $m\ge N$, that product satisfies
$$
\begin{aligned}
\prod_{F\cap I\ne\varnothing}(1-x_F)
&\ge \exp\left[-2\sum_{m\ge N}(2n+2m-1)\theta^m\right]\\
&\ge \exp[-4(nU_N+V_N)]. \tag{4}
\end{aligned}
$$
The products converge because the sums in the exponent are finite. Therefore
$$
\begin{aligned}
\log\frac{x_{E_I}\prod_F(1-x_F)}{a^n}
&\ge n\log(\theta/a)-4nU_N-4V_N\\
&=nc_N-4V_N\ge Nc_N-4V_N\ge0. \tag{5}
\end{aligned}
$$
Thus $\Pr(E_I)\le a^n\le x_{E_I}\prod_F(1-x_F)$, so the LLL applies at every finite $L$.

## 3. Passing to an infinite word

For each $L$, the LLL gives a word of length $L$ containing no shuffle-square factor of semi-length at least $N$. The set of such finite words is nonempty at every length, prefix-closed, and finitely branching. Kőnig’s lemma yields an infinite path, hence an infinite word with no such factor. This proves Theorem D05 for every $k\ge4$, in particular for the derived four-letter question.

No probability bound uniform in $L$ and no infinite-event version of the LLL is used. Computation is not used in the proof.

## Small-case independent sanity check (not part of the proof)

`verify.py` exhaustively enumerates quaternary words through semi-length $4$ (and binary and ternary words through semi-length $3$), identifies shuffle squares by all equal-cardinality two-colourings, and compares their counts with both forms of (1). It also evaluates an independently coded signed-buffer recognizer. Results are in `verification.txt`.

## What remains open

The argument fundamentally exempts short factors, whose probabilities do not tend to zero. Improving it to the source conjecture requires controlling *all* semi-lengths, especially $n=1,2,\ldots,N-1$; taking $N\to1$ makes (3) fail. The missing statement for the full conjecture is therefore not a sharper asymptotic enumeration bound but a new argument handling short shuffle-square factors simultaneously.



# Clean proof for ledger entry 25

## A. Typical distance of a binary word to a shuffle square — **PROVED**

**Source question.** He–Huang–Nam–Thaper, *Shuffle Squares and Reverse Shuffle Squares*, arXiv:2109.12455v2, §1, p. 2: “how big is $\delta(s)$ for typical words $s$?” Here $\delta(s)$ is the least number of bits whose deletion leaves a shuffle square. Their Conjecture 1.5 (same page) states that a uniform binary word of length $2n$ with an even number of ones is w.h.p. a shuffle square.

**Later theorem, with hypotheses checked.** He–Post, *Asymptotically half of binary words are shuffle squares*, arXiv:2512.12077v1, Theorem 1.2, p. 1, applies for every integer semilength $m\to\infty$, with no extra parity hypothesis:

$$|S_2(m)|=\left(\frac12-o(m^{-1/15})\right)2^{2m}.$$

Their Corollary 1.3, p. 2, states the resulting average-case twins bound. The following proof uses only Theorem 1.2 and checks the prefix-conditioning step explicitly.

**Conclusion.** For a uniformly random $s\in\{0,1\}^n$,

- if $n$ is odd, then $\Pr[\delta(s)=1]\to1$;
- if $n$ is even, then $\Pr[\delta(s)\le2]\to1$, and the constant $2$ cannot w.h.p. be replaced by $1$.

In particular Conjecture 1.5 is true and the source's typical-$\delta$ question has the sharp answer $\delta(s)\le2$ w.h.p. (with the parity-specific refinement above).

### Proof

Every shuffle square has even length and an even number of occurrences of each letter. Conversely, the set $E_m\subseteq\{0,1\}^{2m}$ of words with an even number of ones has cardinality $2^{2m-1}$: complementing the first bit pairs words of opposite parity. Since $S_2(m)\subseteq E_m$, He–Post's theorem gives

$$\Pr_{T_m\sim\mathrm{Unif}(E_m)}[T_m\in S_2(m)]
 =\frac{|S_2(m)|}{2^{2m-1}}
 =1-o(m^{-1/15})\longrightarrow1. \tag{1}$$

This is exactly Conjecture 1.5.

Now let $r=1$ when $n$ is odd and $r=2$ when $n$ is even, put $N=n+r=2m$, and sample $T$ uniformly from $E_m$. Its length-$n$ prefix $s$ is uniform on $\{0,1\}^n$. Indeed, when $r=1$, every prefix has exactly one suffix bit making the total number of ones even; when $r=2$, it has exactly two suffixes of the required parity ($00,11$ or $01,10$). Dividing these numbers by $|E_m|=2^{N-1}$ gives probability $2^{-n}$ in both cases.

Conditional on $T$ being a shuffle square, deleting one position lowers its maximum shuffle-square semilength by at most one: only one twin pair is damaged, and deleting the mate of the damaged position leaves twins of semilength one less. Iterating over the $r$ suffix deletions shows that $s$ contains a shuffle square of semilength at least $m-r$. After discarding all other positions,

$$\delta(s)\le n-2(m-r)=r.$$

By (1), this holds with probability tending to $1$. This proves the upper bounds, including $\delta(s)\le2$ w.h.p. for even $n$.

Finally, if $n$ is odd then $s$ itself cannot be a shuffle square, so always $\delta(s)\ge1$. If $n$ is even and both letter counts in $s$ are odd, then $\delta(s)\ge2$: zero deletions cannot work, one deletion leaves odd length, and parity requires deleting an odd number of each letter. For every positive even $n$ this occurs with probability exactly $1/2$ (flipping the first bit interchanges the two possible parity patterns), so $\delta(s)\le1$ cannot hold w.h.p. ∎

**Finite sanity check.** The word $0001$ has both letter counts odd. It is not a shuffle square; deleting one bit leaves odd length; deleting one $0$ and the $1$ leaves $00$. Thus $\delta(0001)=2$. No numerical computation is used in the asymptotic proof.



# Clean proof for ledger entry 26

## B. Complexity of recognizing shuffled-square-free words — corrected statement **PROVED**; literal NP claim **NOT YET**

**Source.** Bulteau–Jugé–Vialette, *On shuffled-square-free words*, TCS 941 (2023), author preprint, §4, p. 9: “recognizing words that do not contain any shuffled-square as a factor.” Theorem 2, p. 9, says “Deciding shuffled-square-free words is NP-complete.” Their §4 reduction, especially Lemma 1 and Step 3 on pp. 14–15, was checked.

**Corrected conclusion.** Let

$$C=\{w:\ \text{some nonempty factor of }w\text{ is a shuffled-square}\},\qquad F=\overline C.$$

Then $C$ is NP-complete and $F$, the shuffled-square-free language, is coNP-complete. The literal assertion that $F$ is NP-complete is not established by their argument; combined with its coNP-completeness, it would imply NP $=$ coNP. Thus this note corrects the class wording rather than unconditionally refuting the literal assertion.

### Proof

A polynomial certificate for $w\in C$ consists of the two endpoints of a nonempty factor and of two disjoint index subsequences exhausting that factor, with the two induced words equal. All checks take polynomial time in $|w|$, so $C\in\mathrm{NP}$.

BJV's §4 reduction constructs $w_\phi$ from a 3SAT formula $\phi$ in polynomial time. Their Lemma 1 and Step 3 prove that all strict factors of $w_\phi$ are shuffled-square-free and that $w_\phi$ itself is a shuffled-square exactly when $\phi$ is satisfiable. Hence

$$\phi\in\mathrm{SAT}\quad\Longleftrightarrow\quad w_\phi\in C.$$

Thus $C$ is NP-hard, hence NP-complete. Taking complements proves that $F$ is coNP-complete.

If $F$ were also NP-complete, then every coNP language would reduce to an NP language, yielding coNP $\subseteq$ NP and, by complementation, NP $\subseteq$ coNP. The printed NP-completeness statement therefore adds precisely a class-collapse assertion not supplied by the reduction. ∎

**Status nuance.** The recognition problem raised at the start of §4 is resolved by the corrected coNP-completeness theorem. No assumption such as NP $\ne$ coNP is used in that corrected theorem.




## 元の4文字予想への距離: **NOT YET**

The full conjecture is $N=1$. The LLL proof deliberately exempts the finitely many short factors. Taking $N\to1$ makes the displayed parameter inequalities fail. A complete solution therefore needs a new argument controlling all short shuffle-square factors together with the long ones, not merely a sharper asymptotic count.

The corrected recognition language statement is unconditional: containment is NP-complete and the free language is coNP-complete. The stronger printed NP-completeness of the free language is **not** called false without a complexity assumption; if both printed and corrected completeness claims held, NP=coNP would follow.


---

# 06 — Raoのadditive-squareの脇の問い（Mäkeläではない）

# Clean proof for ledger entry 34

# Problem 06-B — a sourced additive-square side question

## Status: PROVED (follow-up construction, independently Lean-checked here)

This is **not** a solution of Mäkelä's ternary *abelian-square* question. It solves a different, explicit side remark in Rao's 2015 paper.

### Source question

Michaël Rao, *On some generalizations of abelian power avoidability*, author-hosted preprint, §1, p. 1 (the journal article is Theoret. Comput. Sci. 601 (2015), 39–46):

> “The question of infinite additive-square-free word’s existence on a finite alphabet is still open.”

Source: <https://perso.ens-lyon.fr/michael.rao/publi/kab.pdf>. Rao–Rosenfeld, arXiv:1511.05875v2, §1, gives the underlying definition of an additive $k$-th power: the $k$ consecutive blocks have equal positive lengths and equal sums. Here $k=2$.

Quantifiers: find a finite $A\subset\mathbb Z$ and an infinite word $w:\mathbb N\to A$ such that, for **every** position $i$ and **every** integer $h>0$,

$$\sum_{j=0}^{h-1}w_{i+j}\ne\sum_{j=0}^{h-1}w_{i+h+j}.$$

Classification: (c), now solved by a cited construction plus a formal certificate; no further attack is needed.

## Theorem

Put

$$D=2^{58},\qquad H=2D+1,\qquad L=2\cdot85^{11},\qquad V=L^2,\qquad U=L^3+1,$$

and

$$A=\{1,\ U+1,\ U+2,\ U+L+1,\ U+V+1,\ (H+2)U+1\}.$$

There is a word $w:\mathbb N\to\mathbb N$ whose range is exactly $A$ and which has no additive square. In particular, an infinite additive-square-free word exists on six positive integers. The optimum alphabet size is **not** established here: Shallit, §8, leaves it among $4,5,6$.

Source of the construction: Jeffrey Shallit, *An additive-square-free word over an alphabet of size 6*, arXiv:2611.24441v1 (18 Nov. 2026), displayed alphabet (1) and Claim, §6. Author/date/priority belong to that preprint; the contribution here is source linkage and independent rebuilding/audit of its formal proof.

## Proof

I use Shallit's construction. The following gives the reduction argument; the attached Lean sources check every definition, algebraic step, and finite case.

### 1. Auxiliary word: least-half-length descent

Let $q=8^{20}$, $M=2^{43}$, $Q=3^9$, and $T=(Q-1)/2$. For $0\le x<q$, write its base-eight digits as $x_0,\dots,x_{19}$ and set

$$F(x)=\sum_{j=0}^{19}3^j[x_j\ge4]+3^{20}\sum_{j=0}^{19}x_j^2.$$

Extend $F$ periodically modulo $q$, and let $g_r$ be the representative in $\{1,\dots,M\}$ of $F(r+1)-F(r)$ modulo $M$.

**Guard lemma.** If $x+z\equiv2y\pmod q$ and $F(x)+F(z)\equiv2F(y)\pmod M$, then $x=y=z$ modulo $q$. Indeed, $0\le F<981\cdot3^{20}<M/2$, so the second congruence is an equality. Base-three elimination on the digit-direction brackets shows that $x_j,y_j,z_j$ lie on the same side of $4$. Base-eight elimination then gives $2y_j=x_j+z_j$, and the remaining sum of squares gives $(x_j-z_j)^2=0$. Consequently, if every letter of a word $X$ satisfies $X_n\equiv g_n\pmod M$, every additive square of $X$ has half-length divisible by $q$: its three cuts have the form $n,n+h,n+2h$.

Form the finite alphabet

$$\mathcal A=\{g_r+Md:0\le r<q,\ d\in\{0,1,Q\}\}.$$

Rank its elements increasingly and encode each rank $j$ by reading its binary digits as ternary digits; call this positive tag $u(a)$. There are at most $423$ letters and $u(a)\le T$. Base-three elimination proves

$$u(a)+u(c)\equiv2u(b)\pmod Q\quad\Longrightarrow\quad a=b=c. \tag{4}$$

The block $\sigma(a)$ has length $q$ and, at offset $r$, letter $g_r+Md_r(a)$. The $d_r(a)$ are prescribed by contiguous regions:

* $T$ positions: $u(a)$ ones followed by zeros;
* $q-T-Q$ positions: $3a$ copies of $Q$ followed by zeros;
* $Q$ positions: $Q-u(a)$ ones followed by zeros.

Every letter lies in $\mathcal A$, the first letter of every image is $a_*=g_0+M$, and

$$\sum_{r=0}^{q-1}d_r(a)=3Qa+Q. \tag{5}$$

Starting with $a_*$, the fixed point $\mathbf w=\sigma(\mathbf w)$ exists. Suppose it has an additive square and choose one of least half-length $h$. The guard lemma gives $h=qe$ with $e>0$. Write its first cut as $qi+r$, $0\le r<q$, and put $z_j=Z_r(\mathbf w_j)$, the sum of the first $r$ values $d_s(\mathbf w_j)$. Equality of the two block sums, (5), and periodicity of $g$ yield

$$3Q(P_i-2P_{i+e}+P_{i+2e})+z_i-2z_{i+e}+z_{i+2e}=0, \tag{6}$$

where $P_j$ is the prefix sum of $\mathbf w$.

For $r$ in the first region, $|z_i-2z_{i+e}+z_{i+2e}|\le2T<3Q$, so the parenthesis in (6) is zero. In the middle region, reducing (6) modulo $Q$ and applying (4) makes the three $z$'s equal, so again the parenthesis vanishes. In the last region, write $Z_r(a)=3Qa+Q-R_r(a)$; the small remainder shows instead $P_{i+1}-2P_{i+e+1}+P_{i+2e+1}=0$. Thus there is an additive square of half-length $e=h/q$, contradicting minimality. Therefore $\mathbf w$ is additive-square-free over a finite alphabet of positive integers.

### 2. Six-letter encoding

Keränen's 85-symbol base pattern $p$ induces $\phi(c)$ by adding $c$ modulo four to every digit. Put $v=\phi^{11}(01)$, so $|v|=L$.

**Cyclic lemma.** The period-$L$ repetition of $v$ has no adjacent abelian-equivalent blocks of equal positive length $s<L$. This is the particular case $m=11$ of the property used by Shallit from Peltomäki–Whiteland, *Avoiding abelian powers cyclically*, proof of Theorem 1.2. No external logical dependency is needed for the present certificate: `CyclicMorphism.lean`, the `Keranen*` modules, and the packed finite checks prove this exact case directly.

Assign numerical values $0,1,L,V$ to the symbols $0,1,2,3$ of $v$, obtaining the periodic word $b$. If two adjacent length-$h$ blocks of $b$ have equal sums, write $h=tL+s$, $0\le s<L$. The full-period contributions cancel. The base-$L$ digits of either remainder identify its counts of symbols $1,2,3$, and equal lengths then identify the zero counts. The cyclic lemma forces $s=0$, hence $L\mid h$. Moreover, the two remainder sums differ by less than $sV<U$.

Encode each auxiliary letter $\mathbf w_i$ into one copy of $v$. At its first $\mathbf w_i$ zeros, use the large label $(H+2)U+1$; at zeros numbered $D+1,\dots,D+\mathbf w_i$, use $1$; use $U+1$ for remaining zeros. The other three symbols have fixed labels $U+2,U+L+1,U+V+1$. This is precisely `AddSquare.Six.witness`; all six labels occur.

A signal at a zero contributes $H+1$ in the first case and $-1$ in the second, with total signal $H\mathbf w_i$ per complete copy. Suppose the six-letter word has an additive square. Equality modulo $U$, followed by the remainder bound just proved, forces equality of the two $b$-sums and hence $h=Le$. Equality of the complete sums now forces equality of the signal sums. At the common offset $r$ in copies $i,i+e,i+2e$, either at most $D$ zeros have been read or more than $D$ have. In the first case the bounded remainders give a square in $\mathbf w$ beginning at $i$; in the second they give one beginning at $i+1$. Both contradict Step 1. Hence the six-letter word has no additive square. $\square$




## 出典と形式証明の照合

構成と優先順位は Jeffrey Shallit, arXiv:2611.24441v1 に帰属する。今回の作業は、Raoの脇の問いとの対応と、Lean証明の独立再現である。再現用の `additive_square_lean35.zip` は未収録。以下のコマンドと出力はクラウドでの実行記録である。

- Lean 4.35.0 / Lake 5.0.0; `unset LEAN_PATH; sh check.sh`
- cacheなしの別展開で **Build completed successfully (43 jobs)**, exit 0
- `AddSquare.Six.six_letter_counterexample` depends on axioms: **[propext, Classical.choice, Quot.sound]**
- `sorryAx`, custom axioms, `native_decide` なし
- `blockSum w i h` が零起点のh文字、全iと全h>0に対する量化、6値のNodup・range・正値性を個別に照合
- `Smoke.lean` の先頭添字列は `[5, 2, 3, 5, 3, 4, 3, 2]`、exit 0

最適alphabet sizeは4,5,6のどれかのまま、またMäkeläのternary abelian-square予想はperiod2–5が残って **NOT YET**。Jamet / Jamet–Rosenfeld の別のadditive-cube証明は文献照合に使用したが、その有限graph/C++証明を今回再現していない。


---

# 07 — 二進語：Conjecture 4とTheorem 8(b)の反例

# Clean proofs for ledger entry 3

## I. Conjecture 4 equality clause — counterexample $abab$

Fazekas–Mammoliti–Mercaş–Simpson, arXiv:2604.23188v1, Section 1, Conjecture 4, p. 1,
states that every binary length-$n$ word has at least $\lfloor n/4\rfloor$ abelian squares
and, if it has exactly that many, all its abelian squares are trivial. Only the second
clause is addressed. Abelian squares are counted as distinct factor strings, and trivial
means $a^{2i}$ or $b^{2i}$.

Take $w=abab$. Its distinct nonempty even-length factors are $ab$, $ba$ and $abab$.
The first two have one-letter halves with different Parikh vectors, so they are not
abelian squares. The whole word has equal halves $ab,ab$, so it is an abelian square.
Therefore its unique abelian-square factor is $abab$, giving count $1=\lfloor4/4\rfloor$.
But $abab$ is nontrivial. Thus the equality clause is false.

This does not address Fici–Saarela's different conjecture about ASM words of length $>4$.

## II. Theorem 8(b) full minimizer list — counterexample $ababab$

The same paper's Theorem 8(a) lower-bounds a length-$n$ binary word with three $a$'s by
$\lfloor(n+2)/4\rfloor$ distinct abelian-square factors. Theorem 8(b), p. 4, claims a
full list of equality words. At $n=6$ that list, including reverses, is exactly
$$\{aaabbb,bbaaab,bbbaaa,baaabb\}.$$

Take $ababab$. It has length 6 and three $a$'s. Its distinct even-length factors are:
$ab,ba$ in length 2, neither an abelian square; $abab,baba$ in length 4, both ordinary
squares; and $ababab$ in length 6, whose halves $aba,bab$ have respective Parikh vectors
$(2,1),(1,2)$. Hence exactly $\{abab,baba\}$ are abelian-square factors. The count is
$2=\lfloor(6+2)/4\rfloor$, but $ababab$ is absent from the claimed full list.


# Clean proof for ledger entry 18

Theorem 8(b) of Fazekas et al., arXiv:2604.23188v1, at $n=4$ lists only
$aaab$ and its reverse $baaa$ as words with three $a$'s attaining its minimum.

Consider every binary word of length 4 containing exactly three $a$'s and one $b$.
Every abelian square has an even number of $b$'s, because its two halves have the
same number. Hence no abelian-square factor can contain the sole $b$. Every such
factor is therefore a power of $a$. Three $a$'s among four positions force a factor
$aa$, while the presence of $b$ excludes the whole word $a^4$. Thus the set of
distinct abelian-square factors is exactly $\{aa\}$.

The count is $1=\lfloor(4+2)/4\rfloor$ for all four words
$aaab,aaba,abaa,baaa$. All are minimizers. In particular $aaba$ and $abaa$
are omitted from the published list, so Theorem 8(b) is false as a full
classification, and the displayed four words give the corrected $n=4$ list.
Theorem 8(a)'s lower bound is not refuted.



## 他の主張への影響範囲

これらは Conjecture 1の $\lfloor n/4\rfloor$ 下界、2014年のASM $|w|>4$ 予想、Theorem 8(a)の下界を反証しない。全binary words through length 12の検査は定理証明ではなく、原典定理の反例候補を検査するために使った。Conjecture 13はe(3)未定義と変数再利用により、修復しないままでは命題として扱えない。


---

# 08 — 長いアーベル立方：同値関係と未解決の核心


## 明確な既知の同値: **PROVED, but not a solution of the main threshold question**

For an infinite binary word $w$, let $C(w)$ be its set of **distinct** abelian-cube factors. Then $C(w)$ is finite iff there is a threshold $p$ such that $w$ avoids all abelian cubes of period $\ge p$.

**Proof.** If $C(w)$ is finite, take the maximum period $M$ among its elements. No other period occurs, so avoidance above $M$ holds. Conversely, if every period is below $p$, all cube factors have length at most $3(p-1)$, and only finitely many binary words of those lengths exist. $\square$

Thus Fici–Puzynina Problem 21 and Rao–Rosenfeld Question 3 express the same open problem; the finite-distinct phrasing is not a new easier resolution.

## Still **NOT YET**

1. **RR Question 3 / Néraud 1.6.13.10, 1.6.15.3 / FP Problem 21.** Need one infinite binary word and one $p$ with a proof for all longer periods, or a theorem that arbitrarily large periods are unavoidable. The length-2500 finite witness is not such a theorem.
2. **Derived existential decision under RR-alg Theorem 2 hypotheses.** Iterating the fixed-$p$ decision procedure semi-decides only a positive answer. Missing: a computable $P(h,g,k)$ bounding any possible threshold, or another global finite certificate.
3. **Néraud 1.6.15.12 / remaining unit-modulus and kernel cases.** Missing: a finite superset of realizable ancestor templates when an eigenvalue has modulus 1, or a different finite certificate; the transversality failure of $E_e(M_h)\cap\ker(M_g)$ is a second case.
4. **CCSS special morphism.** The project's supplied no-finite-coding result must first be compared exactly with Néraud's class of morphisms $g$ before calling the literal question settled. No new attack was made.

Dekking's ternary abelian-cube-free fixed point ($p=1$ after enlarging the alphabet) and Rao's binary 2-abelian-cube-free word ($p=1$ after replacing abelian cubes with the stronger-avoidance 2-abelian version) are explicitly labelled **derived, already known** results; they do not solve the binary abelian question. The finite prefix check through iteration 4 (length 156) supported the Dekking indexing only.


---

# Failed candidates and stopping points

| Candidate | Attempt and exact failure | Status left |
|---|---|---|
| 01 Kadam Conjecture 1 using CN(7,4) | A complete-looking no-invariant-vector argument was reviewed, but its indexing was wrong. CN(7,4) belongs to none of the three listed families nor CN(n,n−1): $k=3$ gives CN(10,4), not CN(7,4). | Rejected as a refutation; K3 remains **NOT YET**. |
| 01 ES Q9.4a | Sought a minimal genuine P witness or normalization. A finite bounded box with no min=1 P-position would not control the unbounded P-set. | **NOT YET**, missing preservation/counterexample lemma in `questions.md`. |
| 02 uniform $(h,k)$ | The four-heap matching/gap proof needs its specific lower-pair boundary. It does not supply a general bounded-degree, finite-state induction for every $(h,k)$ or all SG values. | **NOT YET**. |
| 03 all four winning branches | Same-family literal induction fails because options can leave the class, e.g. $(3,3,5;2)\to(3,3,3;4)$. Source auxiliary BB-3 is false; BB-4 fixes the located instance only. | Three branches **NOT YET**; fourth PROVED. |
| 04 Conjectures 1,2,3(a),3(iii) | Definition 13's $k$ is ambiguous for C1/C2. Proposed C3a parity argument was invalid because even subtractions are legal at odd large positions. C3a/C3(iii) have no complete hand certificate. | **NOT YET**. |
| 05 full 4-letter conjecture | Long-factor LLL avoids only $n\ge N$; short bad events have probabilities that do not vanish. | **NOT YET**. |
| 05 constructive six-letter generation/factor decision | Existence through count/Kőnig gives neither an efficiently evaluable prefix predicate nor a computable occurrence-dependent extension bound. | **NOT YET**. |
| 06 Mäkelä and derived period≥5 | RR16 handles only $>5$. Eliminating period5 while retaining all longer-period avoidance needs a valid $(h,g)$ and full decision certificate. | M1 and D4 **NOT YET**. |
| 07 main $\lfloor n/4\rfloor$ lower bound | Searches through length12 and beyond in member audits do not show a global induction; distinct strings create new factor types unlike occurrence counts. | **NOT YET**. |
| 07 Conjecture 13 | $e(3)$ undefined on a permitted boundary case and the two $k$ variables are reused. | Needs erratum, then **NOT YET**. |

# Search and verification limitations

- Novelty language is restricted to “not found in the searched sources”; the searched sources and queries appear per problem in `questions.md`. No submission, issue, pull request, email, or other external write was made.
- The source texts marked 未入手 in `questions.md` were not guessed. In particular, the LRS journal edition, Chan–Low–Locke–Wong, original Brouwer/Guy work, Mäkelä's Finnish thesis and some older papers remain unread.
- Some later computer-assisted theorems were cited as external evidence without rerunning their search: RR Proposition 1, RR16 Theorems 10–11, Jamet and Jamet–Rosenfeld constructions, and the external public four-heap Gale implementation. They are not described as recomputed here.
- By contrast, the specific new counterexamples/results in ledger #2–#5, #14–#15, #18, #25–#26, #30 and #34 were checked as listed in the result index. All fresh Python scripts are in `side-questions-ledger/checks/` and final reruns exited 0. Preliminary harness errors involving a negative Zeckendorf argument and Python string/integer types were fixed before the recorded successful reruns; they did not expose a proof counterexample.
- Another model's reading means reading by the coordinator rather than by the member who authored the proof. The same user-selected model family was used, as required; no separate model family was available or substituted.
- The Ultramath run for games and words used 16 members of `moonshotai/kimi-k3.1-pro` and was stopped as **solved** after recovery of all A/B inventories. Member 6's second attack was stopped when the global candidate-attack limit was reached; no second submission was discarded as a proof.
