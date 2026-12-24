# Problem 13: an infinite-family answer to the edge-deletion side question

## Result

Beeler–Rodriguez asked whether the phenomenon of edge deletion lowering the
fool's solitaire number disappears at all sufficiently large orders. It does
not. In fact, for every integer $n\ge5$,
$$ED(n)\ge \left\lfloor\frac{n-3}{2}\right\rfloor>0.$$
The graphs in the proof are connected, and in each one deletion of a specified
edge leaves the independence number unchanged and lowers the fool's solitaire
number by exactly $1$. This directly answers the original threshold question;
no DERIVED weakening is used. The separate question about
$\lim_{n\to\infty}ED(n)/i(n)$ is **NOT YET** answered by this argument.

No novelty is claimed. I did not see this family or this lower bound in the
literature checked, listed below. The proof is self-contained and does not
depend on computation.

## Sourced questions and classification

### Main Problem 13 (context only; not attacked)

* **Quote (11 words):** “Is it true that $F(G)\ge \alpha(G)/2$ for all $G$?”
* **Location:** REGS 2013, *Fool's (Peg) Solitaire*, Problem 2,
  https://faculty.math.illinois.edu/~west/regs/foolsol.html . The page timed
  out on direct retrieval in this run; this quotation is from its search-index
  text. It is consistent with the full-text follow-ups below.
* **Quantifiers:** for every finite simple connected graph $G$, there is an
  initial one-hole configuration and legal play ending with at least
  $\alpha(G)/2$ pegs.
* **Status/class:** open in the literature checked; **(d)**, as hard as the
  main problem. No result on this conjecture is claimed here.

### S1. The side question solved here

* **Quote (11 words):** “If $n$ is large enough, does $ED(n)=0$?”
* **Location:** R. A. Beeler and T. K. Rodriguez, *Fool's solitaire on
  graphs*, Involve 5(4) (2012), p. 479, §5 *Open problems*, item (ii).
  Full paper: https://msp.org/involve/2012/5-4/involve-v5-n4-p08-s.pdf
* **Quantifiers:** the question asks whether there exists $N$ such that, for
  every $n\ge N$, every connected nonisomorphic graph of order $n$ has
  $F(G-e)\ge F(G)$ for every edge $e$ (with the paper's connected-graph
  convention). Equivalently, $ED(n)=0$ eventually.
* **Answer:** no, with the stronger explicit statement
  $ED(n)\ge\lfloor(n-3)/2\rfloor$ for every $n\ge5$.
* **Status/class:** **SOLVED HERE**, by the theorem below; **(a)**, an
  asymptotic/infinitely-many threshold question. This was not seen in the
  literature checked.

### S2. Adjacent ratio question, not solved

* **Quote (10 words):** “What can be said about $\lim_{n\to\infty}ED(n)/i(n)$?”
* **Location:** same paper, p. 479, §5(ii); $i(n)$ is the number of
  nonisomorphic graphs of order $n$.
* **Quantifiers:** asymptotic behavior of a real sequence.
* **Status/class:** **NOT YET**; **(a)**. The construction proves positivity
  for every $n\ge5$ and supplies a linear-in-$n$ collection of examples, but
  gives no adequate upper bound on $ED(n)$ and does not decide existence or
  value of the limit. It also does not answer the full characterization or
  maximum-drop questions on p. 479 and on Beeler's 2013 open-problems slide.

## Definitions and the dual criterion

Let $C\subseteq V(G)$ be the set of vertices containing pegs. A jump along a
path $x-y-z$ is legal when $x,y\in C$, $z\notin C$, and $xy,yz\in E(G)$. It
replaces $C$ by $C\triangle\{x,y,z\}$. The fool's solitaire number $F(G)$ is
the maximum size of an independent terminal set obtainable from an initial
configuration having exactly one hole.

The following is Corollary 1.2 of Beeler–Rodriguez (p. 474), stated in the form
used below.

**Dual criterion.** An independent set $T$ is obtainable as a terminal state
from some initial configuration having one hole if and only if the
configuration with peg set $V(G)\setminus T$ can be reduced to one peg.

**Proof.** Suppose a jump takes $C$ to
$D=C\triangle\{x,y,z\}$. In $D^c=C^c\triangle\{x,y,z\}$, the vertices
$x,y$ contain pegs and $z$ is vacant, so the same jump along $x-y-z$ is legal
and takes $D^c$ back to $C^c$. Thus complement and reverse a sequence reducing
$V(G)\setminus T$ to $\{s\}$. It becomes a legal sequence from
$V(G)\setminus\{s\}$, the one-hole configuration at $s$, to $T$. Conversely,
complement and reverse any game ending at $T$. Since $T$ is independent, no
jump remains there: a jump requires two adjacent pegs. $\square$

## The family

For integers $p,q\ge1$, define $G_{p,q}$ on
$$\{u,v,w\}\cup U\cup V,$$
where $U=\{a_1,\ldots,a_p\}$ and $V=\{b_1,\ldots,b_q\}$ are disjoint sets of
new vertices. Its edges are
$$uv,\quad uw,\quad vw,\quad ua\ (a\in U),\quad vb\ (b\in V).$$
Thus $u,v,w$ form a triangle, with $p$ private pendant vertices at $u$ and $q$
private pendant vertices at $v$. Put $H_{p,q}=G_{p,q}-uv$. Both graphs are
connected and have $p+q+3$ vertices.

### Independence numbers

Set $A=\{w\}\cup U\cup V$. It is independent in both graphs and has size
$p+q+1$.

In $G_{p,q}$, an independent set contains at most one of $u,v,w$. If it
contains $w$, its size is at most $1+p+q$; if it contains $u$, its size is at
most $1+q$; if it contains $v$, at most $1+p$; and if it contains none, at
most $p+q$. Hence
$$\alpha(G_{p,q})=p+q+1.$$

In $H_{p,q}$, moreover, $A$ is the **unique** maximum independent set:

1. If an independent set $I$ contains neither $u$ nor $v$, then
   $I\subseteq A$, with equality when $|I|=|A|$.
2. If $u\in I$ and $v\notin I$, then $w$ and every vertex of $U$ are excluded,
   so $|I|\le1+q<|A|$; the other exactly-one case is symmetric.
3. If $u,v\in I$, then $w,U,V$ are all excluded, so $I=\{u,v\}$ and
   $|I|=2<|A|$ because $p,q\ge1$.

Consequently $\alpha(H_{p,q})=p+q+1$ as well.

### Exact fool's solitaire numbers

**Claim 1:** $F(G_{p,q})=p+q+1$.

By the independence calculation, only the lower bound needs proof. Start the
dual with pegs precisely at $u,v$. Since $uv,vw$ are edges and $w$ is a hole,
the jump $u$ over $v$ into $w$ leaves exactly one peg. By the dual criterion,
the independent set $A$, of size $p+q+1$, is terminal after play from some
one-hole initial state. (Explicitly, that initial hole is $w$, and the same
jump $u-v-w$ produces $A$.) Since $F(G_{p,q})\le\alpha(G_{p,q})$, equality
follows.

**Claim 2:** $F(H_{p,q})=p+q$.

First, no independent terminal set can have size $p+q+1$. Otherwise the unique
maximum independent set $A$ would be terminal. By the dual criterion, its
complement $\{u,v\}$ would reduce to one peg. But $uv$ is absent, so these two
pegs are not adjacent and no legal jump exists from that dual configuration, a
contradiction. Every independent terminal set therefore has size at most
$\alpha(H_{p,q})-1=p+q$.

For the lower bound, choose $a\in U$ and $b\in V$ and start the dual with pegs
at $u,v,a$; all other vertices are holes. The following two jumps are legal:

1. $a$ over $u$ into $w$, using edges $au,uw$, leaving pegs at $v,w$;
2. $w$ over $v$ into $b$, using edges $wv,vb$, leaving only the peg at $b$.

Thus $\{u,v,a\}$ reduces to one peg. Its complement relative to the whole
vertex set is $(U\setminus\{a\})\cup V\cup\{w\}=A\setminus\{a\}$, an
independent set of size $p+q$. The dual criterion makes this set terminal from
the initial one-hole state at $b$. Hence $F(H_{p,q})\ge p+q$, and the upper
bound gives equality. $\square$

### Consequences for $ED(n)$

For every $p,q\ge1$,
$$\alpha(G_{p,q})=\alpha(G_{p,q}-uv)=p+q+1,$$
whereas
$$F(G_{p,q})-F(G_{p,q}-uv)=1.$$
Since $G_{p,q}$ has order $p+q+3$, taking $p+q=n-3$ proves $ED(n)>0$ for every
$n\ge5$.

To obtain the stated count, restrict to $1\le p\le q$. The graphs
$G_{p,q}$ are pairwise nonisomorphic: their triangle is unique, $w$ is its
unique degree-$2$ vertex, and the other two triangle vertices have degrees
$p+2,q+2$ with $p,q$ pendant vertices respectively. Exchanging $u,v$ is the
only possible identification, which is already removed by $p\le q$. For
$p+q=n-3$, the number of such unordered pairs is
$\lfloor(n-3)/2\rfloor$. This proves the formula in the result summary.
The parameter $p=q=1$ gives a five-vertex example for which $H_{1,1}=P_5$; the
claims specialize to $F(G_{1,1})=3$, $F(H_{1,1})=2$.

## Literature checked, retrieval, and unfinished route

Full texts read for the relevant statements:

* Beeler–Rodriguez (2012), complete paper, especially Corollary 1.2,
  Theorem 2.1, §4, and §5. URL above.
* Beeler–Walvoort, *Peg solitaire on trees with diameter four*, Australas.
  J. Combin. 63(3) (2015), 321–332, especially §4 and §5 (open lower-bound
  question (iv)). https://ajc.maths.uq.edu.au/pdf/63/ajc_v63_p321.pdf
* Loeb–Wise, *Fool's Solitaire on Joins and Cartesian Products of Graphs*,
  arXiv:1402.7105v1, §1. It says “It remains open how small $F(G)$ can be in
  terms of $\alpha(G)$” and records Walvoort's lower-bound question.
  https://arxiv.org/pdf/1402.7105
* Beeler's *Peg Solitaire on Graphs: Current Results and Open Problems*
  (slides dated May 24, 2013), open-problems slide, which again asks for
  graphs and amounts for edge-deletion decreases.
  https://people.mtsu.edu/dongye/wp-content/uploads/sites/7/2025/01/Beeler-compressed.pdf

Searches used included `"If n is large enough" "ED(n)"`, `"fool's
solitaire" "edge deletion"`, `"Fool's solitaire" "lower bound" independence`,
and `"Fool's (Peg) Solitaire" "Problem 2"`. No later statement of the bound
proved here was located. This is a search report, not a novelty assertion.

The first candidate was a uniform lower bound in terms of $\alpha(G)$. The
precise missing lemma is: for some absolute $c>0$ and every connected $G$,
find independent $T$ with $|T|\ge c\alpha(G)$ for which the dual
$V(G)\setminus T$ solves to one peg. The present $H_{p,q}$ illustrates the
obstruction: the dual of the maximum independent set can itself be an
independent set with no jump, so one must choose additional pegs adaptively.
No general bound was proved; that candidate is **NOT YET**. One strategy
change then led to the explicit infinitely-many edge-deletion question solved
above.

A separate rule-level script checked only the displayed jump certificates for
$1\le p,q\le7$. The cloud run used `python3 verify_certificates.py` in the
m7 directory. This repository includes the [output](m7_verify_rerun.log)
only. The proof is independent of this check.
