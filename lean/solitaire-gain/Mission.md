# How much can deleting one edge increase the fool’s solitaire number?

## Why can a new move hurt?

Every jump costs a peg. In **fool’s solitaire** the goal is to finish with as many pegs as possible, so an extra legal move can spoil a good ending. Removing an edge can prevent such a move. It can also destroy a sequence of jumps that a player hoped to use. How large can the improvement be?

Robert Beeler’s [REGS 2013 question, presented by T. Mahoney](https://dwest.web.illinois.edu/regs/foolsol.html), asks how much deleting an edge can change the score. The direction matters. [Beeler and Rodriguez, §5(i)](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=8) ask how much the score can decrease. This project addresses the increase when the board stays connected.

## The board and the score

A board is a finite simple undirected graph. Pick one vertex as a **hole** and put a peg on every other vertex. A **jump** uses two consecutive edges $ab,bc$ with pegs at $a,b$ and a hole at $c$. Remove both pegs and place one at $c$. The endpoints $a,c$ may themselves be adjacent.

A play ends only when no jump is possible. The initial position can already be terminal, in which case the play has length zero. The **fool’s solitaire number** $F(G)$ is the largest number of pegs remaining at the end of a play, maximizing over all choices of the initial hole and all legal plays. When comparing two boards, the starting holes may differ.

## Two targets

Let $G$ have at least two vertices. Delete an edge $e$ without disconnecting the board. The first goal is the upper bound

$$
F(G-e) \le F(G)+2.
$$

The second is sharpness. There exist a connected graph $G$ on nine vertices and an edge $e$ such that $G-e$ is connected and

$$
F(G)=4,\qquad F(G-e)=6.
$$

These are the uniform upper bound and the nine-vertex instance of the construction in the [Zushi research note, §§1–2](https://github.com/suii00/2026-zushi-math-workshop-public/blob/eb461e4d13d5f26bda175e6f5df8d2fb54c84809/lean/edge-loss/Reverse.md#L5-L40). The smallest order of a graph attaining equality is outside the scope of these two goals.

## A comparison that also applies to many edges

The [spanning subgraph bound, equation (1)](https://github.com/suii00/2026-zushi-math-workshop-public/blob/eb461e4d13d5f26bda175e6f5df8d2fb54c84809/lean/edge-loss/Reverse.md#L5-L20) measures the change by vertices. If $H$ is a connected spanning subgraph of $G$ and a vertex set $Z$ meets every added edge, then

$$
F(H) \le F(G)+2|Z|.
$$

For example, any number of deleted edges incident to a common vertex can raise the score by at most two, provided the graph stays connected. This comparison and the underlying result on arbitrary positions can be used separately.

## The obstacle to comparing plays

Any jump legal on $G-e$ remains legal on $G$. The same statement fails for termination. When a pair of pegs becomes adjacent, the old final position can acquire legal continuations. The comparison needs a uniform bound on the number of pegs sacrificed to finish. Sharpness poses a second issue. Exhibiting a good play after the deletion gives no upper bound on how well one could have played before it, especially with the freedom to change the initial hole.

## Formalization and scope

The formalization uses Mathlib’s simple graphs and finite sets of occupied vertices. Jump sequences use the reflexive transitive closure of the jump relation. On a finite graph the maximum is a supremum over all reachable terminal sets. It is zero when there are none. The deletion goals use vertex sets $\{0,\ldots,n-1\}$ and unordered edges. The assumptions exclude bridges. In particular no edge on a two-vertex board satisfies the hypotheses.

Three milestones cover independence at termination, a bound for repairing arbitrary positions, and comparison with a connected spanning subgraph. The game definitions and first two milestones are reusable without edge deletion. In the repair statement the starting position need not be reachable from a board with one hole.

Both targets and all three milestones have been checked locally in Lean 4.33.1. The nine-vertex proof checks a finite list of positions in the kernel. The research notes and Lean development used AI assistance. Independent human review and a determination of priority remain open.

## Selected references

- R. A. Beeler and T. K. Rodriguez, [Fool’s solitaire on graphs](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf), *Involve* 5 (2012), §§1–2 and 5.
- R. Beeler, presented by T. Mahoney, [Fool’s (Peg) Solitaire](https://dwest.web.illinois.edu/regs/foolsol.html), REGS 2013, Question 3.
- [Zushi workshop research notes, problem 13](https://github.com/suii00/2026-zushi-math-workshop-public/blob/eb461e4d13d5f26bda175e6f5df8d2fb54c84809/lean/edge-loss/Reverse.md), 2026, §§1–2, with $a=b=1$ in the nine-vertex example.

---

## Rules of fool’s solitaire

`SolitaireGain_Rules`

A position on a simple undirected graph is a finite set of occupied vertices. A jump along edges $ab,bc$ takes pegs from $a,b$ and places one at the vacant vertex $c$. The edge $ac$ is allowed. On a finite board, a finish is a position reachable by zero or more jumps from a board with exactly one hole, with no legal jump left. The score $F(G)$ is the maximum size of a finish over all starting holes and plays. It is zero by convention if there is no finish, as on the empty graph.

## Two conditions for repairing a position

`SolitaireGain_Repair`

Let $P,Z$ be vertex sets in a finite simple graph. The first condition requires every vertex in $P$ to have a neighbour outside $P$. The second requires every edge with both endpoints in $P$ to have at least one endpoint in $Z$. The set $Z$ may contain vertices outside $P$.

## A nine-vertex board and a list of positions

`SolitaireGain_Nine`

Take the path $0,1,2,3,4$. Attach leaves $5,6,7$ to vertex $0$ and leaf $8$ to vertex $1$. This gives the tree $H$. Add the edge $e=56$ to obtain $G$. Positions record occupied vertices. The list of 17 positions on $G$ has two sets of size five, ten of size six and five of size seven. The sharpness proof checks that the list contains every possible predecessor of each of its members.

## Milestone 1. Every finish on a connected graph is independent

`EdgeLoss.finish_independent`

Let $P$ be a finish in fool’s solitaire on a finite connected simple graph $G$. No edge of $G$ has both endpoints in $P$.

### Proof

There is always a hole. Initially one vertex is empty, and a jump leaves its starting vertex empty. Suppose two occupied vertices are adjacent. Follow a shortest path from one of them to a hole. At the first vacant vertex, the preceding vertex has an occupied neighbour, either its predecessor on the path or the original second peg. A jump into the hole is possible, contradicting termination.

## Milestone 2. Repairing a position at a cost of two pegs per covering vertex

`EdgeLoss.TargetRepair.repair`

Let $G$ be any finite simple graph and $P$ a set of occupied vertices. Suppose every peg has a vacant neighbour and $Z$ is a vertex set meeting every edge between pegs. There is a sequence of zero or more jumps from $P$ to a position $Q$ with no legal jump and

$$
|P| \le |Q|+2|Z|.
$$

### Proof

If the pegs are independent, take $Q=P$. Otherwise pick adjacent pegs $x,u$ with $x\in Z$. Jump from $x$ over $u$ to a vacant neighbour $t$ of $u$.

If $t$ now has no occupied neighbour, the new peg at $t$ has a vacant neighbour $u$. No other remaining peg was adjacent to $t$, so each keeps a vacant neighbour. If $t$ has an occupied neighbour $v$, jump from $v$ over $t$ back to $u$. The net change from $P$ is just the removal of $x$ and $v$.

In both cases the two conditions hold with $Z$ replaced by $Z\setminus\{x\}$. At most two pegs were lost. Induction on $|Z|$ gives the bound.

## Milestone 3. Comparing a graph with a connected spanning subgraph

`EdgeLoss.TargetRepair.adding`

Let $H$ be a connected spanning subgraph of a finite simple graph $G$ of order at least two. If a vertex set $Z$ meets every edge of $G$ absent from $H$, then

$$
F(H)\le F(G)+2|Z|.
$$

### Proof

Replay any play finishing on $H$ on the larger board $G$, using the same hole. The jumps remain legal. Its last position $P$ is independent in $H$ by the first milestone. Every occupied vertex has a neighbour in $H$ by connectivity and the order assumption, so that neighbour is vacant. Every edge between pegs on $G$ must be an added edge. The second milestone therefore gives a finish on $G$ with at least $|P|-2|Z|$ pegs. Take the maximum over finishes on $H$.

## Goal 1. A single deletion can gain at most two pegs

`EdgeLoss.gain_le_two`

Let $G$ be a finite simple graph with at least two vertices. Let $e$ be an edge of $G$ such that $G-e$ is connected. Then

$$
F(G-e)\le F(G)+2.
$$

### Proof

Apply the spanning subgraph comparison to $H=G-e$. Either endpoint of $e$ alone covers the entire difference of the two edge sets. Taking that singleton for $Z$ gives the claim.

## Goal 2. A gain of two on nine vertices

`EdgeLoss.Nine.sharp`

There exist a connected simple graph $G$ on nine vertices and an edge $e$ of $G$ such that $G-e$ is connected and

$$
F(G)=4,\qquad F(G-e)=6.
$$

### Proof

Take the path $0,1,2,3,4$ with leaves $5,6,7$ at $0$ and leaf $8$ at $1$. Call this tree $H$ and let $G$ add the edge $e=56$. On $H=G-e$, start with the hole at $4$. The jumps $(2,3,4)$ and $(0,1,2)$ leave the independent set $\{2,4,5,6,7,8\}$.

On $G$, a finish is independent. Each of the disjoint edges $07,18,23,56$ must have a vacant endpoint. A finish with at least five pegs must therefore have exactly four holes, one on each edge. Only two of the 16 choices leave independent sets, namely $\{2,4,5,7,8\}$ and $\{2,4,6,7,8\}$.

Both sets belong to the list of 17 positions. For each listed position, remove a peg at $c$ and restore pegs at any two holes $a,b$ with $ab,bc$ edges. The result is again listed. These are all possible ways to undo a jump. Thus a play reaching either of the two sets would have to begin in the list. Every initial board has eight pegs, while every listed position has at most seven.

The two bounds meet by the one-edge inequality.

$$
6\le F(H)\le F(G)+2\le6.
$$
