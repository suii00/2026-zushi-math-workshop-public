# Appendix. Checking all complexes on at most four vertices

This proves the lower bounds and the exhaustive part of [Theorem 1](note.md). [Ehrenborg and Steingrímsson, pp. 31–32](https://www.ms.uky.edu/~jrge/papers/Simplicial_Nim.pdf#page=31) already discuss all 14 connected types on four vertices. We include short verifications to make the application to halving explicit.

Use $a,b,c,d$ for vertices and their heap sizes. A string such as $abc$ denotes a face. A proposed P-set is correct if no move stays in it and every outside position has a move into it. This follows by induction on the sum. The conditions below are invariant in both directions under doubling, since binary XOR and OR commute with a common left shift.

## Reductions

A simplex acts as one Nim heap of size its total, since a move realizes any smaller total. Thus a disjoint union of simplices is P exactly when the XOR of the component totals is zero. Recall that if the XOR is $s\ne0$, some total $t$ has a one at the highest set bit of $s$ and can be reduced to $t\oplus s$ to make the XOR zero. A single change cannot preserve zero XOR.

On the boundary of a simplex all proper subsets are faces. The P-positions have equal heaps. Some heap must stay fixed, and unequal heaps can be reduced to their minimum. For a cone, meaning that a distinguished vertex can be adjoined to every face of the deletion, the P-condition is a zero distinguished heap and a P-position on the deletion. One can clear that heap while making any necessary move on the deletion.

These rules cover all complexes on at most three vertices. With three vertices, zero or one edge gives a union of simplices, two edges give a cone, and three edges give a boundary or the full simplex. A disconnected complex on four vertices either is a union of simplices or has a three-vertex component which is a path or triangle boundary. These last two are exactly the exceptions in Theorem 1.

## The six connected graphs

Here only vertices and edges are playable. A connected graph on four vertices with three edges is a star or path. With four edges it is a cycle or a triangle with a pendant edge. Five or six edges determine the graph.

1. **Star.** Apply the cone rule to its centre.
2. **Cycle $abcd$.** Opposite heaps must be equal. A move cannot affect opposite heaps together, and one can reduce the larger heap of each unequal pair since the chosen vertices are adjacent if both pairs differ.
3. **Path $abcd$.** The conditions are $b=0,\ a=c+d$ or $c=0,\ d=a+b$. Within a branch, changing both sides would require a nonedge. To cross from the first to the second when $c>0$, the heap $c$ must be cleared and $a$ must decrease, an illegal pair. If $c=0$ then $b=c=0$ and $a=d$, so one is in both branches already. The reverse follows by reflection. For entry, if $a\ge c+d$ reduce $a,b$ to $c+d,0$ or apply the reflected rule if $d\ge a+b$. Otherwise set $(b,c)$ to $(0,a-d)$ when $a\ge d$ and to $(d-a,0)$ otherwise.
4. **Triangle $abc$ with edge $cd$.** The two branches are $c=0,\ d=a+b$ and $c>0,\ a=b=c+d$. No move stays in the first branch because $d$ cannot be played with $a$ or $b$. In the second branch decreasing the common value requires three heaps. To pass to the first would require clearing $c$ and reducing both $a,b$, and the reverse would increase $c$. For entry take $a\le b$ by symmetry. If $d\ge a+b$, set $(c,d)=(0,a+b)$. If $d<a+b$ and $c=0$, reduce $a,b$ to total $d$. For $c>0$ and $a\le d<a+b$ set $(b,c)=(d-a,0)$. When $d<a\le c+d$, set $(b,c)=(a,a-d)$. In the remaining case $a>c+d$ reduce $a,b$ to $c+d$.
5. **Complete graph missing $ad$.** The condition is $b=c=a\oplus d$. Changing $b,c$ together would leave the required value fixed, and changing one of $a,d$ alone changes their XOR. Let $t=\min(b,c)$. If $t\ge a\oplus d$, lower both middle heaps to $a\oplus d$. Otherwise one of $a,d$ can be decreased to make their XOR $t$, by the highest bit where $t$ differs from $a\oplus d$. Simultaneously reduce the larger middle heap to $t$.
6. **Complete graph.** Every binary column must contain zero or three ones. At the highest changed bit a move removes one or two ones, so cannot preserve this condition. Conversely scan downwards until the first bad column. With two ones, clear both and freely choose their lower bits. With one or four ones, clear one. With one heap now free below the change, the other three fixed bits in each lower column can be completed unless they contain exactly one one. In that event clear this one, leaving a second heap free below it. Two free heaps always suffice since zero, one or two fixed ones can be completed by zero, two or one further ones. This construction decreases at most two heaps.

## The eight connected complexes with a larger face

A four-vertex simplex and its boundary are covered above. With three triangular faces the vertex common to the three gives a cone. With two triangular faces, label them $abc,bcd$. The only optional edge is $ad$. Without it $b$ gives a cone. With it the P-condition is $a=d=b+c$. To decrease the common value would require changing $a,d$ and at least one more vertex. If $\min(a,d)>b+c$ reduce $a,d$ to $b+c$. Otherwise reduce $b,c$ to total $\min(a,d)$ and the larger of $a,d$ to the smaller, all on a single triangle.

With just one triangular face $abc$, the remaining vertex $d$ has one, two or three neighbours.

- For $cd$ alone, $c$ gives a cone.
- For $bd,cd$ the condition is $b=c,\ d=a+b$. Changing the common size of $b,c$ requires using $abc$, which cannot change $d$ or increase $a$. A change in $a$ alone cannot be matched by $d$. Put $t=\min(b,c)$. If $d\le a+t$, choose $a'\le a$ and $t'\le t$ with $a'+t'=d$ and set $(a,b,c)=(a',t',t')$. Otherwise reduce the larger of $b,c$ to $t$ and set $d=a+t$.
- For $ad,bd,cd$ the condition is $a\oplus b\oplus c=0$ with $d$ the bitwise OR of $a,b,c$. Each occupied column has two ones among the first three heaps. A move on $abc$ removes ones at its highest change while $d$ stays fixed. A move involving $d$ leaves two of $a,b,c$ fixed, which uniquely determine the third and $d$. For entry first plan a single Nim reduction on $a,b,c$, if needed, to give XOR zero. Denote the resulting OR by $r$. If $d\ge r$ make the planned change and set $d=r$. If $d<r$, at the highest differing bit $r$ has one and $d$ zero. Clear both ones of the planned triple there. Below that bit put the lower bits of $d$ in both cleared heaps and zeros in the third. This only decreases the planned triple, so the entire change from the original triple is one legal move on $abc$.

In every entry rule the starting position is outside the proposed P-set, hence at least one decrease is strict. This exhausts the cases.
