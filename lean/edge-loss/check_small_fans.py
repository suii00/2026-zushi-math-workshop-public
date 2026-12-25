"""Strict five-vertex rate for all rooted components through order twelve.

Enumerate rooted DFS trees. Test only those extensions by chords which
can destroy all terminal independent sets of a successful construction.
"""

from functools import cache
from itertools import combinations, permutations


def pattern(*rounds):
    # Each round raises the root by U, then either L or a transfer D -> C.
    roles = [""] * (1 + max(max(r) for r in rounds))
    for u, d, c in rounds:
        roles[u] += "U"
        if d == c:
            roles[d] += "L"
        else:
            roles[d] += "D"
            roles[c] += "C"
    return tuple(roles)


PATTERNS = [
    pattern((0,0,0)),                  # UL
    pattern((0,1,0)),                  # UC, D
    pattern((0,1,0), (0,1,1)),         # UCU, DL
    pattern((0,1,0), (0,2,0)),         # UCUC, D, D
    pattern((0,1,0), (2,0,1)),         # UCD, DC, U
    pattern((0,1,0), (2,1,1)),         # UC, DL, U
    pattern((0,1,0), (2,0,0)),         # UCL, D, U
    pattern((0,1,0), (2,3,0)),         # UCC, D, U, D
]
WORDS = sorted({w for roles in PATTERNS for w in roles})
SQUARE = {(0,1), (1,2), (1,4), (2,3), (3,4)}


@cache
def roots(n):
    def forests(size, lower):
        if not size:
            yield ()
        for k in range(1, size+1):
            for t in roots(k):
                if t >= lower:
                    for rest in forests(size-k, t):
                        yield (t,) + rest

    return tuple(forests(n-1, ()))


def tree(t):
    edges, optional = set(), set()
    def visit(t, i, above):
        if above:
            edges.add((above[-1], i))
            optional.update((a,i) for a in above[:-1])
        j = i+1
        for child in t:
            j = visit(child, j, above+[i])
        return j

    return visit(t, 0, []), edges, optional


def masks(bits):
    while bits:
        v = bits & -bits
        yield v.bit_length()-1
        bits -= v


@cache
def tables(n):
    # Bit s of a bitset denotes the occupation whose mask is s.
    at = [0]*n
    size = [0]*(n+1)
    for s in range(1 << n):
        size[s.bit_count()] |= 1 << s
        for i in masks(s):
            at[i] |= 1 << s
    pair = {(i,j): at[i]&at[j] for i,j in combinations(range(n),2)}
    return at, size, pair


def terminals(n, edges):
    at, _, pair = tables(n)
    graph = [[] for _ in range(n)]
    independent = (1 << (1 << n))-1
    for i,j in edges:
        independent &= ~pair[i,j]
        graph[i].append(j)
        graph[j].append(i)
    jumps = [(at[i]&at[j]&~at[k], (1 << k)-(1 << i)-(1 << j))
             for j,N in enumerate(graph) for i,k in permutations(N,2)]

    def close(states):
        while True:
            old = states
            for src, step in jumps:
                v = states & src
                states |= v << step if step > 0 else v >> -step
            if states == old:
                return states

    paths = {"": 1 << ((1 << n)-1)}
    def reach(word):
        if word not in paths:
            s, action = reach(word[:-1]), word[-1]
            if action == "C":
                t = (s & ~at[0]) << 1
            elif action == "D":
                t = (s & at[0]) >> 1
            else:
                t = 0
                for i in graph[0]:
                    if action == "U":
                        t |= (s & at[0] & at[i]) >> ((1 << i)+1)
                    else:
                        assert action == "L"
                        t |= (s & at[0] & ~at[i]) << ((1 << i)-1)
            paths[word] = close(t)
        return paths[word]

    return independent, {w: reach(w) & independent for w in WORDS}


def inside(s, edge):
    i,j = edge
    return s >> i & s >> j & 1


def check(n, edges, optional, stats):
    stats[0] += 1
    _, size, pair = tables(n)
    independent, ends = terminals(n, edges)

    def largest(states):
        return max((k for k in range(n+1) if states & size[k]), default=-100)

    def succeeds(alpha, safe):
        g = {w: largest(safe & t) for w,t in ends.items()}
        return any(5*sum(alpha-g[w] for w in p) < n*len(p) for p in PATTERNS)

    def protect(mark):
        safe = independent
        for edge in optional:
            if not inside(mark, edge):
                safe &= ~pair[edge]
        return safe

    # Try all sizes a of a possible maximum set. For a fixed witness,
    # pairs inside it cannot become edges in an extension preserving it.
    unconditional = protect(0)
    a = largest(independent)
    while not succeeds(a, unconditional):
        if any(not succeeds(a, protect(s)) for s in masks(size[a] & independent)):
            break
        a -= 1
    else:
        return

    # Every remaining extension has independence number <= a. A good set
    # of terminal masks for this bound only fails if a chord is added.
    best = {w: max(masks(t), key=int.bit_count, default=None) for w,t in ends.items()}
    branches = []
    for p in PATTERNS:
        if any(best[w] is None for w in p):
            continue
        if 5*sum(a-best[w].bit_count() for w in p) < n*len(p):
            branches.append({e for e in optional if any(inside(best[w], e) for w in p)})
    if branches:
        choices = min(branches, key=len)
    else:
        assert n == 5 and edges == SQUARE, (n, edges)
        stats[1] += 1
        choices = optional  # the exception itself, then all strict extensions
    for edge in sorted(choices):
        optional = optional - {edge}
        check(n, edges | {edge}, optional, stats)


if __name__ == "__main__":
    for n in range(2,13):
        stats = [0,0]
        for t in roots(n):
            check(*tree(t), stats)
        assert stats[1] == int(n == 5)
        print(n, len(roots(n)), *stats, flush=True)
