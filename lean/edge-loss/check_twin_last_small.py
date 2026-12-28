"""Recompute the five exterior costs by bit masks and explicit jumps."""

from collections import Counter, deque
from itertools import combinations, permutations
from pathlib import Path

from check_move_to_leaf import numbers
from check_rank_three_small import WORDS, exact, graphs
from check_twin_entrance_small import compare


def prices(name):
    # c denotes the common parent a in TwinLast.md. b is the inner root
    # and o is the neighbour selected by the prescribed internal U or L.
    edges = ("xp py pq yc qc "+{
        "short_arm": "cb",
        "long_arm": "cb ch hi ij",
        "moved": "cb zb",
        "common": "cu cv ub vb",
        "two_moves": "cu ud dw wz wg gb",
    }[name]).split()
    extra = {"short_arm": 3, "long_arm": 5, "moved": 3, "common": 5, "two_moves": 5}[name]
    external = sorted(set("".join(edges))-{"b"})
    k = len(external)
    bit = {s: 1 << i for i, s in enumerate(external+["b", "o"])}
    full = (1 << k)-1
    x, p, b, o = map(bit.get, "xpbo")
    moves = [("", x, 0, 0), ("", x, x, 1), ("", x+p, x+p, 1), ("", x+p, x, 1)]
    adj = {a: set() for a in bit.values()}
    links = []
    for pair in edges+["bo"]:
        i, j = map(bit.get, pair)
        adj[i].add(j)
        adj[j].add(i)
        if i+j <= full:
            links.append(i+j)
    for j, near in adj.items():
        for i, l in permutations(near, 2):
            change = i+j+l
            old = i+j
            tag = {(0, 0): "", (b, b): "D", (b, 0): "C",
                   (b+o, b+o): "U", (b+o, b): "L"}[change & ~full, old & ~full]
            moves.append((tag, change & full, old & full, 1))

    def solve(word):
        dist = {(full, 0): 0}
        todo = deque(dist)
        while todo:
            s, i = todo.popleft()
            for op, mask, old, fee in moves:
                if s & mask != old or op and word[i:i+1] != op:
                    continue
                state = s ^ mask, i+bool(op)
                d = dist[s, i]+fee
                if d < dist.get(state, 1000):
                    dist[state] = d
                    (todo.append if fee else todo.appendleft)(state)
        best = [1000, 1000]
        for (s, i), d in dist.items():
            if i != len(word) or any(s & edge == edge for edge in links):
                continue
            if name != "common" and s & bit["c"]:
                d += 1+bool(s & p)
            if name == "moved" and s & bit["z"]:
                d += 2
            if name == "two_moves" and s & (bit["z"] | bit["w"]):
                d += 2
            best[1] = min(best[1], d)
            if not any(s & j for j in adj[b]):
                best[0] = min(best[0], d)
        return best

    for word in WORDS:
        costs = solve(word)
        if name == "moved":
            costs = list(map(min, costs, solve("DC"+word)))
        for fee in costs:
            assert fee < 1000
            jumps = len(word)-word.count("C")
            delta = word.count("C")+word.count("L")-word.count("U")
            yield k+5*(k-extra-fee+jumps-delta)


def full_games():
    count = Counter()
    for n, edges in graphs(7):
        if len(edges) != n+2:
            continue
        required = [i for i, (t, _) in enumerate(exact(n, edges)) if t]
        for u, v in combinations(required, 2):
            x, p, q, y, c = range(n, n+5)
            g = edges+[(x, p), (p, q), (p, y), (q, c), (y, c), (c, u), (c, v)]
            for length in (0, 3):
                full = g+[(i, i+1) for i in range(c, c+length)]
                size = n+5+length
                alpha, cost, d = numbers(size, full, x)
                assert d == cost+alpha-size and 5*d <= size
                count[n, length] += 1
    print("two mandatory contacts", sorted(count.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    source = Path(__file__).with_name("check_twin_last.cpp").read_text()
    for name in ("short_arm", "long_arm", "moved", "common", "two_moves"):
        compare(source, name, prices(name))
    full_games()
