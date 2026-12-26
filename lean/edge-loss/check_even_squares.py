"""Finite checks of EvenSquares.md. No global profile bound is used."""
from collections import deque
from functools import cache
from itertools import combinations_with_replacement


def require(ok):
    if not ok:
        raise ValueError("verification failed")


# One arm, with two copies of the five-vertex branch. Root 0, next vertex 1.
edges = [(0, 1)]
for u in (2, 7):
    edges += [(1, u), (u, u + 1), (u + 1, u + 2), (u + 2, u + 3),
              (u + 3, u + 4), (u + 4, u + 1)]
adj = [set() for _ in range(12)]
for i, j in edges:
    adj[i].add(j)
    adj[j].add(i)
jumps = [(2**i + 2**j, 2**k) for i in range(12) for j in adj[i]
         for k in adj[j] if i != k]


def independent(s):
    return all(not ((s >> i) & (s >> j) & 1) for i, j in edges)


@cache
def paths(s, t):
    """All (word, final root bit) at cost <= t for this arm."""
    out = set()
    if independent(s):
        out.add(("", s & 1))

    def visit(z, w):
        cost = int(w != "C")
        if cost <= t:
            for suffix, bit in paths(z, t - cost):
                out.add((w + suffix, bit))

    if s & 1:
        visit(s ^ 1, "D")
        visit(s ^ 3, "U" if s & 2 else "L")
    else:
        visit(s ^ 1, "C")
    for src, dst in jumps:
        if s & (src | dst) == src:
            visit(s ^ src ^ dst, "")
    return out


def terminal(words, bits, allowance):
    """Play the central edge against four prescribed arm words."""
    todo = deque([(1, 1, words, allowance)])
    seen = set()
    while todo:
        x, v, w, t = state = todo.popleft()
        if state in seen:
            continue
        seen.add(state)
        if not any(w) and not (v and (x or any(bits))):
            return True
        if not x:
            todo.append((1, v, w, t))
        elif t:
            todo.append((0, v, w, t - 1))
            todo.append((0, 1 - v, w, t - 1))
        for i, a in enumerate(w):
            if not a:
                continue
            nxt = list(w)
            nxt[i] = a[1:]
            if a[0] == "U" and not v:
                todo.append((x, 1, tuple(nxt), t))
            if a[0] == "L" and v:
                todo.append((x, 0, tuple(nxt), t))
            if a[0] == "C" and x and v and t:
                todo.append((0, 0, tuple(nxt), t - 1))
            if a[0] == "D" and v:
                if not x:
                    todo.append((1, 0, tuple(nxt), t))
                for j, b in enumerate(w):
                    if i != j and b.startswith("C"):
                        both = nxt.copy()
                        both[j] = b[1:]
                        todo.append((x, 0, tuple(both), t))
    return False


def main():
    sizes = [max(s.bit_count() for s in range(4096)
                 if independent(s) and (s & 1) == a) for a in (0, 1)]
    require(sizes == [6, 7])
    alpha = max(1 + 4 * max(sizes), 1 + 4 * sizes[0])
    require(alpha == 29)

    by_cost = [paths(4095, t) for t in (6, 7, 8)]
    require(not by_cost[0])
    require(by_cost[1] == {("U", 0), ("U", 1), ("UC", 1)})
    require({(w, b) for w, b in by_cost[2] if w.count("D") + w.count("L") >= 2}
            == {("DL", 1)})
    print("arm alpha by root bit", *sizes, "global alpha", alpha)
    print("arm word-bit pairs at most 6,7,8", *map(len, by_cost))

    # A packed start costs at least one paid central move. Below 31,
    # every arm therefore costs at most 30 - 1 - 3*7 = 8.
    count = 0
    extras = by_cost[2] - by_cost[1]
    for step in (0, 1):
        for base in combinations_with_replacement(sorted(by_cost[1]), 4 - step):
            for tail in ([(z,) for z in sorted(extras)] if step else [()]):
                w, bits = zip(*(base + tail))
                require(not terminal(w, bits, 2 - step))
                count += 1
    require(terminal(("DL", "U", "U", "U"), (1, 0, 0, 0), 2))
    require(31 + alpha - 50 == 10)
    print("failed combinations below 31", count)
    print("n m d", 50, 31, 10)


if __name__ == "__main__":
    main()
