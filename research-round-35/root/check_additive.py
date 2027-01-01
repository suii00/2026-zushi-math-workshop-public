"""Additive.md. Direct results for D, U, UC on graphs through eight vertices."""
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "cover"))
from check_component_small import extend


def inspect(n, edges):
    adj = [0] * n
    for x, y in edges:
        adj[x] |= 1 << y
        adj[y] |= 1 << x

    def points(s):
        while s:
            u = s & -s
            yield u.bit_length() - 1
            s ^= u

    def parts(s):
        while s:
            p = todo = s & -s
            while todo:
                i = next(points(todo))
                todo ^= 1 << i
                todo |= adj[i] & s & ~p
                p |= todo
            yield p
            s ^= p

    @cache
    def profile(board):
        size = board.bit_count()

        def near(s):
            z = 0
            for i in points(s):
                z |= adj[i]
            return z & board

        independent = set()
        a = diff = 0
        t = board
        p = board
        while True:
            v = near(p)
            if not v & p:
                independent.add(p)
                a = max(a, p.bit_count())
                d = p.bit_count() - v.bit_count()
                if d > diff:
                    diff = d
                    t = board
                if d == diff:
                    t &= p
            if not p:
                break
            p = (p - 1) & board

        def jump(s):
            for v in points(s):
                for i in points(adj[v] & s):
                    for j in points(adj[v] & board & ~s):
                        yield s ^ (1 << v) ^ (1 << i) ^ (1 << j)

        @cache
        def best(s):
            if s in independent:
                return s.bit_count()
            return max(best(z) for z in jump(s))

        @cache
        def at(x):
            p = board ^ (1 << x)
            two = [p ^ (1 << v) for v in points(adj[x] & board)]
            f = best(p)
            m = max(map(best, two))

            @cache
            def refill(s):
                h = -1 if s >> x & 1 else best(s | (1 << x))
                return max([h] + [refill(z) for z in jump(s)])

            r = max(map(refill, two))
            assert f + min(m, r) >= a
            b = size - 3 * a + f + m
            g = size - 3 * a + f + min(m, r)
            return b, g

        return t, near(t), at

    full = (1 << n) - 1
    t, s, value = profile(full)
    for k in parts(t | s):
        groups = list(parts(full ^ k))
        if not groups:
            continue
        for row in groups:
            tc, sc, local = profile(row)
            assert (tc, sc) == (row & t, row & s)
        for choices in contacts(groups, adj, k):
            entries = [profile(row)[2](p) for row, p in zip(groups, choices, strict=True)]
            weights = [max(0, g) for b, g in entries]
            total = sum(weights)
            for j, ((b, g), y) in enumerate(zip(entries, choices, strict=True)):
                rest = total - weights[j]
                for x in points(t & k):
                    yield 0, value(x)[0] - (b + rest)
                for x in points(k):
                    yield 1, value(x)[1] - (g + rest)
                yield 2, value(y)[0] - (g + rest)
                for i, (_, h) in enumerate(entries):
                    if i != j:
                        yield 3, value(y)[1] - (1 + g + h + rest - weights[i])


def contacts(groups, adj, k):
    if not groups:
        yield ()
        return
    for p in range(len(adj)):
        if groups[0] >> p & 1 and adj[p] & k:
            for rest in contacts(groups[1:], adj, k):
                yield (p,) + rest


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    graphs = [[]]
    for n in range(2, 9):
        graphs = extend(n, graphs)
        tested = [0] * 4
        equality = [0] * 4
        for edges in graphs:
            for i, slack in inspect(n, edges):
                assert slack >= 0, (n, edges, i, slack)
                tested[i] += 1
                equality[i] += slack == 0
        print(n, len(graphs), *tested, *equality, flush=True)


if __name__ == "__main__":
    main()
