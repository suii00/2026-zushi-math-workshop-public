"""問題13。枝を加える手順の再生と、元の盤上での独立な小規模検算。"""

from functools import cache
from itertools import combinations, product


def check_local(edges, fixed, pairs, moves, expect):
    """外側の占有を固定し、表の再生と全探索を別に行う。"""
    vertices = set(fixed)
    for black, white in pairs:
        assert black not in vertices and white not in vertices
        vertices.update((black, white))
    edges = {tuple(sorted(e)) for e in edges}
    steps = [(a, b, c) for a, b, c in product(vertices, repeat=3)
             if a != c and tuple(sorted((a, b))) in edges
             and tuple(sorted((b, c))) in edges]
    full = frozenset(vertices - {v for v, bit in fixed.items() if not bit})

    def score(pegs):
        if any((v in pegs) != bool(x) for v, x in fixed.items()):
            return -1
        if any(b in pegs and t in pegs for b, t in pairs):
            return -1
        return sum(t in pegs for _, t in pairs)

    state = full
    for a, b, c in moves:
        assert (a, b, c) in steps
        assert a in state and b in state and c not in state
        state = (state - {a, b}) | {c}
    assert score(state) == expect

    @cache
    def best(pegs):
        ans = score(pegs)
        for a, b, c in steps:
            if a in pegs and b in pegs and c not in pegs:
                ans = max(ans, best((pegs - {a, b}) | {c}))
        return ans

    assert best(full) == expect


def paths():
    count = 0
    for middle, table in [
        ("prq", {"001": "cqr tbp prq", "010": "ucq qrp bpr",
                 "011": "qrp ucq bpr", "101": "cqr prq tbp"}),
        ("pq", {"01": "cqp bpq", "00": "ucq tbp qpb"}),
    ]:
        path = "tb" + middle + "cu"
        edges = list(zip(path, path[1:]))
        mirror = str.maketrans(path, path[::-1])
        for bits, text in table.items():
            for reverse in range(1 + (bits != bits[::-1])):
                word = text.translate(mirror) if reverse else text
                fixed = dict(zip(middle, map(int, bits[::-1] if reverse else bits)))
                expect = 1 if len(middle) == 3 else (0 if bits == "00" else 2)
                check_local(edges, fixed, ["bt", "cu"], word.split(), expect)
                count += 1
    return count


def common():
    count = 0
    for k in (2, 3, 4):
        pairs = ["bt", "cu", "dv", "ew"][:k]
        edges = ["pq"] + pairs + ["p" + b for b, _ in pairs]
        empty = {2: "tbp cpb", 3: "tbp cpb vdp pbt", 4: "tbp cpb vdp epd"}
        full = {2: "bpq ucp qpb tbp", 3: "bpq ucp qpc vdp",
                4: "bpq ucp qpc vdp pcu wep"}
        for p, q in [(0, 0), (0, 1), (1, 0)]:
            word = full[k] if p else empty[k]
            expect = 2 * (k - p) // 3
            check_local(edges, {"p": p, "q": q}, pairs, word.split(), expect)
            count += 1
    return count


def connected(n, edges):
    seen = {0}
    for _ in range(n - 1):
        for a, b in edges:
            if a in seen or b in seen:
                seen.update([a, b])
    return len(seen) == n


def original(n, edges, bound):
    """全辺を最初から含めて合法な全跳躍を調べる。"""
    neighbors = [0] * n
    for a, b in edges:
        neighbors[a] |= 1 << b
        neighbors[b] |= 1 << a
    all_pegs = (1 << n) - 1

    @cache
    def solve(state):
        opt = -1
        independent = True
        for b, adj in enumerate(neighbors):
            if not (state >> b & 1 and adj & state):
                continue
            independent = False
            occupied = adj & state
            while occupied:
                a = occupied & -occupied
                occupied ^= a
                empty = adj & ~state
                while empty:
                    c = empty & -empty
                    empty ^= c
                    opt = max(opt, solve(state ^ a ^ (1 << b) ^ c))
        if independent:
            return state.bit_count()
        assert opt >= 0
        return opt

    for x in range(n):
        hole = all_pegs ^ (1 << x)
        total = solve(hole) + max(solve(hole ^ (1 << y)) for y in range(n)
                                  if neighbors[x] >> y & 1)
        assert total >= bound, (n, edges, x, total, bound)


def small():
    boards = roots = 0
    for n in (3, 4):
        all_edges = list(combinations(range(n), 2))
        for flags in product(range(2), repeat=len(all_edges)):
            core = [e for e, use in zip(all_edges, flags) if use]
            if not connected(n, core):
                continue
            alpha = max(mask.bit_count() for mask in range(1 << n)
                        if all(not (mask >> a & mask >> b & 1) for a, b in core))
            for p, q in all_edges:
                if not any(tuple(sorted((p, r))) in core and tuple(sorted((q, r))) in core
                           for r in range(n)):
                    continue
                b, c, t, u, v, w = range(n, n + 6)
                edges = core + [(p, b), (q, c), (b, t), (b, u), (c, v), (c, w)]
                for extra in [[], [(b, c), (b, v), (b, w), (c, t), (c, u)]]:
                    original(n + 6, edges + extra, alpha + 4 + 2 - 1)
                    boards += 1
                    roots += n + 6
    return boards, roots


if __name__ == "__main__":
    print("path", paths(), "common", common())
    print("boards and roots", *small())
