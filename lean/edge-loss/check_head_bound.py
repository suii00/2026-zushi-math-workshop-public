"""Verify the root projection and the all-full return by playing actual jumps."""

from itertools import combinations, permutations, product


def seed_graphs():
    # A singleton, a rooted fork, and the same fork with its leaves joined.
    for k, edges in [(1, []), (3, [(0, 1), (0, 2)]),
                     (3, [(0, 1), (0, 2), (1, 2)])]:
        adj = {i: set() for i in range(1-k, 1)}
        for a, b in edges:
            adj[-a].add(-b)
            adj[-b].add(-a)
        yield adj


def seeds(adj, bound):
    internal = [(a, b, c) for b in adj for a, c in permutations(adj[b], 2)]
    crossing = [(2, 1, 0), (0, 1, 2)]
    crossing += [(1, 0, a) for a in adj[0]] + [(a, 0, 1) for a in adj[0]]
    head = set(adj)

    def visit(occupied, start, moves):
        if all(not (adj[v] & occupied) for v in occupied):
            if start == head or any(max(move) > 0 for move in moves):
                yield start, occupied, moves
        if len(moves) == bound:
            return
        for a, b, c in internal+crossing:
            if c in occupied or {a, b} & head - occupied:
                continue
            if c > 0 and start != head and all(max(move) <= 0 for move in moves):
                continue
            yield from visit(occupied ^ ({a, b, c} & head), start,
                             moves+[(a, b, c)])

    for start in [head] + [head-{x} for x in adj]:
        yield from visit(start, start, [])


def all_full(moves, t):
    # Simulate the new vertex only, retaining every internal jump in the list.
    out = []
    occupied = True
    for a, b, c in moves:
        if t in (a, b, c):
            if occupied and c == t:
                out.append((t, t+1, t+2))
            if not occupied and c != t:
                out.append((t+2, t+1, t))
            occupied = c == t
        out.append((a, b, c))
    if not occupied:
        out.append((t+2, t+1, t))
    return out


def symbol(t, jump):
    a, b, c = jump
    if max(jump) <= t:
        return ""
    if a > t:
        return "F" if c == t else "S"
    return "E" if a == t else "R"


def verify_play(adj, t, moves, start, target):
    path = set(range(1, t+1))
    occupied = path | start
    board = path | set(adj)

    def adjacent(a, b):
        return (a in adj and b in adj[a]) if max(a, b) <= 0 else abs(a-b) == 1

    for a, b, c in moves:
        assert len({a, b, c}) == 3 and adjacent(a, b) and adjacent(b, c)
        assert not ({a, b} & (board-occupied)) and c not in occupied
        occupied ^= {a, b, c} & board
    assert occupied == path | target
    if start != set(adj):
        word = "".join(symbol(t, jump) for jump in moves)
        assert word[:2] in ("FS", "SF", "FF", "FE")


def test_plays():
    samples = checks = 0
    for adj in seed_graphs():
        for start, final, moves in seeds(adj, 5):
            if start != set(adj):
                i = next(i for i, move in enumerate(moves) if max(move) > 0)
                first = symbol(0, moves[i])
                assert first in ("F", "S")
                pair = [(0, 1, 2), (2, 1, 0)]
                if first == "S":
                    pair.reverse()
                moves = moves[:i+1] + pair + moves[i+1:]
            for forbid_root in (0, 1):
                samples += 1
                goal = final - {0} if forbid_root else final
                extended = moves + ([(0, 1, 2)] if 0 in final-goal else [])
                for t in range(6):
                    if t:
                        extended = all_full(extended, t)
                    verify_play(adj, t, extended, start, goal)
                    checks += 1
    print("head programs", samples, "verified intervals", checks)


def test_goal():
    checks = 0
    for adj in seed_graphs():
        nodes = set(adj)
        independent = [set(v) for s in range(len(nodes)+1)
                       for v in combinations(nodes, s)
                       if not any(adj[a] & set(v) for a in v)]
        for eps, a in product(range(2), range(4)):
            alpha = max(len(v) for v in independent if 0 not in v or not eps)
            for v in independent:
                budget = 1-(0 in v)-eps-2*(alpha-a-len(v))
                if budget >= 0:
                    assert len(v - ({0} if eps else set())) >= alpha-a
                    checks += 1
    print("root restrictions", checks)


def sign(a, b):
    # Exact sign of a + b*phi.
    if b < 0:
        return -sign(-a, -b)
    if 2*a+b >= 0:
        return int((a, b) != (0, 0))
    return 1 if 5*b*b > (2*a+b)**2 else -1


def test_cost():
    # Check the identity and inequalities for arbitrary gap indicators.
    checks = 0
    for n in range(7):
        for w in product("FSER", repeat=n):
            f, s, e, r = (w.count(c) for c in "FSER")
            for left, z in product(range(2), repeat=2):
                flags = [left] + [int(x == "R") for x in w] + [1-z]
                ff = sum(a == b == 0 for a, b in zip(flags, flags[1:]))
                ee = sum(a == b == 1 for a, b in zip(flags, flags[1:]))
                assert ff-ee == f+s+e-r+z-left
                assert ee <= r+1
                assert sign(0, 3-(z-left+2*(ee-r))) >= 0
                checks += 1
    assert sign(20-6, -2-6) > 0 and sign(105-40, -40) > 0
    a, b = 1, 0
    for i in range(1, 15):
        a, b = b, a+b
        if i == 13:
            assert sign(a-5*55, b) > 0
        if i == 14:
            assert sign(a-5*160, b) > 0
    print("gap indicators", checks, "constants OK")


if __name__ == "__main__":
    test_plays()
    test_goal()
    test_cost()
