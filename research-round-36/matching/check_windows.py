"""Replay the bounded pieces of the construction in Windows.md (Python 3.12)."""
from collections import Counter, deque
from functools import cache
from itertools import combinations, permutations


def pieces(width, extra):
    """A path, then parent-before-child choices of extra black vertices."""
    chain = tuple(range(2 * width + 1))
    black = chain[1::2]
    edges = tuple(zip(chain, chain[1:]))

    def grow(n, blacks, pairs, left):
        if not left:
            yield n, blacks, pairs
            return
        for parent in range(n):
            # n is black. Add a white child, or two on a black-black edge.
            branches = ((parent, n), (n, n + 1))
            if parent in blacks:
                branches += ((n, n + 2),)
            yield from grow(n + len(branches), blacks + (n,), pairs + branches, left - 1)
        for parent in blacks:
            # A new white vertex between the two blacks.
            branches = ((parent, n + 1), (n + 1, n), (n, n + 2))
            yield from grow(n + 3, blacks + (n,), pairs + branches, left - 1)

    yield from grow(len(chain), black, edges, extra)


@cache
def count(b, w, left):
    if not left:
        return 1
    return w * count(b + 1, w + 1, left - 1) + 2 * b * count(b + 1, w + 2, left - 1)


def plan(n, blacks, edges, holes, limit):
    neighbours = [[] for _ in range(n)]
    for a, b in edges:
        neighbours[a].append(b)
        neighbours[b].append(a)
    moves = []
    for b in range(n):
        for a, c in permutations(neighbours[b], 2):
            moves.append(((1 << a) | (1 << b), 1 << c, (a, b, c)))
    goal_mask = sum(1 << b for b in blacks)
    first = (1 << n) - 1 - sum(1 << v for v in holes)
    queue = deque([(first, ())])
    seen = {first}
    while queue:
        state, jumps = queue.popleft()
        if not state & goal_mask:
            return jumps
        if len(jumps) == limit:
            continue
        for before, after, jump in moves:
            if state & before == before and not state & after:
                target = state ^ before ^ after
                if target not in seen:
                    seen.add(target)
                    queue.append((target, jumps + (jump,)))
    raise AssertionError((n, blacks, edges, holes))


def replay(n, blacks, edges, holes, jumps):
    # Independent of the integer masks and move generator.
    assert len(edges) == n - 1
    graph = set(edges) | {(b, a) for a, b in edges}
    assert len(graph) == 2 * (n - 1)
    assert all(0 <= a < n and 0 <= b < n and (a in blacks or b in blacks)
               for a, b in graph)
    assert all(sum(a == x and b not in blacks for a, b in graph) >= 2 for x in blacks)
    occupied = set(range(n)) - set(holes)
    for a, b, c in jumps:
        assert len({a, b, c}) == 3 and (a, b) in graph and (b, c) in graph
        assert {a, b} <= occupied and c not in occupied
        occupied.remove(a)
        occupied.remove(b)
        occupied.add(c)
    assert occupied.isdisjoint(blacks)


def check_windows():
    total = 0
    for width in (1, 2, 3):
        for extra in (1, 2, 3):
            dist = Counter()
            for n, blacks, edges in pieces(width, extra):
                assert n <= 2 * width + 1 + 3 * extra
                for end in (0, 1) if width > 1 else (0,):
                    holes = blacks[:width] + ((2 * width,) if end else ())
                    jumps = plan(n, blacks, edges, holes, 2 * extra + 1)
                    replay(n, blacks, edges, holes, jumps)
                    assert len(jumps) <= 2 * extra + 1
                    dist[len(jumps)] += 1
            assert dist.total() == count(width, width + 1, extra) * (1 + int(width > 1))
            total += dist.total()
            print("window", width, extra, dist.total(), max(dist))
    print("total", total)


def check_ranges():
    # Regression examples of the inequality used for the long path.
    cases = Counter()
    for k in (15, 16, 17):
        for white in (0, 1):
            for e in range(k):
                if 2 * k - 2 + white - e < 29:
                    continue
                for _ in combinations(range(k - 1), e):
                    assert 35 - 5 * (white + e + 2 * (17 - k)) >= 2 * (1 - white)
                    cases[17 - k] += 1
    print("positions", *(cases[a] for a in range(3)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check_windows()
    check_ranges()
