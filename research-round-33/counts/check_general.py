"""Finite checks for General.md, including direct BFS and binary-scale tests."""
from collections import deque
from itertools import combinations, product
from math import gcd
from random import Random

from marked_slp import System


def step(places, state, transition):
    after = []
    for (i, j, b, a, _, cap), x in zip(places, state):
        y = x + b * (transition == i) - a * (transition == j)
        if y < 0 or (cap is not None and y > cap):
            return None
        after.append(y)
    return tuple(after)


def enumerate_words(n, places, limits=None):
    """Key by marking for unrestricted BFS, by counters for exact counts."""
    start = tuple(e[4] for e in places)
    zero = (0,) * n
    queue = deque([(start, zero)])
    distance = {start if limits is None else zero: 0}
    while queue:
        board, z = queue.popleft()
        for j in range(n):
            if limits is not None and z[j] == limits[j]:
                continue
            nxt = step(places, board, j)
            if nxt is None:
                continue
            counts = z[:j] + (z[j] + 1,) + z[j + 1:]
            key = nxt if limits is None else counts
            if key not in distance:
                queue.append((nxt, counts))
                distance[key] = sum(counts)
    return distance


def expand(terms, root):
    assert sum(terms.counts[root]) <= 1000
    result = {}
    for i in terms.used(root):
        kind, *args = terms.node[i]
        if kind == 'E':
            result[i] = ()
        elif kind == 'T':
            result[i] = (args[0],)
        else:
            assert kind == 'J'
            result[i] = result[args[0]] + result[args[1]]
    return result[root]


def replay(network, solved):
    word = expand(*solved)
    board = tuple(e[4] for e in network.places)
    for j in word:
        board = step(network.places, board, j)
        assert board is not None
    counts = tuple(word.count(i) for i in range(network.n))
    return board, counts


def small():
    free = fixed = yes_free = yes_fixed = live = total = 0
    pairs = tuple(combinations(range(3), 2))
    for c in product((1, 2), repeat=3):
        if gcd(*c) > 1:
            continue
        for reverse in product((0, 1), repeat=3):
            arcs = []
            for (i, j), swap in zip(pairs, reverse):
                if swap:
                    i, j = j, i
                g = gcd(c[i], c[j])
                a, b = c[i] // g, c[j] // g
                arcs.append((i, j, b, a, a + b - 1))
            states = list(product(*(range(e[-1] + 1) for e in arcs)))
            markings = {start: [(i, j, b, a, s, cap)
                                for (i, j, b, a, cap), s in zip(arcs, start)]
                        for start in states}
            futures = {s: enumerate_words(3, markings[s]) for s in states}
            can_fire_all = {s for s in states
                            if all(any(step(markings[s], y, i) is not None
                                       for y in futures[s]) for i in range(3))}
            for start in states:
                places = markings[start]
                net = System(3, places)
                assert net.c == c and net.parameter() == 1
                reachable = futures[start]
                is_live = all(y in can_fire_all for y in reachable)
                assert (net.solve(z=c) is not None) == is_live
                live += int(is_live)
                total += 1
                for t in states:
                    answer = net.solve(target=t)
                    assert (answer is not None) == (t in reachable)
                    free += 1
                    if answer is not None:
                        end, z = replay(net, answer)
                        assert end == t and sum(z) == reachable[t]
                        yes_free += 1
                possible = enumerate_words(3, places, (2, 2, 2))
                for z in product(range(3), repeat=3):
                    answer = net.solve(z=z)
                    assert (answer is not None) == (z in possible)
                    fixed += 1
                    if answer is not None:
                        assert replay(net, answer)[1] == z
                        yes_fixed += 1
    print(f"live={live}/{total}")
    print(f"triangles free={yes_free}/{free} fixed={yes_fixed}/{fixed}")


def varied():
    rng = Random(16807)
    yes = no = 0
    for _ in range(240):
        n = rng.randint(3, 6)
        c = [rng.randint(1, 6) for _ in range(n)]
        pairs = [(i, (i + 1) % n) for i in range(n)]
        pairs += [rng.sample(range(n), 2) for _ in range(rng.randrange(n))]
        places = []
        for i, j in pairs:
            k = rng.randint(1, 3)
            a, b = c[i] * k, c[j] * k
            s = rng.randint(0, a + b)
            cap = rng.choice((None, rng.randint(s, 2 * (a + b))))
            places.append((i, j, b, a, s, cap))
        net = System(n, places)
        limits = (3,) * n
        possible = enumerate_words(n, places, limits)
        longest = max(possible, key=possible.get)
        for z in [longest, limits, tuple(rng.randrange(4) for _ in c)]:
            answer = net.solve(z=z)
            assert (answer is not None) == (z in possible)
            if answer is None:
                no += 1
            else:
                assert replay(net, answer)[1] == z
                yes += 1
    print(f"multigraphs fixed={yes}/{yes + no}")


def stress(c, pairs, label):
    """Use tie ordering by transition index to supply a primitive period."""
    n = len(c)
    places = []
    for i, j in pairs:
        g = gcd(c[i], c[j])
        a, b = c[i] // g, c[j] // g
        s = b - (i < j)
        places.append((i, j, b, a, s, a + b - 1))
    net = System(n, places)
    assert net.c == tuple(c)
    pi = net.parameter()
    exact = tuple(k * (10**30 + 1) for k in c)
    terms, root = net.solve(z=exact)
    assert terms.counts[root] == exact
    # Undo the final transition at time one. Every successful word must
    # complete its counts to a nonempty multiple of c by one last firing.
    target = [s + a * (j == n - 1) - b * (i == n - 1)
              for i, j, b, a, s, _ in places]
    free, dest = net.solve(target=target)
    assert free.counts[dest] == tuple(k - (i == n - 1) for i, k in enumerate(c))
    print(label, n, pi, max(c), len(terms.used(root)), len(free.used(dest)),
          max(terms.visits.values(), default=0))


def large():
    for n in (16, 32, 64):
        c = [2**min(i, n - i) for i in range(n)]
        stress(c, [(i, (i + 1) % n) for i in range(n)], "ring")
    for n in (10, 18, 26):
        c = [(2 + i % 2) * 2**(i // 2) for i in range(n)]
        stress(c, combinations(range(n), 2), "complete")


if __name__ == "__main__":
    small()
    varied()
    large()
