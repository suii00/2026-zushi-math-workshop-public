"""Construct minimum positive missing-pair examples and check the odd rigidity."""

from collections import Counter, defaultdict
from itertools import combinations

from gossip_bounds import check_schedule


def scan(n):
    m = (n - 1) // 2
    assert n == 2 * m + 1 and m >= 2
    calls = []
    holders = defaultdict(list)
    holders[1] = [0]
    for i in range(1, m + 1):
        pair = (2 * i - 1, 2 * i)
        calls.append(pair)
        holders[1 << i] = list(pair)

    def merge(a, b):
        assert not a & b
        u, v = holders[a].pop(), holders[b].pop()
        calls.append((u, v))
        holders[a | b].extend((u, v))

    prefix = {1: 2}
    for i in range(2, m):
        merge(prefix[i - 1], 1 << i)
        prefix[i] = prefix[i - 1] | (1 << i)
    suffix = {m + 1: 1}
    for i in range(m, 1, -1):
        merge(1 << i, suffix[i + 1])
        suffix[i] = (1 << i) | suffix[i + 1]
    merge(prefix[m - 1], 1 << m)
    for i in range(1, m):
        merge(prefix[i], suffix[i + 1])
    assert len(calls) == 2 * n - 5
    return calls


def missing(vertices, calls):
    state = {u: 1 << u for u in vertices}
    for u, v in calls:
        assert not state[u] & state[v]
        state[u] = state[v] = state[u] | state[v]
    return {(u, v) for u in vertices for v in vertices if not state[v] & (1 << u)}


def verify_peel(vertices, calls):
    holes = missing(vertices, calls)
    assert len(holes) == 4
    source, = (u for u, count in Counter(i for i, _ in holes).items() if count == 2)
    sink, = (v for v, count in Counter(j for _, j in holes).items() if count == 2)
    destinations = {v for u, v in holes if u == source}
    sources = {u for u, v in holes if v == sink}

    def neighbors(u, schedule):
        return [a if b == u else b for a, b in schedule if u in (a, b)]

    p = neighbors(source, calls)[0]
    q = neighbors(p, calls)[0]
    w = neighbors(sink, calls)[-1]
    a = neighbors(w, calls)[-1]
    assert q in destinations and a in sources and a != q
    r, = destinations - {q}
    b, = sources - {a}
    assert neighbors(q, calls) == [p, r] and neighbors(a, calls) == [b, w]
    assert all({u, v} != {q, a} for u, v in calls)
    even = [e for e in calls if q not in e]
    assert missing(vertices - {q}, even) == {(source, r), (p, r), (a, sink), (b, sink)}
    shorter = [e for e in even if a not in e]
    assert len(shorter) == len(calls) - 4
    assert missing(vertices - {q, a}, shorter) == {(source, r), (p, r), (b, sink), (b, w)}
    return vertices - {q, a}, shorter


def enumerate_states(n):
    # All actors are interchangeable for future calls. Relabel the two people
    # in the first call to 0,1; retain all distinct source bits thereafter.
    first = tuple(sorted([3, 3] + [1 << i for i in range(2, n)]))
    known = {(first, 1)}
    stack = list(known)
    best = n * n - n
    at_four = set()
    while stack:
        state, count = stack.pop()
        defect = n * n - sum(bin(x).count("1") for x in state)
        if defect:
            best = min(best, defect)
        if defect == 4:
            at_four.add(count)
        for i, j in combinations(range(n), 2):
            if state[i] & state[j]:
                continue
            state1 = list(state)
            state1[i] = state1[j] = state[i] | state[j]
            key = (tuple(sorted(state1)), count + 1)
            if key not in known:
                known.add(key)
                stack.append(key)
    return len(known), best, sorted(at_four)


def main():
    for n in (5, 6, 7):
        states, best, edges = enumerate_states(n)
        assert best == (3 if n == 5 else 4)
        if n % 2:
            assert edges == [2 * n - 5]
        print(f"n={n}: {states} nonempty schedule states with length; "
              f"minimum positive missing={best}, edges at four missing={edges}")
    for n in range(7, 130, 2):
        calls = scan(n)
        people = set(range(n))
        assert check_schedule(people, calls) == n * n - 4
        while len(people) > 5:
            people, calls = verify_peel(people, calls)
        assert len(calls) == 5 and check_schedule(people, calls) == 21
    print("All odd orders 7..129: increasing-walk enumeration verified n²−4 pairs, "
          "2n−5 calls; checked one- and two-vertex deletions down to five.")


if __name__ == "__main__":
    main()
