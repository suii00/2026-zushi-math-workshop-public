"""GreedyStem.md. Low bit at the interface, high bit at the root."""
from functools import cache
from heapq import heapify, heappop, heappush


@cache
def weight(n):
    return 0 if n < 2 else 1 + weight(n - 1) + weight(n - 2)


def price(n, s):
    return n - 1 + sum(weight(n - i) for i in range(n) if not (s >> i & 1))


def greedy(n, s, c):
    """Return (state, cost) for a request with free final execution."""
    if n == 1:
        return (1, s) if c == "C" else (0, 0)
    t, bit = divmod(s, 2)
    if c == "U" and not bit:
        # Calls UD on the suffix. Skip expansion of a possibly long play.
        return 0, price(n, s) + weight(n + 1) - 1 - price(n, 0)
    cost = 0
    if bit == (c == "C"):
        t, k = greedy(n - 1, t, "L" if bit else "U")
        cost += k + 1
    if c in "UL":
        t, k = greedy(n - 1, t, "D" if c == "U" else "C")
        cost += k
    return 2 * t + (c == "C"), cost


def distance(n, s, f):
    cost = 0
    while n > 1:
        t, b = divmod(s, 2)
        if b != (f & 1):
            t, k = greedy(n - 1, t, "L" if b else "U")
            cost += k + 1
        s, f = t, f >> 1
        n -= 1
    return cost + int(s > f)


def steps(n, s):
    r = 1 << (n - 1)
    if s & r:
        yield s ^ r, 1
        if n > 1:
            yield s ^ r ^ (r >> 1), 1
    else:
        yield s | r, 0
    for i in range(n - 2):
        if (s >> i) & 7 in (3, 6):
            yield s ^ (7 << i), 1


def close(edges, costs):
    d = list(costs)
    heap = [(v, s) for s, v in enumerate(d) if v != float("inf")]
    heapify(heap)
    while heap:
        v, s = heappop(heap)
        if d[s] == v:
            for t, w in edges[s]:
                if v + w < d[t]:
                    d[t] = v + w
                    heappush(heap, (v + w, t))
    return d


def check(n):
    size = 1 << n
    states = range(size)
    edges = [list(steps(n, s)) for s in states]
    base = []
    for s in states:
        d = close(edges, (0 if i == s else float("inf") for i in states))
        assert d == [distance(n, s, i) for i in states]
        p = price(n, s) + n % 2
        assert d[0] <= p + weight(n)
        base.append(d)
    raw = {"C": (1, 0), "D": (1, 1)}
    if n > 1:
        raw.update(U=(3, 3), L=(3, 1))
    for s in states:
        for c, (mask, needed) in raw.items():
            a = [float("inf")] * size
            for v, d in enumerate(base[s]):
                if v & mask == needed:
                    a[v ^ mask] = d
            t, k = greedy(n, s, c)
            assert close(edges, a) == [k + u for u in base[t]]
        for word in ("UD", "DU", "UC", "CU"):
            t, k = greedy(n, s, word[0])
            t, l = greedy(n, t, word[1])
            if word in ("UD", "DU"):
                assert t == 0 and k + l == price(n, s)
            else:
                assert k + l + base[t][0] <= price(n, s) + n % 2

    seen = {size - 1}
    todo = list(seen)
    while todo:
        s = todo.pop()
        for c in raw:
            v = greedy(n, s, c)[0]
            if v not in seen:
                seen.add(v)
                todo.append(v)
    ids = [0] * size
    for i in range(1, size + 1):
        patterns = {}
        for s in states:
            pattern = tuple((k, ids[t]) for t, k in (greedy(n, s, c) for c in raw))
            patterns.setdefault(pattern, len(patterns))
        ids = [patterns[tuple((k, ids[t]) for t, k in (greedy(n, s, c) for c in raw))]
               for s in states]
        if len(patterns) == size:
            break
    assert len(seen) == len(patterns) == size
    print(n, size * size, len(raw) * size * size, size, i)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    for length in range(1, 10):
        check(length)
