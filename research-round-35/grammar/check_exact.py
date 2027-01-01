"""Small exhaustive checks for Exact.md (standard library, no files)."""
from collections import Counter
from itertools import product

from check_decay import check_rigid, profile


def partitions(n, prefix=(0,), seen=1):
    """One word per partition of the positions, in order of first occurrence."""
    if len(prefix) == n:
        yield prefix
        return
    for a in range(seen + 1):
        yield from partitions(n, prefix + (a,), max(seen, a + 1))


def branching(word, p, counts):
    n, s = len(word), p[1]
    out = [set() for _ in range(s)]
    for x, y in zip(word, word[1:]):
        out[x].add(y)
    labels = [(x, y) for x, ys in enumerate(out) if len(ys) > 1
              for y in sorted(ys)]
    assert len(labels) <= 2 * (p[2] - s + 1)
    index = {edge: i + 1 for i, edge in enumerate(labels)}
    v = tuple(index.get(edge, 0) for edge in zip(word, word[1:])) + (0,)
    pv = profile(v)
    assert all(pv[h] <= p[h + 1] + 1 for h in range(1, n))
    positions = [i for i, a in enumerate(v) if a]
    if not positions:
        assert check_rigid(word)
        counts["deterministic"] += 1
        return

    # Memoize the remaining suffix, excluding the next branching letter.
    suffix = {}
    for i in positions[:-1]:
        source, a = labels[v[i] - 1]
        path = []
        while len(out[a]) < 2 and a not in suffix:
            assert len(out[a]) == 1 and a not in path
            path.append(a)
            a, = out[a]
        part = suffix.get(a, ())
        for b in reversed(path):
            part = (b,) + part
            suffix[b] = part
        assert len(out[source]) >= 2
    assert len(suffix) <= s

    def decode(k):
        if k == 0:
            return ()
        x, y = labels[k - 1]
        return (x,) + suffix.get(y, ())

    last = positions[-1]
    prefix, tail = word[:positions[0]], word[last + 1:]
    assert len(prefix) <= s and check_rigid(tail)
    middle = tuple(a for k in v[:last] for a in decode(k))
    assert prefix + middle + (labels[v[last] - 1][0],) + tail == word
    counts["branched"] += 1
    if v[last] in v[:last] and decode(v[last]) != word[last:]:
        counts["truncated"] += 1


def upper(limit):
    counts = Counter()
    for n in range(2, limit + 1):
        for s in range(1, n + 1):
            cycle = [i % s for i in range(n)]
            assert profile(cycle)[1:] == [min(s, n - h + 1) for h in range(1, n + 1)]
        for word in partitions(n):
            counts["all"] += 1
            p = profile(word)
            assert p[1] == max(word) + 1
            branching(word, p, counts)
            for h in range(2, n + 1):
                assert min(p[1], n - h + 1) <= p[h]
                assert p[h - 1] <= p[h] + 1
                if p[h] < p[h - 1]:
                    assert p[h - 1] == n - h + 2
                if p[h] <= p[1] + h - 2:
                    k = next(t for t in range(1, h) if p[t + 1] <= p[t])
                    u = tuple(word[i:i + k] for i in range(n - k + 1))
                    assert check_rigid(u)
                    assert tuple(a[0] for a in u) + word[n - k + 1:] == word
                    counts["rigid"] += 1
    print("upper", sorted(counts.items()))


def lower(limit):
    trials = 0
    for m in range(1, limit + 1):
        for word in partitions(m):
            pu = profile(word) + [0]
            r = pu[1]
            for stride, new in product(range(2, 7), (0, 3)):
                s = r + new
                if s < 2:
                    continue
                core = tuple(x for a in word for x in (a,) + (0,) * (stride - 1))
                for padding in (r, r + stride - 1):
                    full = tuple(range(r, s)) + core + (0,) * padding
                    n = len(full)
                    assert (n - s) // stride == m
                    assert full[new:new + m * stride:stride] == word
                    p = profile(full)
                    assert p[1] == s
                    for h in range(2, stride + 1):
                        assert p[h] <= s + (r - 1) * (h - 1)
                    for h in range(stride + 1, n + 1):
                        lengths = [(h + j + stride - 1) // stride for j in range(stride)]
                        assert sum(lengths) <= h + 2 * stride
                        assert p[h] <= new + padding + sum(pu[u] for u in lengths if u <= m)
                    trials += 1
    print("lower", trials)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    upper(10)
    lower(7)
