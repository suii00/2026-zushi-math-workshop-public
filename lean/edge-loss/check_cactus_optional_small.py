"""Direct rooted distances on marked cycles with two contact paths."""
from collections import Counter
from itertools import combinations, product
from check_cactus_apex_small import direct


def cases():
    for r in range(5, 11):
        for a, b in combinations(range(r), 2):
            if (a, b) > tuple(sorted((-a % r, -b % r))):
                continue
            for stem, left, right in product((1, 2), range(3), range(3)):
                p = r + stem + left + right
                if p >= 15:
                    continue
                edges = [(i, i+1) for i in range(stem+r-1)]
                edges.append((stem, stem+r-1))
                mark = set()
                t = stem+r
                for offset, size in ((a, left), (b, right)):
                    path = [stem+offset, *range(t, t+size)]
                    edges.extend(zip(path, path[1:]))
                    mark.add(path[-1])
                    t += size
                alpha, _, forced = direct(p, edges)
                if not forced:
                    continue
                for extra in (set(), set(range(stem, stem+r))):
                    full = edges + [(i, p) for i in sorted(mark | extra)]
                    value, cost, _ = direct(p+1, full)
                    if value == alpha:
                        yield r, 2 if not a else 3, p+1, alpha, cost


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    counts = Counter()
    for length, marks, n, alpha, m in cases():
        assert 5*(alpha+m-n) <= n
        counts[length, marks] += 1
    print(sorted(counts.items()))
