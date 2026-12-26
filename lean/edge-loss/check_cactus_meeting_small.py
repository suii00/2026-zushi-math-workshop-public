"""Direct root-game checks when a junction itself belongs to a cycle."""
from collections import Counter
from itertools import chain, product
from check_cactus_apex_small import direct
from check_cactus_graft_small import heads


def instances():
    for n, edges, v in heads():
        # Root 0 must be a leaf.
        if sum(0 in e for e in edges) != 1:
            continue
        for left, right in product((1, 2, 4), (0, 1, 2, 4)):
            if right > left:
                continue
            for tail, middle in product((0, 1), (0, 1)):
                if middle and left < 4:
                    continue
                h = list(edges)
                p = n
                contacts = set()
                for k in (left, right):
                    path = [v, *range(p, p+k)]
                    h.extend(zip(path, path[1:]))
                    contacts.add(path[-1])
                    p += k
                if tail:
                    h.append((n+left-1, p))
                    p += 1
                if middle:
                    h.append((n+1, p))
                    p += 1
                if p >= 15:
                    continue
                alpha, _, forced = direct(p, h)
                if not forced:
                    continue
                for extra in {frozenset(), frozenset({n-1}), frozenset(range(1, n))}:
                    full = h + [(i, p) for i in sorted(contacts | extra)]
                    a, m, _ = direct(p+1, full)
                    if a == alpha:
                        yield 'siblings' if right else 'ancestor', p+1, a, m


def intervals():
    # Two or three marks on a cycle, with at least six internal points
    # on one of its arcs. The stem to root 0 meets mark 1.
    for r, stem, offset in product(range(8, 13), (1, 2), (0, 1, 2)):
        for three in (False, True):
            if r-1-int(three) < 7:
                continue
            p = r+stem+int(offset > 0)
            if p >= 15:
                continue
            h = [(v, v+1) for v in range(stem+r-1)] + [(stem, stem+r-1)]
            if offset:
                h.append((stem+r-offset, p-1))
            alpha, _, forced = direct(p, h)
            if not forced:
                continue
            contacts = {stem+int(three), stem+1+int(three)}
            for extra in (set(), set(range(stem, stem+r))):
                full = h + [(i, p) for i in sorted(contacts | extra)]
                a, m, _ = direct(p+1, full)
                if a == alpha:
                    yield 'three' if three else 'two', p+1, a, m


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    counts = Counter()
    for kind, n, alpha, m in chain(instances(), intervals()):
        assert 5*(m+alpha-n) <= n
        counts[kind] += 1
    print(dict(counts))
