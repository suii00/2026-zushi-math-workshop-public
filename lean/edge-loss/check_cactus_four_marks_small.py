"""Direct root-game distances for two contacts separated by squares."""
from collections import Counter
from itertools import product
from check_cactus_apex_small import direct


def cases():
    # Arc lengths are in edges. The terminal marks belong to the joint list.
    for m in (1, 2):
        for blocks in product(((1, 2), (1, 3), (2, 2)), repeat=m):
            if all(a+b == 3 for a, b in blocks):
                continue
            for walks in product((0, 1), repeat=m+1):
                h, joints, corners = [], [0], []
                v, order = 0, 1
                for j, length in enumerate(walks):
                    if length:
                        h.append((v, order))
                        v = order
                        order += 1
                        joints.append(v)
                    if j == m:
                        continue
                    end = order
                    order += 1
                    for d in blocks[j]:
                        mids = list(range(order, order+d-1))
                        chain = [v, *mids, end]
                        h.extend(tuple(sorted(t)) for t in zip(chain, chain[1:]))
                        corners.extend(mids)
                        order += d-1
                    v = end
                    joints.append(v)
                for k, tail in product((1, 2), (0, 1)):
                    n = order+k+tail
                    if n >= 15:
                        continue
                    for u in joints+corners:
                        path = [*range(k), u+k]
                        edges = list(zip(path, path[1:])) + [(i+k, j+k) for i, j in h]
                        if tail:
                            edges.append((v+k, n-1))
                        alpha, _, forced = direct(n, edges)
                        if not forced:
                            continue
                        for extra in (set(), set(corners), set(range(order))):
                            contacts = {0, v} | extra
                            full = edges + [(i+k, n) for i in sorted(contacts)]
                            a, cost, _ = direct(n+1, full)
                            if a == alpha:
                                yield m, 'three' if u in corners else 'two', n+1, a, cost


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    counts = Counter()
    for m, kind, n, alpha, cost in cases():
        assert 5*(alpha+cost-n) <= n
        counts[m, kind] += 1
    print(sorted(counts.items()))
