"""Test both sufficient conditions by direct ordinary play."""
from collections import Counter

from check_paired_contact import graph
from check_cut_residual import graphs


def check(n, edges, counts):
    _, _, full, _, adj, parts, score, alpha = graph(n, edges, 0)
    vertices = {v for v in adj if full & v}
    a = alpha(full)
    f = max(score(full, v) for v in vertices)
    two_connected = n >= 3 and all(len(list(parts(full ^ v))) == 1 for v in vertices)
    square = n == 4 and all(len(adj[v]) == 2 for v in vertices)
    counts["graphs"] += 1
    assert 2*f >= a
    if 2*f == a:
        counts["equal"] += 1

    def matching(s):
        if not s:
            return True
        r = min(s)
        return any(matching(s - {r, v}) for v in adj[r] & s)

    def last_endpoint(d, good):
        if len(d) == 1:
            return bool(d & good)
        for r in d & good:
            for s in adj[r] & d:
                for c in d - {r, s}:
                    if matching(d - {c, r, s}):
                        return True
        return False

    for v in vertices:
        nv = adj[v]
        W = full ^ (v | sum(nv))
        if 1 + alpha(W) != a:
            continue
        pieces = list(parts(W))
        if two_connected and len(nv) == 2:
            q = sum(p.bit_count() >= 2 for p in pieces)
            counts["degree2"] += 1
            counts[f"large-{q}"] += 1
            assert (2*f == a) == square
        if W.bit_count() < 2 or len(pieces) != 1:
            continue
        high = {u for u in vertices if u & W and 2*score(W, u) >= a - 1}
        good = {r for r in nv if adj[r] & high}
        if len(nv) % 2:
            covered = last_endpoint(nv, good)
        else:
            covered = any(last_endpoint(nv - {z}, good)
                          for z in nv if sum(adj[z]) & W)
        if covered:
            counts["matching"] += 1
            counts[f"degree-{len(nv)}"] += 1
            assert 2*f > a


if __name__ == "__main__":
    stats = Counter()
    for size, edges in graphs(8):
        check(size, edges, stats)
    print(dict(sorted(stats.items())))
