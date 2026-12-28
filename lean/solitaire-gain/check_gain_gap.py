"""Compare independence deficits on every two-peg gain in Harish v1.0.0.

Python 3.12: python3.12 -B check_gain_gap.py peg-solitaire-atlas-v1.0.0.zip
Run check_atlas.py separately to validate the census and the spanning table.
"""

import sys
from collections import Counter
from functools import cache
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile

from check_atlas import DIGEST, compute, cycle_key, graph, rows, tree_key


def independence(adj):
    """Either omit one vertex or take it and rule out all its neighbors."""
    @cache
    def best(vertices):
        if not vertices:
            return 0
        v = min(vertices)
        rest = vertices - {v}
        return max(best(rest), 1 + best(rest - adj[v]))

    return best(frozenset(range(len(adj))))


def check(z):
    counts = Counter()
    examined = 0
    for n in range(4, 15):
        trees = {tree_key(graph(r)): int(r["fs"]) for r in rows(z, f"results_{n}.csv")}
        for r in rows(z, f"uresults_{n}.csv"):
            g = graph(r)
            k = len(cycle_key(g))
            before = int(r["fs"])
            for i in range(k):
                j = (i + 1) % k
                h = [s.copy() for s in g]
                h[i].remove(j)
                h[j].remove(i)
                after = trees[tree_key(h)]
                examined += 1
                if after - before != 2:
                    continue
                a, b = independence(g), independence(h)
                counts[b - a, a - before, b - after] += 1
                if a - before > 1:
                    print("exception", n, r["id"], (i, j), r["edges"])
                    assert (n, int(r["id"]), i, j) == (14, 1638, 0, 1)
                    cut = next(t for t in rows(z, "spanning_results.csv")
                               if int(t["id"]) == 81888)
                    assert graph(cut) == h
                    for adj, row, score in [(g, r, before), (h, cut, after)]:
                        edges = [(u, v) for u, ns in enumerate(adj) for v in ns if u < v]
                        maxima, _ = compute(n, edges)
                        assert maxima == list(map(int, row["per_hole_max"].split()))
                        assert max(maxima) == score == int(row["fs"])
                        print("alpha, F, by hole", independence(adj), score, maxima)
    print("deletions", examined, "gain two", sum(counts.values()))
    print("counts (alpha gain, gap before, gap after)", sorted(counts.items()))
    assert examined == 256044
    assert counts == {(1, 1, 0): 451, (1, 2, 1): 1}


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit(__doc__)
    archive = Path(sys.argv[1])
    if sha256(archive.read_bytes()).hexdigest() != DIGEST:
        raise SystemExit("Expected the original Zenodo v1.0.0 zip.")
    with ZipFile(archive) as z:
        check(z)
