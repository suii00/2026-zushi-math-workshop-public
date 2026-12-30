"""Union.md. Direct play on trees, independent of word synchronization."""
from functools import cache
from itertools import combinations, permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verification"))
from trees import tree_list


def inspect(adj):
    n = len(adj)
    v = (1 << n)-1
    edges = [(1 << a, 1 << b) for a in range(n) for b in adj[a] if a < b]
    moves = [((1 << a)+(1 << b), 1 << c)
             for b in range(n) for a,c in permutations(adj[b], 2)]
    alpha = max(p.bit_count() for p in range(v+1)
                if all(p & (a+b) != a+b for a,b in edges))

    @cache
    def ends(p):
        out = set()
        for take, put in moves:
            if p & take == take and not p & put:
                out.update(ends(p-take+put))
        return out or {p}

    for x,y in edges:
        for i,j in combinations((x,y,x+y), 2):
            left, right = ends(v-i), ends(v-j)
            assert any((a | b).bit_count() >= alpha for a in left for b in right)
    ends.cache_clear()
    return len(edges)


def main():
    # Every tree has a vertex with no branch larger than half the tree.
    counts = []
    for n, trees in enumerate(tree_list(13), 1):
        if n < 2:
            continue
        total = edges = 0
        for tree in trees:
            adj = [set()]

            def grow(t, parent):
                i = len(adj)
                adj.append({parent})
                adj[parent].add(i)
                for child in t:
                    grow(child, i)
                return len(adj)-i

            if 2*max(grow(t, 0) for t in tree) <= n:
                edges += inspect(adj)
                total += 1
        counts.append((total,edges))
    print("trees", *(c for c,_ in counts))
    print("boards", sum(c for c,_ in counts), "edges", sum(e for _,e in counts))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
