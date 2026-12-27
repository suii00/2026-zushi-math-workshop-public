"""Small-height stars at multiples of powers of two. Python 3.12."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]
                       / "research-round-26" / "simplicial"))
import tail
from residues import grundy


def stars():
    limit = 128
    top = 1024
    g = grundy(top)
    tail.CAP = top + limit
    up = [tail.EMPTY]*(top+1)
    groups = {}
    violations = []
    triples = candidates = missing = inverted = 0
    highest = (-1, 0, 0)
    for x in range(limit):
        left = tail.EMPTY
        step = 1 << x.bit_length()
        holes = set(range(top))-set(g[x])
        assert len(holes) <= x+1
        if x and x % 2 == 0:
            assert len(holes) <= x
        assert len(holes & set(range(step))) >= 1 << x.bit_count()
        for y in range(step):
            if (x | y) == step-1:
                assert g[x][y] >= step
        windows = 0
        for c in range(top+1):
            result = tail.complete(up[c], left)
            up[c] = tuple(a | b for a, b in zip(up[c], result))
            left = tuple(a | b for a, b in zip(left, result))
            centre = result[3].bit_length()-1
            if x+c:
                assert centre < x+c
            if centre > x ^ c:
                violations.append((x, c, centre, x ^ c))
            if not x or not c or c % step:
                continue
            triples += 1
            v = result[7].bit_length() - 1
            assert not (result[5] or result[6])
            assert c-x <= v <= c+x
            by_c = groups.setdefault(c, {})
            assert v not in by_c
            by_c[v] = x
            a = [b for b in range(c-x+1, c) if b in holes]
            if a:
                candidates += 1
                missing += len(a)
                highest = max(highest, (len(a), x, c))
                if c > step:
                    windows += 1
            for b in a:
                if x not in g[b]:
                    inverted += 1
        assert windows <= x+1-(x > 0 and x % 2 == 0)-(1 << x.bit_count())
    assert (114, 179, 194, 193) in violations
    print("first XOR exception", violations[0])
    print("pairs", triples, "unmatched", 0)
    print("windows", candidates, "holes", missing, "mutual", inverted,
          "largest", highest)
    for c, seen in groups.items():
        n = min(c & -c, limit)-1
        assert len(seen) == n
        for t in (1, 3, 7, 15, 31, 63, 127):
            if t <= n:
                gaps = {abs(v-c) for v, x in seen.items() if x <= t and v != c}
                assert len(gaps) >= t//2
    print("centres", len(groups), "largest star", max(map(len, groups.values())))


if __name__ == "__main__":
    stars()
