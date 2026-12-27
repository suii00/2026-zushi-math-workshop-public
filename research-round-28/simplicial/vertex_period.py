"""CN(6,2) at two arithmetic progressions. Python 3.12, no packages."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]
                       / "research-round-26" / "simplicial"))
import tail
from residues import grundy


def check_three():
    g = grundy(1024)
    checks = 0
    for m in (8, 16, 32, 64, 128, 256):
        for c in range(m, 1025, m):
            for e in range(1, m-1, 2):
                assert g[e-1][c-e-2] == c-2
                checks += 1
    print("three heaps", checks)


def check_six():
    cap = tail.CAP = 63
    m = 128
    first, last = 8192, 12288
    assert first % m == last % m == 0 and m > cap+1
    anchors = {c: {} for c in range(first, last+1, m)}
    seen = 0
    early = None
    state = [tail.EMPTY]*(cap+6)
    for h in range(last+cap):
        left = tuple(state[1][j] for j in tail.SWAP)
        for d in range(cap+4):
            up = state[d+1]
            q = tail.complete(up, left)
            left = tuple(a | b for a, b in zip(q, left))
            state[d] = tuple(a | b for a, b in zip(q, up))
            if d > cap:
                continue
            v = h+d
            if (h+2) % m == 0:
                expected = d if d == 0 or (d >= 3 and d % 2) else -1
                actual = q[3].bit_length()-1
                if h+2 in anchors:
                    assert actual == expected
                    seen += 1
                elif actual != expected and early is None:
                    early = h, d, actual, expected
            if d and v+2 in anchors:
                assert not q[3]
                seen += 1
            x = q[7].bit_length()-1
            if x >= 3 and x % 2:
                for end, gap in ((h, d), (v, -d)):
                    if end+1 in anchors:
                        pairs = anchors[end+1]
                        assert x not in pairs and 0 < abs(gap) <= x
                        pairs[x] = gap
                    assert end+2-x not in anchors
    for pairs in anchors.values():
        assert set(pairs) == set(range(3, cap+1, 2))
    print("early (h, d, actual, expected)", early)
    print("path pairs", seen, "matched and forbidden", sum(map(len, anchors.values())))
    for x in (3, 5, 9, 17, 33):
        print("height", x, "offsets", sorted({pairs[x] for pairs in anchors.values()}))


if __name__ == "__main__":
    check_three()
    check_six()
