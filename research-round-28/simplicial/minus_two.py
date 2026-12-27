"""Check the rows p-2 of the three-, five- and six-heap games."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]
                       / "research-round-26" / "simplicial"))
import tail
from residues import grundy


def check_three():
    g = grundy(1024)
    low = top = cross = 0
    first = None
    for p in (4, 8, 16, 32, 64, 128, 256, 512):
        b = p-2
        for h, value in enumerate(g[b]):
            c, t = h-h%p, h%p
            if value < c+p:
                assert t % 2 == 0 and value == c+p-1-t
                low += 1
            if t % 2:
                if value != h+b+1 and first is None:
                    first = b, h, value, h+b+1
                if all(g[i][k] == k+i+1
                       for k in range(c+1, h+1, 2) for i in range(1, b, 2)):
                    assert value == h+b+1
                    top += 1
        for r in range(1, p-2, 2):
            t = p-2-r
            assert g[r][t-1] == b
            cross += 1
    print("low values", low, "odd maxima", top, "same block", cross)
    print("early (b, h, actual, maximum)", first)


def check_paths():
    start, end, cap = 8192, 8448, 62
    tail.CAP = cap
    pairs = six = 0
    early = None
    state = [tail.EMPTY]*(cap+6)
    for h in range(end):
        left = tuple(state[1][j] for j in tail.SWAP)
        for d in range(cap+4):
            up = state[d+1]
            q = tail.complete(up, left)
            left = tuple(a | b for a, b in zip(q, left))
            state[d] = tuple(a | b for a, b in zip(q, up))
            if d > cap:
                continue
            for p in (4, 8, 16, 32, 64):
                b = p-2
                if d > b:
                    continue
                right = bool(q[6] >> b & 1)
                back = bool(q[5] >> b & 1)
                expected = (d == b and h % 2 == 1 and h % p != 1)
                if h < start:
                    if h and early is None and (right != expected or back):
                        early = b, h, d, right, back, expected
                    continue
                assert right == expected and not back
                pairs += 2
                if d == b:
                    mark = bool((q[5] | q[6] | q[7]) >> d & 1) and not q[7]
                    assert mark == expected
                    six += 1
    print("five heaps", pairs, "six heaps", six)
    print("early (b, h, d, forward, backward, rule)", early)


if __name__ == "__main__":
    check_three()
    check_paths()
