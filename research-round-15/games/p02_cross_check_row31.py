"""Problem 02 (Round 12): Independent verification of 3-heap Gale's Nim Grundy Theorems 2A & 2B
by both direct mex recursion (a,b,c <= 35) and cross-check against Round 4's RowArray31.lean."""
from math import comb
from pathlib import Path
import re
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[2]


def main():
    N = 35
    G = [[[0] * (N + 1) for _ in range(N + 1)] for _ in range(N + 1)]
    for a in range(N + 1):
        for b in range(N + 1):
            for c in range(N + 1):
                active = (a > 0) + (b > 0) + (c > 0)
                if active <= 1:
                    G[a][b][c] = 0
                    continue
                opts = set()
                for x in range(a):
                    opts.add(G[x][b][c])
                for x in range(b):
                    opts.add(G[a][x][c])
                for x in range(c):
                    opts.add(G[a][b][x])
                m = 0
                while m in opts:
                    m += 1
                G[a][b][c] = m

    # Verify Theorem 2A: G(1, b, c) == b ^ c for all 1 <= b, c <= N
    for b in range(1, N + 1):
        for c in range(1, N + 1):
            assert G[1][b][c] == (b ^ c), (1, b, c, G[1][b][c], b ^ c)
    # Verify Theorem 2B: G(a, a, 1) == 0 and G(a, a, c) == c for all a >= 2, c >= 2
    for a in range(2, N + 1):
        assert G[a][a][1] == 0, (a, G[a][a][1])
        for c in range(2, N + 1):
            assert G[a][a][c] == c, (a, c, G[a][a][c])
    print(f"Direct mex check (a,b,c <= {N}): Theorem 2A and Theorem 2B verified with 0 errors.")

    # Cross-check against Round 4 archived RowArray31.lean (0 <= a <= b <= c <= 31)
    archive = ROOT / "research-round-4/gale/gale-round4.zip"
    with ZipFile(archive) as zf:
        src = zf.read("lean/problem02-gale-lower-bound/round4/RowArray31.lean").decode()
    codes = list(map(int, re.search(r"#\[([0-9,\s]+)\]", src).group(1).split(",")))

    def rank(a, b, c):
        return comb(c + 1, 3) + comb(b, 2) + a - 1

    # Check exact agreement for (1, b, c) and (a, a, c) on 1 <= a <= b <= c <= 31
    checked = 0
    for b in range(1, 32):
        for c in range(b, 32):
            v = b ^ c
            expected = 1 if v == 0 else (v + 2 if c <= v <= 31 else (0 if v < c else None))
            code = codes[rank(1, b, c)]
            if expected is not None:
                assert code == expected, ((1, b, c), code, expected)
                checked += 1
    for a in range(2, 32):
        for c in range(a, 32):
            assert codes[rank(a, a, c)] == c + 2, ((a, a, c), codes[rank(a, a, c)])
            checked += 1
        for c in range(2, a):
            assert codes[rank(c, a, a)] == 0, ((c, a, a), codes[rank(c, a, a)])
            checked += 1
    print(f"RowArray31.lean cross-check: {checked} entries matched 100%.")


if __name__ == "__main__":
    main()
