"""Check odd-height middle matches and diagonal six-heap occurrences."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]
                       / "research-round-26" / "simplicial"))
import tail


def check():
    cap = tail.CAP = 63
    start = 8192
    length = 2048
    stop = start+length
    odd = range(1, cap+1, 2)
    rows = [tail.EMPTY]*(cap+6)
    partners = {b: {} for b in odd}
    diagonal = {b: set() for b in odd}
    pairs = {b: set() for b in odd}
    for h in range(stop):
        left = tuple(rows[1][i] for i in tail.SWAP)
        for d in range(cap+4):
            up = rows[d+1]
            cell = tail.complete(up, left)
            left = tuple(x | y for x, y in zip(left, cell))
            rows[d] = tuple(x | y for x, y in zip(up, cell))
            if h < start-cap or d > cap:
                continue
            x = cell[3].bit_length()-1
            if x in odd:
                assert d in odd and d <= x
                for a, b in ((h, h+d), (h+d, h)):
                    assert a not in partners[x]
                    partners[x][a] = b
                if h >= start:
                    pairs[x].add((h, d))
            if h >= start and d in odd and cell[7] >> d & 1:
                diagonal[d].add(h)
    need = empty = 0
    for x in odd:
        for h in range(start, stop):
            if h % 2 == 0 and h & (x-1):
                assert h in partners[x]
                need += 1
            if h in diagonal[x]:
                assert h not in partners[x]
                empty += 1
        if x >= 3 and x & (x+1) == 0:
            p = x+1
            for h in range(start, stop):
                assert (h not in partners[x]) == (h % p in (0, p-1))
            assert all(h+x not in diagonal[x] for h in diagonal[x])
            print("special", x, "active", sum(h in partners[x]
                  for h in range(start, stop)), "minimal", len(diagonal[x]))
    print("required even", need, "minimal", empty)
    for k in range(2, 7):
        chosen = range(1, 1 << k, 2)
        n = 1 << (k-1)
        error = length*3**(k-1)//n
        assert sum(length >> (x-1).bit_count() for x in chosen) == error
        total = sum(len(pairs[x]) for x in chosen)
        mind = sum(len(diagonal[x]) for x in chosen)
        print("D", (1 << k)-1, "counts", mind, error,
              (n*length-error)//2, total, n*length//2)


if __name__ == "__main__":
    check()
