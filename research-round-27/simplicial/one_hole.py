"""Permanent omissions in Auxiliary Nim and the resulting five-heap paths."""
from pathlib import Path
import runpy

WIDTH = 256
CAP = 254
CUTOFF = 11520
START = CUTOFF + 2*WIDTH
MASK = (1 << WIDTH) - 1


def formula(b, h):
    if h % 2 or not (h & b):
        return h+b+1
    return h+b-1 - ((b & -b) if not ((h-2) & b) else 0)


def overlap_checks(small):
    overlaps = rebased = 0
    for x in range(2, CAP+1, 2):
        for y in range(2, CAP+1, 2):
            if not x & y:
                continue
            overlaps += 1
            assert small[x, y] < x+y+1
            if (x-2) & y:
                continue
            low = x & -x
            X, Y = x-low, y-low
            if not X:
                continue
            L = X & -X
            base = Y - Y % (2*L)
            assert Y-base <= L-2*low and not ((X-1) & base)
            for j in range(Y-base+low+1):
                assert (X-1) ^ (base+j) == X+base-1-j
                assert small[X-1, base+j] == X+base+j
                rebased += 1
    print("overlaps", overlaps, "rebased", rebased)


def certificates():
    # Each integer is a bitset of values, measured from the current block base.
    previous = [0] * (CAP+1)
    played = [0] * (CAP+1)
    missing = [0] * (CAP+1)
    small = {}
    good = set()
    for base in range(0, START+WIDTH, WIDTH):
        for r in range(WIDTH):
            column = 0
            for b in range(CAP+1):
                # At this cell, the row or column may move alone or with
                # the central stone. Removing only the centre gives b XOR h.
                nim = 1 << (b ^ r)
                bad = column | previous[b] | nim
                g = (bad+1) & ~bad
                previous[b] |= g | nim
                played[b] |= g
                column |= g | nim
                if not base:
                    small[b, r] = g.bit_length()-1
                if base >= START and b in good:
                    assert g == 1 << (formula(b, base+r)-base)
        for b in range(CAP+1):
            missing[b] += WIDTH - (played[b] & MASK).bit_count()
            previous[b] >>= WIDTH
            played[b] >>= WIDTH
        if base + WIDTH == CUTOFF:
            # Each subsequent g_b(h) exceeds CUTOFF, by the XOR lower bound.
            count = [missing[b] + int(not (played[b] & 1)) for b in range(CAP+1)]
            good = {b for b in range(2, CAP+1, 2) if count[b] == count[b-1] == b}

    other = [b for b in range(2, CAP+1, 2) if b not in good]
    assert other == [4, 8, 10, 12, 16, 20, 24, 32, 34, 48, 64, 66, 128, 130, 192]
    assert all(b.bit_count() <= 2 for b in other)
    print("certified", len(good), "through", CAP, "cutoff", CUTOFF)
    print("not certified", *other)
    print("formula checks", len(good) * WIDTH)
    overlap_checks(small)
    return good


def compare_paths(good):
    # Independent round-26 recurrence on the six-heap game itself.
    old = Path(__file__).resolve().parents[2] / "research-round-26/simplicial/tail.py"
    code = runpy.run_path(str(old))
    complete, swap, width = code["complete"], code["SWAP"], code["W"]
    small = {b for b in good if b <= code["CAP"]}
    keep = sum(1 << b for b in small)
    state = [code["EMPTY"]] * (width+2)
    for h in range(START + WIDTH):
        left = [state[1][m] for m in swap]
        for d in range(width+1):
            up = state[d+1]
            q = complete(up, left)
            if h >= START:
                expected = 1 << d if d in small and h % 2 and h & d else 0
                assert q[6] & keep == expected
            if d and START <= h+d < START+WIDTH:
                assert not (q[5] & keep)
            left = [x | y for x, y in zip(left, q)]
            state[d] = [x | y for x, y in zip(up, q)]
    print("path checks", len(small) * (2*width+1) * WIDTH)


if __name__ == "__main__":
    compare_paths(certificates())
