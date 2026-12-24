"""Test a one-layer extension of the order-8 diagonal quotient for Circular Nim."""
from itertools import product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-3/games/01"))
from review_positions import losing_positions


def positions(limit):
    return product(range(2), range(6), range(2), range(limit+1), range(4), range(limit+1))


def recurrence(x, lookup):
    win = 0
    for i, height in enumerate(x):
        if height:
            child = list(x)
            child[i] -= 1
            incident = (1 << i) | (1 << ((i-1) % 6))
            win |= lookup(tuple(child)) & incident
    return win or 127


def project(x, onset, period, width):
    u, v = x[3], x[5]
    h = min(u, v)
    base = h if h < onset else onset + (h-onset) % period
    return (*x[:3], base+min(width, u-h), x[4], base+min(width, v-h))


def main():
    labels = {}
    for x in positions(45):
        labels[x] = recurrence(x, labels.__getitem__)
    cold = losing_positions([1, 5, 1, 22, 3, 22])
    assert all((x in cold) == (labels[x] == 127) for x in positions(22))
    print("independent full-board comparison", 96*23**2, "positions")
    for onset, period, width in [(7,8,6),(7,8,7),(7,8,8),(7,16,6),(15,8,6),(8,8,7),(9,8,7)]:
        def candidate(x):
            return labels[project(x,onset,period,width)]
        # Include all boundary representatives (and one extra diagonal period).
        limit = onset + 2*period + width + 1
        discrepancies = [(x,candidate(x),recurrence(x,candidate)) for x in positions(limit)
                         if candidate(x)!=recurrence(x,candidate)]
        print("onset/period/width",onset,period,width,"box",limit,"bad equations",len(discrepancies),
              "first", min(discrepancies,key=lambda t:(sum(t[0]),t[0])) if discrepancies else None)


if __name__ == "__main__":
    main()
