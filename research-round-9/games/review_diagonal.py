"""Compare the compressed labels with all legal two-heap moves in a finite box."""
from itertools import product
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / 'research-round-3/games/01'))
sys.path.insert(0, str(root / 'research-round-7/games'))
from review_positions import losing_positions
from diagonal import tables, project


def main():
    limit = 56
    limits = [1, 6, 1, limit, 3, limit]
    cold = losing_positions(limits)
    box = 34 + 15 + 8
    labels = tables(6, box)
    count = 0
    for board in product(*(range(v + 1) for v in limits)):
        a, b, c, u, e, v = board
        x, y = project(u, v, 34, 16, 8)
        label = labels[a, b, c, e][x * (box + 1) + y]
        assert (board in cold) == (label == 127), board
        count += 1
    print('boards', count, 'P', len(cold), 'mismatches', 0)


if __name__ == '__main__':
    main()
