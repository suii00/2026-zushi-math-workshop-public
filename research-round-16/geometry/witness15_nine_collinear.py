"""Exact affine replay of the sharp one-line example with fifteen retained originals."""
from itertools import combinations

from audit_low_usefulness import OLD_SET
from two_hubs_twenty15 import prepared_base, templates
from witness18 import distribution


def main():
    removed = {(-3, 1, 1), (-961, 961, 520), (0, -961, 260), (0, 1, 1),
               (1, -5, 1), (2, 4, 1)}
    added = {(x, 1, 1) for x in (-9, -8, -7, -6, -5, 4, 5, 6, 7)}
    points = (OLD_SET-removed) | added
    assert len(points) == 24 and len(points & OLD_SET) == 15 and not (added & OLD_SET)
    assert all(y == z for _, y, z in added)
    histogram = distribution(points)
    assert histogram[0] == (1, 5)
    print('retained originals 15, additions on y=1: 9')
    print('determined lines', sum(n for _, n in histogram))
    print('open-side difference and number of lines', histogram)
    checked = 0
    for seven in combinations(sorted(added), 7):
        base = tuple(sorted(OLD_SET-removed)) + seven
        assert not any(templates(base, prepared_base(base)))
        checked += 1
    print('choices of seven axial points with no possible two-point completion to difference two', checked)


if __name__ == '__main__':
    main()
