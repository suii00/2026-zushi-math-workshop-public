"""Independent affine replay of the sharp fifteen-retained example."""

from audit_low_usefulness import OLD_SET
from seven_general15 import general_position
from witness18 import ADD, REMOVE, distribution


def main():
    old = OLD_SET - REMOVE - {(-3, 1, 1), (-2, 1, 1), (1, -5, 1)}
    extra = ADD | {(-5, 2, 2), (-9, 5, 2), (15, -77, 16)}
    assert len(old) == 15 and len(extra) == 9
    assert not extra & OLD_SET and general_position(tuple(extra))
    histogram = distribution(old | extra)
    assert histogram[0] == (2, 26)
    print("retained old points", len(old), "new points in general position", len(extra))
    print("determined lines", sum(n for _, n in histogram), "imbalance distribution", histogram)


if __name__ == "__main__":
    main()
