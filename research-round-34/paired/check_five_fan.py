"""Certify two pegs in five vertices with two distinct exits besides entry."""

from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from check_fan import GROUP, children, forward, groups
import check_exits as exits


def local():
    assert exits.TOP == ("D", "U", "UC")
    assert all(w[0] in "DU" for w in GROUP)
    # Use eight group words here, then restore the original seven for
    # the two-branch production inside forward().
    saved = exits.LOWER
    try:
        exits.LOWER = GROUP
        profiles = [exits.profile(g) for g in exits.boards()]
    finally:
        exits.LOWER = saved
    k = len(GROUP)
    assert len(profiles) == 232 and all(len(p) == 3 * k * k for p in profiles)
    pairs = {frozenset((i, j) for i in range(k) for j in range(k)
                       if all(p[t * k * k + i * k + j] == 2 for t in range(3)))
             for p in profiles}
    print("boards, sets, smallest", len(profiles), len(pairs), min(map(len, pairs)),
          flush=True)
    return pairs


def cover(rows, pairs):
    count = 0
    for a, b in product(rows, repeat=2):
        for choices in pairs:
            assert any(a[i] + b[j] >= 0 for i, j in choices)
            count += 1
    print("sets times products", count)


def main():
    assert __debug__
    pairs = local()
    with TemporaryDirectory() as temp:
        rows = children(Path(temp), "forward", forward(), "E,D")
        cover(groups(rows), pairs)


if __name__ == "__main__":
    main()
