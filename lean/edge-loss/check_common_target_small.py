"""Gap two across a mandatory common neighbour. Direct one-hole play."""

from collections import Counter
from itertools import combinations
from check_two_gaps_small import verify
from check_small_fans import tables


def family(kind):
    # y=2, x=3, c=4, u=5, v=6. The two K4s leave one K2 each in H.
    base = set(combinations(range(4), 2)) | set(combinations(range(5, 9), 2))
    base.update({(3, 4), (4, 5)})
    free = [(i, 4) for i in range(3)] + [(4, i) for i in range(6, 9)]
    if kind == "isolated":
        n, alpha = 9, 3
    elif kind == "two isolated":
        n, alpha = 10, 4
        base.add((3, 9))
        # Avoid a perfect matching using 3--9 and a second edge to c on the left.
        free = free[3:]
    else:
        # H has the path c--9--10. Add edges from 9 to either K4,
        # keeping a maximum independent set containing c and 10.
        n, alpha = 11, 4
        base.update({(4, 9), (9, 10)})
        free.extend((i, 9) for i in range(9) if i != 4)
    at, size, pair = tables(n)
    out = at[2] | at[3] | at[5] | at[6]
    count = Counter()
    for mask in range(1 << len(free)):
        edges = base | {e for i, e in enumerate(free) if mask >> i & 1}
        valid = (1 << (1 << n)) - 1
        for e in edges:
            valid &= ~pair[e]
        if not (valid & size[alpha] & ~out):
            continue
        assert not any(valid & s for s in size[alpha+1:])
        assert not (valid & size[alpha] & ~out & ~at[4])
        verify(n, edges, count)
    assert count["graphs"] == count["gap two"] > 0
    print(kind, count["graphs"], count["separated only"], count["tight"])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    for name in ("isolated", "two isolated", "matched"):
        family(name)
