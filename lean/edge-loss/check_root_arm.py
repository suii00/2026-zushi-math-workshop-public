"""Move the opening to any site in an attached path, then finish the tail.

Use every final state at the old attachment vertex. Other old sites are
omitted after the simulated opening: the old attachment can only be lost.
"""
from itertools import product


def check(r, s, occupied):
    # Old sites -1 (the partner in U) and 0 (the old root).
    # New path 1,...,r+s with designated root r.
    pegs = set(range(-1, r+s+1))
    paid = 0

    def jump(a, b, c):
        nonlocal paid
        assert abs(a-b) == abs(b-c) == 1 and len({a, b, c}) == 3
        assert {a, b} <= pegs and c not in pegs
        pegs.symmetric_difference_update({a, b, c})
        paid += 1

    def remove(*args):
        nonlocal paid
        assert r in args and len(args) in (1, 2)
        assert all(abs(i-r) <= 1 and i in pegs for i in args)
        pegs.difference_update(args)
        paid += 1

    t = r if r % 2 else r-1
    if t == r:
        remove(r)
    else:
        remove(r, r-1)
    for j in range(t, 1, -2):
        jump(j-2, j-1, j)
    assert paid == (r+1)//2
    jump(-1, 0, 1)
    assert pegs == set(range(1, r+1, 2)) | set(range(r+1, r+s+1))

    # All remaining old jumps are internal, so either final status is safe
    # to test even when only one is actually attained.
    if occupied:
        pegs.add(0)
        if r == 1:
            remove(1)
        else:
            jump(0, 1, 2)
            if r >= 3:
                jump(3, 2, 1)
    if s:
        if r not in pegs:
            pegs.add(r)  # free C
        remove(r, r+1)
        for j in range(r+3, r+s+1, 2):
            jump(j, j-1, j-2)
    assert all(i+1 not in pegs for i in pegs)
    assert 0 not in pegs or occupied
    # Subtract the simulated opening already paid for in the old play.
    excess = paid-1+(r+s+1)//2-(r+s)
    assert excess <= 3
    return excess


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    values = [check(*args) for args in product(range(1, 65), range(65), range(2))]
    print("cases", len(values), "largest bound", max(values))
