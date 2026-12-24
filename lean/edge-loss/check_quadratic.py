"""Verify the donor construction using all legal jumps and terminal matchings."""
from functools import cache
from collections import Counter
from check_branch import scores, trees


def kids(t):
    return [u for x in t for u in x if u]


@cache
def donor(t):
    us = kids(t)
    if not us:
        return 0
    if len(us) == 1:
        return donor(us[0])
    return max(scores(u)[0] for u in us) - 1


def weight(a, r):
    return a*(2*a+8*r-1)


def check(t, counts):
    if not t:
        return
    p = scores(t)[0]
    r = donor(t)
    assert r == 0 or r + 2 <= p
    ar = [(scores(u)[0], donor(u)) for u in kids(t)]
    assert 2*p >= sum(a for a,b in ar)
    assert p >= sum(b for a,b in ar) + max((a-b for a,b in ar), default=0)
    assert weight(p,r) >= p + sum(weight(a,b) for a,b in ar)
    if r:
        counts["positive"] += 1
    if any(b > 0 for a,b in ar):
        counts["donated"] += 1
    counts["trees"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    counts = Counter()
    for n in range(2, 13):
        for t in trees(n):
            check(t, counts)
    print(dict(counts))
