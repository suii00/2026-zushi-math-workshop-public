"""Local move counts and constructive prices for square branches."""

from collections import deque
from itertools import permutations

from short_price import COST, ONE, ZERO, add, divide, saving, sub

EDGES = ((0, 1), (1, 2), (2, 3), (3, 4), (1, 4))
FULL = 31


def independent(s):
    return all(not (s >> a & s >> b & 1) for a, b in EDGES)


def moves(s):
    # Mask x,y,a,b,c. Allow x-only receipts (C), x-only donations (D),
    # and both directions between y and the root through x (U,L).
    for a, b, c in permutations(range(5), 3):
        if (min(a, b), max(a, b)) not in EDGES or (min(b, c), max(b, c)) not in EDGES:
            continue
        ab = (1 << a) + (1 << b)
        mask = ab + (1 << c)
        if s & mask == ab:
            yield s ^ mask, ""
    if s & 1:
        yield s - 1, "D"
        yield s ^ 3, "U" if s & 2 else "L"
    else:
        yield s + 1, "C"


def successors(s, first=False):
    for t, action in moves(s):
        if first and action not in ("", "L"):
            continue
        yield t, int(action != "C"), int(action != "D")


def local(hole):
    start = FULL if hole < 0 else FULL ^ (1 << hole)
    first = hole >= 1
    target = 3 - (hole >= 0)
    # Minimise M or X, then trace all M-tight paths.
    minima = []
    for cost in (0, 1):
        d = {(start, first): 0}
        queue = deque(d)
        while queue:
            s, initial = queue.popleft()
            for t, m, x in successors(s, initial):
                value = d[s, initial] + (m, x)[cost]
                if value < d.get((t, False), 100):
                    d[t, False] = value
                    queue.append((t, False))
        minima.append(tuple(min((v for (s, _), v in d.items()
                                 if independent(s) and s.bit_count() == g),
                                default=None) for g in (0, 1, 2, 3)))
    for g, (m, x) in enumerate(zip(*minima)):
        if m is not None:
            assert m >= target and x >= 3*g - 4 - 2*(hole >= 0)

    reached = {(start, first, 0, 0)}
    todo = list(reached)
    for s, initial, m, x in todo:
        for t, u, v in successors(s, initial):
            state = t, False, m + u, x + v
            if m + u <= target and state not in reached:
                reached.add(state)
                todo.append(state)
    table = []
    for g in range(4):
        col = sorted({x - m for s, _, m, x in reached
                      if independent(s) and s.bit_count() == g and m == target})
        assert all(target + d - 3*g + 4 + 2*(hole >= 0) != 1 for d in col)
        table.append(col)
    print("Fxyabc"[hole + 1], *minima, table)


def lift(w, z):
    bits = [1] + [int(t == "R") for t in w] + [1-z]
    v = ""
    for a, b, t in zip(bits, bits[1:], w + "_"):
        if a == b:
            v += "FE"[a]
        if t in "FE":
            v += "SR"[int(t == "E")]
    return v


def cost(w):
    total = ZERO
    for t in w:
        total = add(total, COST[t])
    return total


def limit(w, sigma):
    for h in (1, 2, 3):
        p = (sigma + 1 - h) % 2
        w = lift(w, p)
        if w == "F" and p == 1:
            return ZERO
        if len(w) >= 2 and set(w) <= set("FS") and w[:2] != "SS":
            return divide(sub(cost(w), saving(p)), h)
    raise AssertionError(w)


def construct(q, k):
    # Use external vertices -1,-2 as formal requests on the root cut.
    e = 0
    branches = [tuple(range(i, i+5)) for i in range(1, 5*q+1, 5)]
    edges = set()
    for branch in branches:
        edges.add((e, branch[0]))
        edges.update((branch[i], branch[j]) for i, j in EDGES)
    edges.update({(-2,-1), (-1,0)})
    edges.update((v,u) for u,v in list(edges))
    occupied = set(range(5*q+1))
    word = []

    def jump(u, v, w):
        assert (u,v) in edges and (v,w) in edges and u != w
        for t in (u,v):
            if t >= 0:
                occupied.remove(t)
        if w >= 0:
            assert w not in occupied
            occupied.add(w)
        if min(u,v,w) < 0:
            word.append("F" if u == -2 else "S" if u == -1 else "R")

    def donor(B):
        x, y, a, b, c = B
        jump(a,y,x)
        jump(c,b,a)

    def fill(B):
        x, y, a, b, _ = B
        jump(b,a,y)
        jump(x,y,a)

    def transfer(B, D):
        jump(D[0], e, B[0])
        donor(D)

    def group(triple):
        B = branches.pop()
        x, y, a, b, _ = B
        jump(y,x,e)
        transfer(B,branches.pop())
        if triple:
            jump(b,a,y)
            jump(y,x,e)
            transfer(B,branches.pop())
        else:
            fill(B)

    j = q-k
    if q == 2:
        occupied.remove(branches[0][0])
        jump(-1,e,branches[0][0])
    elif j <= 0:
        B = branches.pop()
        occupied.remove(B[1])
        fill(B)
        jump(-1,e,B[0])
    else:
        donors = k-1
        def receive(B):
            nonlocal donors
            if donors:
                donors -= 1
                transfer(B,branches.pop())
            else:
                jump(-1,e,B[0])

        B = branches.pop()
        occupied.remove(B[1])
        fill(B)
        receive(B)
        if k == 2*j + 3:
            jump(-2,-1,e)
            D = branches.pop()
            jump(D[0],e,-1)
            donor(D)
            donors -= 1
        for _ in range(j):
            B = branches.pop()
            jump(B[1],B[0],e)
            receive(B)
            fill(B)
            jump(-2,-1,e)
            receive(B)
    if len(branches) % 2:
        group(True)
    while branches:
        group(False)
    assert e not in occupied and len(occupied) >= 3*q-k+1
    assert not any(u in occupied and v in occupied for u, v in edges)
    w = "".join(word)
    for sigma in (0, 1):
        expected = ZERO
        if j > 0:
            expected = sub((max(0,2*j-k+2),j), saving(1-sigma))
            if k == 2*j+3:
                expected = add(expected, divide(ONE,1))
        assert limit(w,sigma if j > 0 else 1) == expected, (q,k,w,sigma,expected)
    return w


if __name__ == "__main__":
    for hole in range(-1,5):
        local(hole)
    words = [construct(q,k) for k in range(3,41) for q in range(1,61)]
    print("replays",len(words),"FR",sum("FR" in w for w in words))
