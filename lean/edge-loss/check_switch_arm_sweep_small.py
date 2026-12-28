"""Small-board checks for SwitchArmSweep.md, without boundary tables."""
from functools import cache
from itertools import combinations
from check_odd_arm_sweep_small import bits


def run(l, r, marked_right, fork, shorten=False):
    k = 2*(l+r)
    path = list(range(12, 12+k))
    n = 13+k
    z = n-1
    edges = {e for i in (0, 4, 8) for e in combinations(range(i, i+4), 2)}
    edges |= set(zip(path, path[1:]))
    edges |= {(0, path[0]), (4, path[-1]), (4 if fork else 5, 8)}
    edges.add((path[2*l-1+marked_right], z))
    if shorten:
        assert marked_right and r == 1 and not fork
        edges -= {(5, 6), (5, 7)}
        edges.add((5, z))
    near = {1 << i: 0 for i in range(n)}
    for i, j in edges:
        near[1 << i] |= 1 << j
        near[1 << j] |= 1 << i
    g = (1 << n)-1

    def mask(vertices):
        return sum(1 << i for i in vertices)

    def independent(s):
        return not any(near[i] & s for i in bits(s))

    def connected(s):
        reached = todo = s & -s
        while todo:
            p = todo & -todo
            more = near[p] & s & ~reached
            todo = (todo-p) | more
            reached |= more
        return reached == s

    @cache
    def sizes(s):
        if not s:
            return 0, 0
        p = s & -s
        a, b = sizes(s-p)
        a = max(a, 1+sizes((s-p) & ~near[p])[0])
        for q in bits(s & near[p]):
            b = max(b, 1+sizes(s-p-q)[1])
        return a, b

    a, b = sizes(g)
    assert n-a-b == 3
    d = mask([0, 1, 4, 5, 8, 9])
    pat = "AB"*l + "BA"*r
    target = mask([2, 6, 10, z] + [i for i, h in zip(path, pat) if h == "A"])
    assert independent(target) and target.bit_count() == a
    special = sum(i for i in bits(g ^ d ^ target) if (near[i] & target).bit_count() == 1)
    assert independent(special)
    assert sizes(g-d) == (a, n-6-a)
    assert sizes(g ^ d ^ mask(path))[1]+k//2 == n-6-a
    assert connected(d | mask(path))

    if shorten:
        # The unmatched neighbour z can replace y in a new pair.
        change = mask([0, 1, path[-2], z, 8, 9])
        assert sizes(change)[1] == 3
        assert sizes(g-change) == (a, n-6-a)
        assert connected(change | mask(path[:-2] + [5]))
        print("shorter", k, k-1, flush=True)
        return

    possible = {mask(set().union(*m)) for m in combinations(edges, 3)}
    valid = 0
    for m in possible:
        if m.bit_count() != 6 or sizes(g-m) != (a, n-6-a):
            continue
        valid += 1
        assert not any(connected(m | sum(t)) for t in combinations(bits(g-m), k-1))

    moves = [(i+j, q) for j in near for i in bits(near[j]) for q in bits(near[j]-i)]

    @cache
    def win(s):
        if s.bit_count() == a:
            return independent(s)
        return any(win(s-p+q) for p, q in moves if s & (p+q) == p)

    assert any(win(g-i) for i in near)
    print(pat, "right" if marked_right else "left", "fork" if fork else "path",
          n, a, b, valid, a, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    for args in [(1, 2, True, False), (2, 1, True, True),
                 (2, 2, True, False), (2, 2, False, True)]:
        run(*args)
    run(2, 1, True, False, shorten=True)
