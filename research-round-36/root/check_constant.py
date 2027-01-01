"""Constant.md の末尾の表と二種類の盤での着手を検査する。"""

from itertools import product

from check_hub import graph, shortest


def tails():
    cases = set()
    count = 0
    for r, h, f, e in product(range(4), range(3), range(4), range(8)):
        if 2*r+3*h+2*f+e > 7:
            continue
        count += 1
        entry = r, h, f, e
        cost = 0
        spare = False
        while f and h+f+e >= 2:
            f -= 1
            if h:
                h -= 1
            elif f:
                f -= 1
            else:
                e -= 1
            cost += 2
            spare = True
        if h == 2 or (h and e):
            cost += 3
        elif h or f:
            assert e == 0
            cost += 1+int(spare)
        if cost > sum(entry[1:]):
            cases.add(entry)
    assert cases == {(0, 1, 0, 1), (0, 2, 0, 0), (0, 0, 3, 0),
                     (0, 1, 2, 0), (1, 1, 0, 1)}
    print("tails", count, sorted(cases))


def replay(t, lengths):
    # 0 is the centre, 1 the root, 2 its only neighbour.
    z, p, a = 0, 1, 2
    k = 1+len(lengths)
    arms = list(range(3, k+2))
    n = k+2+sum(lengths)
    assert n == 9*t+13
    edges = [(p, a), (z, a)]
    support = {}
    pos = k+2
    for i, length in zip(arms, lengths, strict=True):
        edges.append((z, i))
        support[i] = list(range(pos, pos+length))
        edges.extend((i, v) for v in support[i])
        pos += length
    assert pos == n
    cases = 0
    for mask in range(1 << (n-3)) if t == 0 else [0, (1 << (n-3))-1] + [
            1 << i for i in range(n-3)]:
        g = graph(n, edges+[(a, j) for j in range(3, n) if mask >> (j-3) & 1])
        pegs = set(range(n))-{p, a}  # U
        cost = 1

        def jump(i, j, hole):
            nonlocal cost
            assert i != hole and i in g[j] and hole in g[j]
            assert i in pegs and j in pegs and hole not in pegs
            pegs.remove(i)
            pegs.remove(j)
            pegs.add(hole)
            cost += 1

        active = [i for i in arms if support[i]]
        match = [(i, v) for i in active for v in support[i] if i in g[a] or v in g[a]]
        if match:
            i, v = match[0]
            if i in g[a]:
                jump(v, i, a)
            else:
                jump(i, v, a)
            jump(z, a, p)
            active.remove(i)
        else:
            b = arms[-1]
            jump(b, z, a)
            if b in active:
                active.remove(b)

        if lengths[0] == 1:
            assert len(active) == 4
            while active:
                i, j = active.pop(), active.pop()
                jump(support[i][0], i, z)
                jump(j, z, i)
        else:
            while len(active) >= 3:
                i, j, c = active.pop(), active.pop(), active.pop()
                v = support[i][0]
                jump(v, i, z)
                jump(j, z, i)
                jump(support[c][0], c, z)
                jump(z, i, v)
            if active:
                assert len(active) == 2
                i, j = active
                v, w = support[i]
                jump(v, i, z)
                jump(j, z, i)
                jump(w, i, v)
        assert all(not g[i] & pegs for i in pegs)
        assert cost-k <= t+1
        cases += 1
    return cases


def main():
    if not __debug__:
        raise SystemExit("assertions required")
    tails()
    total = replay(0, [1]*5)
    for t in range(3):
        total += replay(t, [2]*(3*t+3)+[0])
    print("replays", total)
    # C4 with a leaf at vertex 1, rooted at the leaf.
    g = graph(5, [(0, 1), (1, 2), (2, 3), (3, 0), (1, 4)])
    assert all(not g[i]-g[0] for i in range(5) if i not in g[0])
    assert len(g[0]) == 2 and 1 in g[0] and 3 in g[2]  # disjoint edges
    assert shortest(g, 4, None) == 3
    print("sharp", 9*(3-2)-5)


if __name__ == "__main__":
    main()
