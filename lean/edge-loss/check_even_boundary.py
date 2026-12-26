"""The two-branch bound for odd widths, using one fifty-vertex branch."""
from itertools import product

from check_even_squares import paths
from check_mixed_boundary import TREE, project


def arm_tables():
    out = {}
    for hole in (0, 1):
        starts = [4095 ^ (1 << j) for j in range(12)] if hole else [4095]
        for excess in range(-1, 4):
            limit = 7 + excess - hole
            table = {}
            for start in starts:
                for word, bit in paths(start, limit):
                    if word and word[0] in ("CL" if hole else "DU"):
                        table[word] = min(bit, table.get(word, 1))
            if excess < 0:
                assert not table
            out[hole, excess] = table
        print("arm hole", hole, "words", *(len(out[hole, i]) for i in range(4)))
    return out


def verify():
    tables = arm_tables()
    for source in (-2, -1, 0):
        count = states = 0
        found = set()
        for charges in product(range(4), repeat=4):
            if sum(charges) + int(source == -1) > 3:
                continue
            arms = [tables[i == source, c] for i, c in enumerate(charges)]
            rows, size = project(2, [(0, 1)], 1, source, arms, 3-sum(charges))
            states += size
            count += 1
            for w, bit, cost in rows:
                assert cost + sum(charges) == 3
                valid = TREE if source == -2 else {"C": 1}
                assert w in valid and bit >= valid[w]
                found.add((w, bit))
        if source == -2:
            assert ("D", 1) in found and ("UC", 1) in found
        else:
            assert found == {("C", 1)}
        print("source", source, "cases", count, "states", states, "pairs", len(found))


def replay():
    # Central x=0, v=1, then four disjoint copies of the 12-point arm.
    edges = {(0, 1)}
    pegs = set(range(50))
    pegs.remove(0)  # D at x
    paid = 1

    def jump(i, j, k):
        nonlocal paid
        assert (min(i, j), max(i, j)) in edges
        assert (min(j, k), max(j, k)) in edges
        assert i != k and i in pegs and j in pegs and k not in pegs
        pegs.difference_update((i, j))
        pegs.add(k)
        paid += 1

    def finish(c, d):
        # Child c had D. Child d had UC, with C immediately after U.
        jump(c+2, c+1, c)
        jump(c+4, c+3, c+2)
        jump(d+3, d+2, d+1)
        jump(d+4, d+1, d+2)

    def fill_v(a):
        b, c, d = a+1, a+2, a+7
        jump(b, a, 1)
        jump(d+1, d, b)
        jump(c, b, d)
        finish(c, d)

    a, e, f, g = range(2, 50, 12)
    for i in (a, e, f, g):
        edges.update(((1, i), (i, i+1)))
        for j in (i+2, i+7):
            edges.update(((i+1, j), (j, j+1), (j+1, j+2), (j+2, j+3),
                          (j+3, j+4), (j+1, j+4)))
    jump(a, 1, 0)
    jump(a+2, a+1, a)
    fill_v(e)
    jump(1, a, a+1)
    jump(a+7, a+1, a)
    for c in (a+2, a+7):
        jump(c+2, c+1, c)
        jump(c+4, c+3, c+2)
    fill_v(f)
    jump(g, 1, f)
    jump(g+2, g+1, g)
    jump(g+8, g+7, g+1)
    jump(g, g+1, g+7)
    finish(g+2, g+7)
    assert 0 in pegs and not any(i in pegs and j in pegs for i, j in edges)
    assert paid == 31 and len(pegs) == 19
    print("full D moves", paid, "pegs", len(pegs))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    verify()
    replay()
