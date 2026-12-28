"""Replay the initial U and all jumps. Check local move types, without a state search."""
from itertools import permutations


def board(h):
    adj = [set() for _ in range(4*h)]

    def add(i, j):
        adj[i].add(j)
        adj[j].add(i)

    for j in range(h):
        a, b, d, c = range(4*j, 4*j+4)
        for x, y in ((a, b), (b, d), (d, c), (c, a)):
            add(x, y)
        if j:
            add(b-4, b)
    return adj


def jumps(h):
    for j in range(h):
        a, b, d, c = range(4*j, 4*j+4)
        yield c, a, b
        yield d if j in (0, h-1) else b+4, b, a


def check_types(adj, independent, contacts):
    """Check the inequalities for the two counts and their equality cases."""
    count = 0
    for y, row in enumerate(adj):
        for x, z in permutations(row, 2):
            count += 1
            di = (z in independent) - (x in independent) - (y in independent)
            db = (z in contacts) - (x in contacts) - (y in contacts)
            assert di in (-1, 0, 1)
            if di == 1:
                assert db == -2 and x in contacts and y in contacts
            elif di == -1:
                assert db <= 1
                if db == 1:
                    assert x % 4 == 3 and y in independent and z in contacts
                    assert x//4 == y//4 == z//4
            else:
                assert db <= 0
                if db == 0:
                    assert x in independent and y % 4 == 3 and z in independent
    return count


def replay(h):
    assert h >= 3
    adj = board(h)
    independent = set(range(0, 4*h, 2))
    contacts = set(range(1, 4*h, 4))
    types = check_types(adj, independent, contacts)
    pegs = set(range(4*h))
    assert 5 in adj[1] and {1, 5} <= pegs
    pegs.difference_update((1, 5))
    cost = 1
    for x, y, z in jumps(h):
        assert x != z and x in adj[y] and z in adj[y]
        assert x in pegs and y in pegs and z not in pegs
        pegs.difference_update((x, y))
        pegs.add(z)
        cost += 1
    assert pegs == independent - {2, 4*h-2}
    assert all(not (adj[x] & pegs) for x in pegs)
    assert cost == 2*h+1
    return cost, len(pegs), sorted(independent-pegs), types


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    print("U, then ordinary jumps", *replay(6))
    for h in range(3, 33):
        replay(h)
    print("verified chains 3 through 32")
