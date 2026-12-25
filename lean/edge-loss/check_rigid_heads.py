"""Tree/target counts by moments, and the two local plays of Rigidity2."""
from functools import cache
from math import comb


@cache
def weighted(size, u, v):
    # Sum (A+B)^u A^v over rooted trees, A excludes root, B includes it.
    return sum(comb(u, j) * moment(size, j+v, u-j) for j in range(u+1))


@cache
def moment(size, u, v):
    """Sum A^u B^v with ordered vertex positions but unordered child shapes."""
    if size == 1:
        return int(u == 0)
    # Product over child shapes of 1/(1-(A+B)^u A^v X^|child|).
    # Multiply X times its logarithmic derivative by the product itself.
    deriv = [0]*size
    for order in range(1, size):
        for copies in range(1, (size-1)//order+1):
            deriv[order*copies] += order*weighted(order, u*copies, v*copies)
    poly = [1]
    for degree in range(1, size):
        t = sum(deriv[j]*poly[degree-j] for j in range(1, degree+1))
        assert t % degree == 0
        poly.append(t//degree)
    return poly[-1]


def count():
    def total(size):
        return weighted(size, 1, 0)

    small = sum(map(total, range(1, 12)))
    large = sum(map(total, (12, 13, 14, 14)))
    print('small', small, 'large', large)
    assert small == 16816 and large == 830712
    for n, t, c in ((15, 87811, 1091986), (16, 147570, 1640762),
                    (17, 399466, 5318144)):
        shapes = moment(n, 0, 0)
        targets = total(n)
        if n >= 16:
            shapes -= moment(n-1, 0, 0)
            targets -= total(n-1) + moment(n-1, 1, 0)
        print('order', n, shapes, targets)
        assert (shapes, targets) == (t, c)
    parts = [1]+[0]*21
    for k in range(1, 12):
        for n in range(k, 22):
            parts[n] += parts[n-k]
    print('partitions', sum(parts[17:]))
    assert sum(parts[17:]) == 2333


def connect(*paths):
    return {tuple(sorted((a, b))) for path in paths for a, b in zip(path, path[1:])}


def heads(kind):
    if kind == 1:
        edges = connect([0, 1, 2, 3], [1, 4, 5, 6], [3, 7, 8, 9], [3, 10, 11, 12])
        initial = 1
        jumps = [(3, 2, 1), (0, 1, 2), (14, 13, 0), (5, 4, 1), (0, 1, 4),
                 (8, 7, 3), (10, 3, 7), (12, 11, 10)]
        final = {2, 4, 6, 7, 9, 10}
    else:
        edges = connect([0, 1, 2], [2, 3, 4, 5, 6, 7, 4], [2, 8, 9, 10, 11, 12, 9])
        initial = 4
        jumps = [(6, 5, 4), (3, 4, 5), (8, 2, 3), (0, 1, 2), (14, 13, 0),
                 (10, 9, 8), (2, 8, 9), (12, 9, 8)]
        final = {0, 3, 5, 7, 8, 11}
    sets = [set()]
    for i in range(13):
        neighbors = {b for a, b in edges if a == i} | {a for a, b in edges if b == i}
        sets += [s | {i} for s in sets if not s & neighbors]
    scores = (max(len(s) for s in sets if 0 not in s), max(map(len, sets)))
    assert scores == ((7, 8) if kind == 1 else (7, 7))
    edges |= connect([0, 13, 14])
    occupied = set(range(15)) - {initial}
    for a, b, c in jumps:
        assert len({a, b, c}) == 3 and connect([a, b, c]) <= edges
        assert {a, b} <= occupied and c not in occupied
        occupied -= {a, b}
        occupied.add(c)
    assert occupied == final and occupied in sets
    print('head', kind, 'maximum without/with root allowed', *scores,
          'terminal', *sorted(occupied))
    return scores, final


def path(kind, scores, final, r, blocked):
    # 13-point play just used F. Here the two nearest path sites are empty.
    present = set(range(3, r+1))
    pair = single = 0

    def fill(i):
        nonlocal pair, single
        if i in present:
            return
        if i == r:
            pair += 1
        elif i == r-1:
            fill(i+1)
            present.remove(i+1)
            single += 1
        else:
            fill(i+1)
            fill(i+2)
            assert {i+1, i+2} <= present
            present.difference_update({i+1, i+2})
        present.add(i)

    target = set(range(kind, r-blocked+1, 2))
    for i in sorted(target):
        fill(i)
    assert present == target
    assert 0 not in final or 1 not in present
    # Independent path optimum conditioned on the root and last-site ban.
    optimum = max(scores[0]+(r-blocked+1)//2, scores[1]+(r-blocked)//2)
    assert optimum - len(final) - len(present) == 1+(r+kind-blocked)%2
    a, b = 0, 1
    for _ in range(r+2):
        a, b = b, a+b
    assert 2*pair+single <= a+2-blocked and 3*pair+2*single <= b+3-blocked


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    count()
    for k in (1, 2):
        values, terminal = heads(k)
        for length in range(2, 31):
            for occupied_at_end in (0, 1):
                path(k, values, terminal, length, occupied_at_end)
    print('path tests', 2*29*2)
