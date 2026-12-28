"""OneMore.md. Two wheel centres, opposite contacts, optional 4-cliques."""
from functools import cache
from itertools import combinations


def verify(m, tails, complete=False):
    adj = [0] * (10 + 2*m + 4*tails)

    def link(x, y):
        adj[x] |= 1 << y
        adj[y] |= 1 << x

    def cycle(a, b):
        for i in range(a, b):
            link(i, a if i+1 == b else i+1)

    def clique(a, b):
        for x, y in combinations(range(a, b), 2):
            link(x, y)

    for centre in (0, 5):
        cycle(centre + 1, centre + 5)
        for i in range(1, 5):
            link(centre, centre + i)
    (clique if complete else cycle)(10, 10+2*m)
    link(0, 10)
    link(5, 10+2*(m//2)+1 if m > 1 else 11)
    for a in range(10+2*m, len(adj), 4):
        clique(a, a+4)
        link(0, a)

    def options(points):
        while points:
            x = points & -points
            points -= x
            yield x.bit_length()-1, x

    @cache
    def matching(points):
        if not points:
            return 0
        i, x = next(options(points))
        return max([matching(points ^ x)] + [
            1 + matching(points ^ x ^ y) for _, y in options(points & adj[i])])

    @cache
    def goals(points):
        if not points:
            return (0,)
        i, x = next(options(points))
        alternatives = goals(points ^ x) + tuple(
            x | rest for rest in goals((points ^ x) & ~adj[i]))
        size = max(s.bit_count() for s in alternatives)
        return tuple(s for s in alternatives if s.bit_count() == size)

    n = len(adj)
    full = (1 << n)-1
    alpha = goals(full)[0].bit_count()
    p = max(matching(full ^ s) for s in goals(full))
    assert matching(full) == n // 2
    assert alpha == 4 + (1 if complete else m) + tails
    assert p == n // 2 - alpha + 1

    @cache
    def play(pegs):
        best = 0
        for b, mid in options(pegs):
            for _, start in options(adj[b] & pegs):
                for _, hole in options(adj[b] & ~pegs):
                    best = max(best, play(pegs ^ start ^ mid ^ hole))
                    if best == alpha:
                        return best
        return best or pegs.bit_count()

    values = [play(full ^ (1 << x)) for x in (0, 5)]
    assert 2*min(values) >= alpha
    print("clique" if complete else "cycle", 2*m, tails,
          n, alpha, p-1, p, values)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for count in (0, 1, 2):
        verify(1, count)
    for half in (2, 3, 4):
        verify(half, 0)
    for half in (2, 3):
        verify(half, 0, True)
