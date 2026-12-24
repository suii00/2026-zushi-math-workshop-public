"""Enumerate trees of diameter four and solve from every single hole."""
from collections import Counter
from functools import cache
from fractions import Fraction


def trees(n):
    # Partition n-1 into branch sizes. A branch of size 1 is a leaf of the centre.
    def parts(left, lower):
        if not left:
            yield ()
        for x in range(lower, left + 1):
            for tail in parts(left - x, x):
                yield (x - 1, *tail)

    for arms in parts(n - 1, 1):
        if sum(x > 0 for x in arms) >= 2:
            yield arms


def solve(arms):
    full = tuple((a, 1, a) for a in arms)

    @cache
    def play(m, state):
        def moves():
            for i, (a, c, p) in enumerate(state):
                if not c:
                    continue
                rest = state[:i] + state[i + 1:]

                def branch(q):
                    return tuple(sorted((*rest, (a, 0, q))))

                if m and p < a:                   # centre, arm, leaf
                    yield play(0, branch(p + 1))
                if not m and p:                   # leaf, arm, centre
                    yield play(1, branch(p - 1))
                if p and p < a:                   # leaf, arm, another leaf
                    yield play(m, branch(p))
                if m:                             # arm, centre, another arm
                    for j, (b, d, q) in enumerate(rest):
                        if not d:
                            after = (*rest[:j], *rest[j + 1:], (a, 0, p), (b, 1, q))
                            yield play(0, tuple(sorted(after)))

        pegs = m + sum(c + p for a, c, p in state)
        return max(moves(), default=pegs)

    best = play(0, full)
    for i, (a, _, _) in enumerate(full):
        rest = full[:i] + full[i + 1:]
        best = max(best, play(1, tuple(sorted((*rest, (a, 0, a))))))
        if a:
            best = max(best, play(1, tuple(sorted((*rest, (a, 1, a - 1))))))
    play.cache_clear()
    return best


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    counts = Counter()
    minima = {}
    for n in range(5, 19):
        for arms in trees(n):
            z, w = arms.count(0), arms.count(1)
            k = len(arms) - z
            alpha = sum(arms) + max(1, z)
            loss = (k // 3 if not z and not w else max(0, (k + 1 - 2*w) // 3))
            best = solve(arms)
            assert best == alpha - int(not z) - loss
            assert 6*best >= 5*alpha - 5
            minima[alpha] = min(best, minima.get(alpha, best))
            equal = 6*best == 5*alpha - 5
            assert equal == (arms == (2,)*k and k % 3 == 0)
            ratio = Fraction(best, alpha)
            if arms == (1, 1):
                assert ratio == Fraction(2, 3)
            else:
                assert ratio >= Fraction(5, 7)
                assert (ratio == Fraction(5, 7)) == (arms == (2, 2, 2))
            counts["trees"] += 1
            counts["equal"] += equal
            counts["below"] += 6*best < 5*alpha
    for alpha in range(3, 13):
        assert minima[alpha] == alpha - 1 - (alpha - 1) // 6
    print(dict(counts))


if __name__ == "__main__":
    main()
