"""Classify fixed and marked reserves without prescribing an entry edge."""

from collections import Counter
from itertools import combinations

from check_inner import options
from check_mark_seven import ALL, P, connected
from check_seven import bits, perfect, play_from, six, subsets
from check_two_contacts import boards as five


def boards(size):
    if size == 5:
        # Use the same entry bit P in both sizes.
        def move(mask):
            return (mask & 15) | (P if mask & 16 else 0)

        for g in five():
            yield {move(v): move(m) for v, m in g.items()}
        return
    assert size == 7
    for g in six():
        for links in range(P):
            h = {v: m | (P if links & v else 0) for v, m in g.items()}
            h[P] = links
            if all(perfect(h, ALL ^ v) for v in h):
                if not all(m.bit_count() == 6 for m in h.values()):
                    yield h


def counts(g):
    full = sum(g)
    play = play_from(g)
    # 0 = neither, 1 = internal mark, 2 = leaf mark, 3 = two fixed pegs.
    answer = {m: 0 for m in subsets(full) if m & P and m.bit_count() <= 4}
    for u in subsets(full):
        if u in (P, full) or not u & P or not connected(g, u):
            continue
        bad = [x for x in subsets(u) if play(full ^ x) < 2]
        for size in range(1, min(4, u.bit_count()) + 1):
            for extra in combinations(bits(u ^ P), size - 1):
                c = P | sum(extra)
                if answer[c] == 3:
                    continue
                for v in bits(u ^ P):
                    # Any tree edge suffices for the fixed two-peg rule.
                    if any(not any(x & (v | w) for x in bad) for w in bits(g[v] & u)):
                        answer[c] = 3
                        break
                    parents, leaf = options(g, u, v, c)
                    if any(not any(x & w and not x & v for x in bad)
                           for w in bits(parents)):
                        answer[c] = max(answer[c], 2 if leaf else 1)
    play.cache_clear()
    return Counter((c.bit_count(), k) for c, k in answer.items())


def main():
    assert __debug__
    for size, total in ((5, 232), (7, 4109)):
        tally = Counter()
        n = 0
        for g in boards(size):
            tally.update(counts(g))
            n += 1
        assert n == total
        for k in range(1, 5):
            print(size, k, *(tally[k, i] for i in (3, 2, 1, 0)))
        if size == 7:
            assert all(tally[k, 0] == 0 for k in range(1, 5))
            assert tally[1, 3] == n and tally[2, 3] == 6 * n


if __name__ == "__main__":
    main()
