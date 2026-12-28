"""Check the two opening formulas against exact local linear programs."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations

from arm_prices import Arm, dual, primal
from check_cut_residual import graphs
from check_strict_third import components, fixed


def inspect(n, edges, ports, totals):
    arm = Arm(n, edges, ports)
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    full = set(range(n))
    X = max(fixed(adj, full, ports))
    # No operation on other ports is needed in the component strategy.
    cut = {}
    for x in ports:
        sets = list(components(adj, full-{x}))
        r = sum(len(s) > 1 for s in sets)
        if r:
            v = sum(max(fixed(adj, s, adj[x] & s)) if len(s) > 1 else 1
                    for s in sets)
            cut[r] = max(cut.get(r, 0), v)

    # Start full and allow O anywhere between the letters U(CU)^(r-1).
    @cache
    def close(s):
        reached = {s}
        for t, _, _, step in arm.moves(s):
            if step[0] == 'O':
                reached.update(close(t))
        return frozenset(reached)

    def advance(states, tag):
        return {v for s in states for t, _, _, step in arm.moves(s)
                if step[0] == tag for v in close(t)}

    live = {arm.full}
    score = {}
    for r in range(1, n):
        live = advance(live, 'U')
        ends = [s.bit_count() for s in live if arm.stable(s)]
        if ends:
            score[r] = max(ends)
        live = advance(live, 'C')
        if not live:
            break
    assert all(score[r] >= v for r, v in cut.items())
    assert 1 in score

    def best(items):
        return max(Q((u-1)*X+y, u) for r, y in items for u in (r, r+2))

    answer = best(score.items())
    chosen = [(n-X, n-X-1, n-X+1)]
    chosen += [(n-y, n-y+r-1, n-y-r-1) for r, y in score.items()]
    assert n-primal(chosen)[0] == answer
    all_rows = tuple(sorted(arm.frontier()))
    loss, p, q = exact(all_rows)
    assert n-loss >= answer
    for r, y in score.items():
        assert p+q <= (r+1)*(n-loss)-r*X-y
    totals['tested'] += 1
    totals['exact'] += answer == n-loss
    totals['need more than one U'] += best([(1, score[1])]) < answer
    totals['more than the two openings'] += n-loss > answer
    if n == 4 and edges == [(0, 1), (1, 2), (2, 3)] and ports == (0,):
        assert answer == Q(5, 3) and n-loss == Q(7, 4)
    return X, score, answer, n-loss


@cache
def exact(rows):
    loss, p, q = dual(rows)
    assert loss == primal(rows)[0]
    return loss, p, q


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    stats = Counter()
    for size, links in graphs(6):
        for count in range(1, size+1):
            for ports in combinations(range(size), count):
                inspect(size, links, ports, stats)
    print(dict(stats))
    tests = 0
    for k in range(1, 5):
        for marked in range(k+1):
            for leaves in range(3):
                if marked+leaves == 0:
                    continue
                links = [(0, 1+2*i) for i in range(k)]
                links += [(1+2*i, 2+2*i) for i in range(k)]
                links += [(0, 2+2*i) for i in range(marked)]
                links += [(0, 1+2*k+i) for i in range(leaves)]
                x, y, lo, hi = inspect(2*k+leaves+1, links, (0,), Counter())
                assert hi == lo == k+leaves
                if k % 2:
                    assert y[1] == hi
                else:
                    assert y[2] == x == hi
                    if marked+leaves >= 2:
                        assert y[1] < hi
                tests += 1
    print('matching cases', tests)
    for links in [[(0, 1), (0, 2)], [(0, 1), (1, 2), (2, 3)],
                  [(0, 1), (1, 2), (0, 3), (3, 4)]]:
        print(inspect(1+len(links), links, (0,), Counter()))
