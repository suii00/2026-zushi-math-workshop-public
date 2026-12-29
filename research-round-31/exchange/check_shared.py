"""容量と許可集合を変え、実行順と許可費用を原規則から照合する。"""

from functools import cache
from itertools import combinations_with_replacement, permutations, product
from random import Random
from entries import feasible, schedule, blocks


def verify(cap, x, t, jobs):
    # 出現番号で区別。判定器と異なり、各時点の合法性だけで実行する。
    n = len(cap)
    remedy = blocks(cap, x, t, [(p, z, 1) for p, z in jobs])
    all_orders = set(permutations(i for i, (p, _) in enumerate(jobs) if p is None))
    ok = 0
    for f in range(1 << n):
        extra = {i for i in range(n) if f >> i & 1}
        actions = [(p, z, 1) for p, z in jobs]
        predicted = remedy is not None and all(s & extra for s in remedy)
        assert predicted == feasible(cap, x, t, actions, extra)

        def move(s, j):
            p, out = jobs[j]
            y = list(s)
            if p is not None:
                if not y[p]:
                    return None
                y[p] -= 1
            margin = 1
            for i, z in enumerate(out):
                y[i] += z
                if y[i] > cap[i]:
                    if i not in extra:
                        return None
                    margin -= y[i] - cap[i]
                    if margin < 0:
                        return None
            return tuple(y)

        for order in all_orders:
            @cache
            def solve(s, left, supplies):
                if not left:
                    return s == t
                for j in left:
                    source = jobs[j][0] is None
                    if source and supplies[0] != j:
                        continue
                    y = move(s, j)
                    if y is not None and solve(y, left-{j}, supplies[int(source):]):
                        return True
                return False

            assert predicted == solve(x, frozenset(range(len(jobs))), order), (x, t, jobs)
            seq = schedule(cap, x, t, actions, extra, order)
            assert predicted == (seq is not None)
            if predicted:
                assert sorted(seq) == list(range(len(jobs)))
                assert tuple(j for j in seq if jobs[j][0] is None) == order
                s = x
                for j in seq:
                    s = move(s, j)
                    assert s is not None
                assert s == t
                ok += 1
            solve.cache_clear()
    return (1 << n) * len(all_orders), ok


def cases(cap, limit):
    choices = list(product(*(range(c + 1) for c in cap)))
    labels = [(p, z) for p in [None, *range(len(cap))] for z in choices
              if (any(z) if p is None else not z[p])]
    for m in range(1, limit + 1):
        for w in combinations_with_replacement(labels, m):
            d = tuple(sum(z[i] - (p == i) for p, z in w) for i in range(len(cap)))
            for x in choices:
                y = tuple(a + b for a, b in zip(x, d))
                if all(0 <= a <= b for a, b in zip(y, cap)):
                    yield x, y, w


def sample(cap, size):
    # 収支を合わせて作る。正出力なしの補給を含めてもよい。
    rng = Random(132031)
    while size:
        m = rng.randint(3, 8)
        n = len(cap)
        p = [rng.randrange(n) for _ in range(m)]
        for j in rng.sample(range(m), rng.randrange(3)):
            p[j] = None
        x = tuple(rng.randint(0, b) for b in cap)
        t = tuple(rng.randint(0, b) if rng.randrange(2) else b for b in cap)
        a = [[0]*n for _ in range(m)]
        for v, b in enumerate(cap):
            out = t[v] - x[v] + p.count(v)
            if out < 0 or out > (m - p.count(v))*b:
                break
            for _ in range(out):
                j = rng.choice([i for i in range(m) if p[i] != v and a[i][v] < b])
                a[j][v] += 1
        else:
            yield x, t, tuple(zip(p, map(tuple, a)))
            size -= 1


def run(cap, seq):
    count = tested = good = 0
    for x, t, w in seq:
        a, b = verify(cap, x, t, w)
        count += 1
        tested += a
        good += b
    print(cap, count, tested, good, flush=True)


if __name__ == "__main__":
    for cap, bound in [((1, 2), 4), ((1, 1, 1), 3), ((2, 2, 1), 2)]:
        run(cap, cases(cap, bound))
    b = (1, 1, 2, 3)
    run(b, sample(b, 1000))
