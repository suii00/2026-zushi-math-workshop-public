"""StemLimit.md: raw moves on the whole graph and a separate word test."""
from collections import Counter, deque
from functools import cache
from itertools import chain, permutations, product

from check_fork_witness import penalties
from check_greedy_stem import greedy
from check_rank_four_all_small import examples
from check_rank_three_small import graphs


def direct(n, edges, root):
    adj = [[] for _ in range(n)]
    for i, j in edges:
        adj[i].append(j)
        adj[j].append(i)
    full = (1 << n) - 1
    bit = 1 << root
    pairs = [(1 << i) | (1 << j) for i, j in edges]
    triples = [((1 << i) | (1 << j), 1 << k)
               for j in range(n) for i, k in permutations(adj[j], 2)]

    def jumps(s):
        for two, end in triples:
            if s & (two | end) == two:
                yield s ^ two ^ end

    @cache
    def keep(s):
        return max((keep(t) for t in jumps(s)), default=s.bit_count())

    # Cost of opening with D, then playing without any root operation.
    simple = n - keep(full ^ bit)
    best = {full: 0}
    todo = deque([(full, 0)])
    while todo:
        s, k = todo.popleft()
        if best[s] != k:
            continue
        if not any(s & p == p for p in pairs):
            return simple, k
        if not s & bit and best.get(s | bit, n+1) > k:
            best[s | bit] = k
            todo.appendleft((s | bit, k))
        opt = list(jumps(s))
        if s & bit:
            opt.append(s ^ bit)
            opt.extend(s ^ bit ^ (1 << i) for i in adj[root])
        for t in opt:
            if best.get(t, n+1) > k+1:
                best[t] = k+1
                todo.append((t, k+1))
    raise AssertionError


def verify(b, edges, root, stats):
    q1 = penalties(b, edges, root)[1][0]
    e = edges.copy()
    v = root
    t0, m = direct(b, e, v)
    prev = t0
    q0 = m
    reduced = [m]
    simple = [t0]
    for k in range(1, 11):
        e.append((v, b+k-1))
        v = b+k-1
        t, h = direct(b+k, e, v)
        r, odd = divmod(k, 2)
        q = q1 if odd else q0
        cost = h-r
        assert q <= cost <= min(prev, t)-r <= t0
        if (cost < q+r and (odd or k >= 8)) or cost == t0:
            assert h == min(prev, t)
        if k >= 2:
            assert t-r <= simple[k-2]
            assert cost >= reduced[k-2]
            if cost > reduced[k-2]:
                stats["increase", k-2] += 1
        if h < min(prev, t):
            stats["extra", k] += 1
        reduced.append(cost)
        simple.append(t-r)
        prev = t
    for k in range(1, 9):
        q = q1 if k % 2 else q0
        if (k % 2 or k >= 8) and reduced[k] < q+k//2:
            assert len(set(reduced[k::2])) == 1
    stats["roots", b] += 1


@cache
def finish(n, s, occupied):
    if n == 1:
        return int(occupied and s)
    result = []
    b = s & 1
    if not (occupied and b):
        result.append(finish(n-1, s >> 1, b))
    if not (occupied and not b):
        t, k = greedy(n-1, s >> 1, "L" if b else "U")
        result.append(1 + k + finish(n-1, t, 1-b))
    return min(result)


def tail(n, w, occupied):
    # Cost on the stem, excluding all crossings of the bridge.
    s, cost = (1 << n)-1, 0
    for letter in w:
        s, k = greedy(n, s, dict(D="L", U="C", C="U", L="D")[letter])
        cost += k
    return cost - n//2 - int(n % 2 and w[0] == "U") + finish(n, s, occupied)


def check_words():
    counts = Counter()
    total = 0
    for size in range(1, 7):
        for a, rest, occupied in product("DU", product("DCUL", repeat=size-1), range(2)):
            w = a + "".join(rest)
            vals = [tail(i, w, occupied) for i in range(2, 19)]
            total += 1
            for n in range(2, 17):
                assert 0 <= vals[n-2] <= vals[n]
                if vals[n-2] < n//2 and vals[n-2] < vals[n]:
                    counts[n] += 1
                    assert n in (2, 4, 6) or (n % 2 == 0 and w[0] == 'U' and 'C' in w and vals[n-2]+1 == n//2)
            if w == "DD":
                assert vals == [i//2 for i in range(2, 19)]
    print("word and end pairs", total, "short exceptions", sorted(counts.items()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    check_words()
    counts = Counter()
    for n, edges in chain(graphs(6), examples(6)):
        for x in range(n):
            verify(n, edges, x, counts)
    print(sorted(counts.items()))
    e = [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (4, 5)]
    v = 3
    values = []
    for length in range(7):
        a, h = direct(6+length, e, v)
        values.append((a, h-length//2))
        e.append((v, 6 + length))
        v = 6 + length
    print("triangle with stem", values)
