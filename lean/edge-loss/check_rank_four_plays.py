"""Construct and replay legal plays on the two ends of the rank-four range."""
from itertools import permutations, combinations
from random import Random
from functools import cache

from check_rank_four_count import kernels, count, representatives


def lengths(bounds, total):
    """One allowed integer length per edge, pruned by the remaining sum."""
    if any(not vals for vals in bounds):
        return
    low, high = [0], [0]
    for vals in reversed(bounds):
        low.append(low[-1]+vals[0])
        high.append(high[-1]+vals[-1])
    h = []
    def visit(left):
        k = len(bounds)-len(h)
        if left < low[k] or left > high[k]:
            return
        if k == 0:
            yield tuple(h)
            return
        for a in bounds[len(h)]:
            if a+low[k-1] > left:
                break
            if a+high[k-1] >= left:
                h.append(a)
                yield from visit(left-a)
                h.pop()
    yield from visit(total)


def large(n, edges, group, words, order):
    """Choose the short edges and root first. Keep one representative."""
    from check_rank_four_size import cactus
    from operator import itemgetter

    m = len(edges)
    cap = 10+order % 5
    duplicates = [(i,j) for i,j in combinations(range(m), 2) if edges[i] == edges[j]]
    for bits in range(1 << m):
        if cactus(edges, bits):
            continue
        if n+sum(5 if bits >> j & 1 else cap for j in range(m))+cap+1 < order:
            continue
        # The edge permutation pulls coordinates back to their old positions.
        fixed = []
        for p, q in group:
            b = sum((bits >> q[j] & 1) << j for j in range(m))
            if b < bits:
                break
            if b == bits:
                fixed.append((p, q))
        else:
            for root in range(-n, m):
                # Negative codes denote kernel vertices (in increasing order).
                def image(p, q):
                    return p[root+n]-n if root < 0 else q[root]
                if any(image(p, q) < root for p,q in fixed):
                    continue
                permute = [(itemgetter(*q), root >= 0 and p[edges[root][0]] == edges[root][1])
                           for p,q in fixed if image(p,q) == root]
                for word in words:
                    bounds = []
                    for j in range(m):
                        short = bits >> j & 1
                        lo, hi = (0, 5) if short else (6, cap)
                        if root == j:
                            lo, hi = lo+1, 1+2*hi
                        bounds.append([a for a in range(lo, hi+1)
                                       if word is None or a % 2 == word >> j & 1])
                    for h in lengths(bounds, order-n):
                        if any(h[i] == h[j] == 0 for i, j in duplicates):
                            continue
                        swap = False
                        for get, reverse in permute:
                            moved = get(h)
                            if moved < h:
                                break
                            if moved == h and reverse:
                                swap = True
                        else:
                            if root < 0:
                                yield h, n+root
                                continue
                            for a in range(h[root]):
                                b = h[root]-1-a
                                if swap and a > b:
                                    continue
                                if max(a,b) <= cap and (max(a,b) <= 5) == (bits >> root & 1):
                                    yield h, n+sum(h[:root])+a


def make(n, edges, h):
    order = n+sum(h)
    adj = [set() for _ in range(order)]
    j = n
    for (a, b), k in zip(edges, h, strict=True):
        for v in (*range(j, j+k), b):
            assert a != v and v not in adj[a]
            adj[a].add(v)
            adj[v].add(a)
            a = v
        j += k
    assert j == order and sum(map(len, adj)) == 2*(order+3)
    return adj


def plan(adj):
    n = len(adj)
    full = (1 << n)-1
    nb = [sum(1 << v for v in row) for row in adj]
    moves = [(1 << a | 1 << b, 1 << c, (a, b, c)) for b in range(n)
             for a, c in permutations(sorted(adj[b]), 2)]
    moves.sort(key=lambda m: (len(adj[m[2][2]]), m[2]))

    @cache
    def alpha(mask):
        if not mask:
            return 0
        bit = mask & -mask
        other = mask ^ bit
        return max(alpha(other), 1+alpha(other & ~nb[bit.bit_length()-1]))

    target = n + n//5 - alpha(full)
    alpha.cache_clear()

    def play(root):
        # Try an initial U, then jumps only. A failed attempt proves nothing.
        @cache
        def find(mask):
            if mask.bit_count() < n-1-target:
                return None
            for start, land, jump in moves:
                if mask & start == start and not mask & land:
                    tail = find(mask ^ start ^ land)
                    if tail is not None:
                        return (jump,)+tail
            if all(not (mask >> i & 1) or not (row & mask) for i,row in enumerate(nb)):
                return ()
            return None
        if n >= 80:
            # At the upper end only use forward trials. There is no reason
            # to explore a long subtree to certify one affordable play.
            order = moves.copy()
            rng = Random(31+root)
            for trial in range(32):
                if trial:
                    rng.shuffle(order)
                for v in sorted(adj[root]):
                    path = [(root, v)]
                    s = full ^ (1 << root) ^ (1 << v)
                    while len(path) <= target:
                        for mask, bit, jump in order:
                            if s & mask == mask and not s & bit:
                                path.append(jump)
                                s ^= mask | bit
                                break
                        else:
                            return target, path
            return target, None
        for v in sorted(adj[root]):
            result = find(full ^ (1 << root) ^ (1 << v))
            if result is not None:
                find.cache_clear()
                return target, ((root, v),)+result
        find.cache_clear()
        return target, None

    return play


def verify(adj, root, target, path):
    pegs = set(range(len(adj)))
    assert 1 <= len(path) <= target
    a, b = path[0]
    assert a == root and b in adj[root]
    pegs.remove(a)
    pegs.remove(b)
    for a, b, c in path[1:]:
        assert a in adj[b] and c in adj[b] and c not in pegs
        pegs.remove(a)
        pegs.remove(b)
        pegs.add(c)
    assert all(not (adj[v] & pegs) for v in pegs)
    return target-len(path)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    covered = set()
    boards = jumps = 0
    for row, n, edges, group, words in kernels():
        covered.add(row)
        args = n, edges, group, words
        sizes = count(*args)
        for size in sorted(k for k in sizes if k <= 24 or k >= 80):
            generate = representatives if size <= 24 else large
            old = None
            tries = steps = tight = 0
            for h, root in generate(*args, order=size):
                if h != old:
                    adj = make(n, edges, h)
                    solve = plan(adj)
                    old = h
                tries += 1
                target, result = solve(root)
                assert result is not None, (row, h, root, target)
                tight += verify(adj, root, target, result) == 0
                steps += len(result)
            assert tries == sizes[size]
            print(row, size, tries, steps, tight, flush=True)
            boards += tries
            jumps += steps-tries
    assert covered == {9, 13, 14, 15, 17}
    print("boards", boards, "jumps", jumps)
