"""Open.md. Direct backwards firing versus a static partition of the occurrences."""
from functools import cache
from itertools import combinations_with_replacement, permutations, product

def plus(a, b):
    return tuple(x+y for x, y in zip(a, b))

def minus(a, b):
    return tuple(x-y for x, y in zip(a, b))

def inside(x, b):
    return all(0 <= s <= h for s, h in zip(x, b))

def possible(b, s, t, word):
    # Original rules, working backwards from the prescribed endpoint.
    @cache
    def back(y, ids):
        if not ids:
            return y == s
        for j, i in enumerate(ids):
            x = minus(y, word[i])
            if inside(x, b) and back(x, ids[:j]+ids[j+1:]):
                return True
        return False
    return back(t, tuple(range(len(word))))

def paths(word, demand):
    # No incidence in the discarded part may lie outside
    # the predecessors of its external demands.
    used = {i for w in word for i, x in enumerate(w) if x}
    marked = {i for i, d in enumerate(demand) if d > 0}
    for _ in range(len(used)):
        for w in word:
            if w.index(1) in marked:
                marked.update(i for i, x in enumerate(w) if x < 0)
    return used <= marked

def components(moves):
    parts = []
    for w in moves:
        c = {i for i, v in enumerate(w) if v}
        keep = []
        for a in parts:
            if a & c:
                c |= a
            else:
                keep.append(a)
        parts = keep+[c]
    return parts

def core(b, s, t, word):
    moves = [w for w in word if sum(w) == 0 and any(w)]
    loss = [w for w in word if sum(w) < 0]
    assert len(loss) <= sum(max(x-y, 0) for x, y in zip(s, t))
    pieces = components(moves)
    for order in set(permutations(loss)):
        for slots in product(range(1+len(loss)), repeat=len(moves)):
            # Only the total displacement of each interval is used.
            inc = [(0,)*len(b)]*(1+len(loss))
            for w, j in zip(moves, slots):
                inc[j] = plus(inc[j], w)
            x = s
            snapshots = [x]
            for d, r in zip(inc, order+((0,)*len(b),)):
                y = plus(x, d)
                x = plus(y, r)
                if not inside(y, b) or not inside(x, b):
                    break
                snapshots.extend((y, x))
            else:
                assert x == t
                if all(any(0 < sum(p[i] for i in c) < sum(b[i] for i in c)
                           for p in snapshots) for c in pieces):
                    return True
    return False

@cache
def variants(w):
    # None discards the output. All removals retain their labels.
    opts = [None] if 1 in w else []
    for v in product(*(range(x, 1) if x < 0 else [x] for x in w)):
        if 1 not in v or min(v) < 0:
            opts.append(v)
    return opts

def certificate(b, s, t, word):
    for choice in product(*map(variants, word)):
        kept = [v for v in choice if v is not None]
        gone = [w for w, v in zip(word, choice) if v is None]
        u = s
        for r in kept:
            u = plus(u, r)
        if not inside(u, t):
            continue
        if any(d and any(v[i] < 0 for v in kept) for i, d in enumerate(minus(t, u))):
            continue
        demand = minus(t, u)
        for w, v in zip(word, choice):
            if v is not None:
                demand = plus(demand, minus(v, w))
        if paths(gone, demand) and core(b, s, u, kept):
            return True
    return False

def ordered_end(b, s, t, word):
    # Nondecreasing endpoints. Test every nonempty closed set directly.
    active = {i for w in word for i, x in enumerate(w) if x}
    for r in range(1, 1+len(active)):
        for group in combinations_with_replacement(sorted(active), r):
            if len(set(group)) != r:
                continue
            if all(not any(w[i] < 0 for i in group) or any(w[i] > 0 for i in group)
                   for w in word):
                if not (sum(s[i] for i in group) < sum(b[i] for i in group)
                        and sum(t[i] for i in group) > 0):
                    return False
    return True

def test(b, m):
    steps = [w for w in product(*(range(-h, 2) for h in b)) if any(w) and w.count(1) <= 1]
    states = list(product(*(range(h+1) for h in b)))
    total = solved = ordered = 0
    for r in range(1, m+1):
        for word in combinations_with_replacement(steps, r):
            d = tuple(map(sum, zip(*word)))
            for s in states:
                t = plus(s, d)
                if not inside(t, b):
                    continue
                answer = possible(b, s, t, word)
                assert answer == certificate(b, s, t, word), (b, s, t, word)
                if min(d) >= 0:
                    assert answer == ordered_end(b, s, t, word)
                    ordered += 1
                total += 1
                solved += int(answer)
    print(b, m, total, solved, ordered, flush=True)

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions required")
    for capacity, length in [((1, 1, 1), 5), ((2, 3), 5), ((1, 2, 2), 4), ((1, 1, 1, 1), 3)]:
        test(capacity, length)
    example = ((-1, -1, 1, 0, 0), (-1, 0, -1, 1, 0), (1, 0, -1, 0, -1))
    for method in possible, certificate:
        assert not method((1,)*5, (1, 1, 1, 0, 1), (0, 0, 0, 1, 0), example)
