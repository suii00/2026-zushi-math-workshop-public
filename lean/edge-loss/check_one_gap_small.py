"""Check the strong one-gap conclusion without using transition tables."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations


def bits(s):
    while s:
        b = s & -s
        yield b
        s ^= b


def verify(n, edges, count):
    full = (1 << n)-1
    adj = {b: 0 for b in bits(full)}
    for i, j in edges:
        adj[1 << i] |= 1 << j
        adj[1 << j] |= 1 << i

    def connected(s):
        seen = s & -s
        while True:
            t = seen
            for b in bits(seen):
                seen |= adj[b] & s
            if t == seen:
                return seen == s

    if not connected(full):
        return
    count['connected'] += 1

    @cache
    def match(s):
        if not s:
            return 0
        b = s & -s
        return max([match(s-b)] + [1+match(s-b-c) for c in bits(s & adj[b])])

    @cache
    def rank(x, h):
        if not x or not h:
            return 0
        b = x & -x
        return max([rank(x-b, h)] + [1+rank(x-b, h-c) for c in bits(h & adj[b])])

    def independent(s):
        return all(not (s & adj[b]) for b in bits(s))

    all_sets = [s for s in range(1, full+1) if independent(s)]
    alpha = max(map(int.bit_count, all_sets))
    best = [s for s in all_sets if s.bit_count() == alpha]
    if n-alpha-match(full) != 1:
        return
    count['one gap'] += 1
    if len(best) == 1:
        count['unique target'] += 1
    jumps = [(a | b, c) for b in bits(full) for a, c in permutations(bits(adj[b]), 2)]
    states = [full ^ h for h in bits(full)]
    seen = set(states)
    for p in states:
        for take, put in jumps:
            z = p ^ take ^ put
            if p & take == take and not (p & put) and z not in seen:
                seen.add(z)
                states.append(z)
    opt = {i: max((p & i).bit_count() - 2*(p & ~i).bit_count()
                  + 2*rank(p & ~i, i & ~p) for p in states) for i in best}
    covered = set()
    for u, v in edges:
        x, y = 1 << u, 1 << v
        h = full ^ x ^ y
        allowed = [i for i in best if not (i & (x | y)) and rank(h ^ i, i) == n-2-alpha]
        if not allowed:
            continue
        covered.update(allowed)
        count['pairs'] += 1
        if not connected(h):
            count['disconnected'] += 1
        choices = 0
        for i in allowed:
            single = [b for b in bits(h ^ i) if (adj[b] & i).bit_count() == 1]
            if not independent(sum(single)):
                continue
            choices += 1
            count['checks'] += 1
            if adj[x] & adj[y] & i:
                count['common'] += 1
            targets = [i]
            for b in single:
                targets += [t ^ b ^ (adj[b] & i) for t in targets]
            if any(t not in allowed for t in targets):
                raise ValueError(('exchange', edges, i, x, y))
            if 2*max(opt[t] for t in targets) < alpha:
                raise ValueError(('bound', edges, i, x, y))
            if 2*opt[i] < alpha:
                count['needed exchange'] += 1
        if not choices:
            raise ValueError(('no admissible choice', edges, x, y))
    if covered != set(best):
        raise ValueError(('decomposition', edges, best))


def main():
    count = Counter()
    for n in range(2, 7):
        pairs = list(combinations(range(n), 2))
        for k in range(n-1, len(pairs)+1):
            for edges in combinations(pairs, k):
                verify(n, edges, count)
    print(dict(count))


if __name__ == '__main__':
    main()
