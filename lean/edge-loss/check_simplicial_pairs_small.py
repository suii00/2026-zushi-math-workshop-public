"""Direct checks for SimplicialPairs.md without a branch recurrence."""

from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
from sys import stdin

from check_separated_spokes_small import bits

WORDS = ("", "S", "U", "SR", "UR", "SD", "UD", "URU", "SS", "URUR",
         "SRU", "SU", "US", "SUR", "URD", "URR", "URS")
NONE = -100000


def endpoint(word, reserve, opening):
    # Bit 2 is the selected simplicial vertex, bit 4 its partner.
    if not opening and not word:
        return NONE
    states = {6, 2, 4} if opening else {6}
    for c in word:
        new = set()
        for s in states:
            for x, y in ((2, 4), (4, 2)):
                if c == "S" and s & x:
                    new.add(s-x)
                if c == "R" and not s & x:
                    new.add(s+x)
                if c == "U" and s & x and s & y:
                    new.add(s-x-y)
                if c == "D" and s & x and not s & y:
                    new.add(s-x+y)
        states = new
    return max((-4*s.bit_count()+2*reserve for s in states
                if not reserve or s & 2), default=NONE)


def triangle(word, reserve):
    # The attached target uses bit 1. Enumerate the legal jumps on
    # three labelled vertices. External moves use the prescribed word.
    queue = [(s, 0, False) for s in (3, 5, 6)]
    seen = set()
    best = NONE
    for s, i, visit in queue:
        visit |= not s & 1
        if (s, i, visit) in seen:
            continue
        seen.add((s, i, visit))
        if visit and i == len(word) and (not reserve or not s & 1):
            d = 2*(s & 1)-1-4*(s & 6).bit_count()
            if reserve:
                d += 4
            elif s & 3 == 2:
                d += 6
            best = max(best, d)
        for x, y, z in permutations((1, 2, 4)):
            if s & x and s & y and not s & z:
                queue.append((s-x-y+z, i, visit))
        if i == len(word):
            continue
        if word[i] == "U" and not s & 1:
            queue.append((s+1, i+1, visit))
        if not s & 1:
            continue
        if word[i] == "D":
            queue.append((s-1, i+1, visit))
        for x in (2, 4):
            if word[i] == "R" and s & x:
                queue.append((s-1-x, i+1, visit))
            if word[i] == "S" and not s & x:
                queue.append((s-1+x, i+1, visit))
    return best


def compress(k):
    # One extra bit 1 denotes the target. Explore every jump when
    # the target is empty, or jumps inside the clique of tips alone.
    tips = (1 << (k+1))-2
    for target, want in ((True, 2), (False, 1)):
        vertices = tips+target
        queue = [tips] if target else [tips-p for p in bits(tips)]
        seen = set(queue)
        for s in queue:
            for x, y in combinations(bits(s), 2):
                for z in bits(vertices-s):
                    u = s-x-y+z
                    if u not in seen:
                        queue.append(u)
                        seen.add(u)
        assert all(sum(pair) in seen for pair in combinations(bits(tips), want))


def compare():
    expected = []
    for i in range(2*len(WORDS)):
        flag, j = divmod(i, len(WORDS))
        w = WORDS[j]
        expected.append((i, endpoint(w, flag, False), endpoint(w, flag, True),
                         triangle(w, flag)))
    assert [tuple(map(int, line.split())) for line in stdin] == expected
    print("projections", 3*len(expected))


def numbers(adj, full):
    @cache
    def value(m):
        if not m:
            return 0, 0
        v = m & -m
        a, b = value(m-v)
        a = max(a, 1+value((m-v) & ~adj[v])[0])
        for u in bits(m & adj[v]):
            b = max(b, 1+value(m-v-u)[1])
        return a, b

    return value(full)


def play(adj, full):
    jumps = {(i+j, k) for j in adj for i in bits(adj[j])
             for k in bits(adj[j]-i)}

    @cache
    def result(m):
        return max((result(m-p+q) for p, q in jumps if m & (p | q) == p),
                   default=m.bit_count())

    return max(result(full-v) for v in bits(full))


def clique(adj, group):
    for x, y in combinations(group, 2):
        adj[x] |= y
        adj[y] |= x


def check(core, a, roots, join):
    adj = dict(core)
    k = len(core)
    tips = [1 << j for j in range(k, k+6)]
    adj.update({u: 0 for u in tips})
    for h in set(roots):
        clique(adj, list(h)+[u for i, u in enumerate(tips) if roots[i//2] == h])
    if join:
        clique(adj, tips[1::2])
    full = sum(adj)
    alpha, nu = numbers(adj, full)
    if alpha != a:
        return None
    assert 0 <= len(adj)-alpha-nu <= 3
    for v in tips[::2]:
        assert all(adj[p] & q for p, q in combinations(bits(adj[v]), 2))
    f = play(adj, full)
    assert alpha >= f and 2*f >= alpha
    return len(adj), alpha, nu, f


def small(k):
    # Core graphs have labels. Root multisets are unordered.
    points = [1 << j for j in range(k)]
    pairs = list(combinations(points, 2))
    cores = valid = repeated = exact = 0
    for mask in range(1 << len(pairs)):
        graph = {i: 0 for i in points}
        for i, e in enumerate(pairs):
            if mask >> i & 1:
                clique(graph, e)
        reached = 1
        for _ in range(k):
            for v in bits(reached):
                reached |= graph[v]
        if reached != sum(points):
            continue
        a, b = numbers(graph, reached)
        if a+b != k:
            continue
        cores += 1
        for g in combinations_with_replacement(points, 3):
            roots = [(h,) for h in g]
            for join in (False, True):
                if info := check(graph, a, roots, join):
                    exact += info[0]-info[1]-info[2] == 3
                    valid += 1
                    repeated += len(set(g)) < 3
    return cores, valid, repeated, exact


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    compare()
    for size in (2, 4, 6, 8, 10):
        compress(size)
    for k in range(1, 6):
        print("core", k, small(k))
    cycle = {1 << i: 0 for i in range(6)}
    for i in range(6):
        clique(cycle, (1 << i, 1 << ((i+1) % 6)))
    assert numbers(cycle, sum(cycle)) == (3, 3)
    for join in (False, True):
        print("cycle", join, check(cycle, 3, [(1, 2), (4, 8), (16, 32)], join))
