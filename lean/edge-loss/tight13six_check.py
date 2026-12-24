"""Check a local certificate independent of k, replay the plays, and solve small boards."""
from functools import cache
from itertools import permutations


def fib(j):
    a, b = 0, 1
    for _ in range(j):
        a, b = b, a+b
    return a


def edges(k, length, n, c, before=False):
    # Bits 0..4 are x,d,a,b,c, bit 5 is e. Arms start at bit 6.
    result = [set() for _ in range(6*k+length+n)]

    def link(i, j):
        result[i].add(j)
        result[j].add(i)

    def line(*args):
        for i, j in zip(args, args[1:]):
            link(i, j)

    line(5, 0, 1, 2, 3, 4)
    for i in range(6, 6*k, 3):
        line(5, i, i+1, i+2)
    line(1, *range(6*k, 6*k+length))
    q = 6*k+length
    for i in range(q, q+n):
        for j in range(q, i):
            link(i, j)
        if i < q+c:
            link(q-1, i)
    if before:
        link(5, q+n-1)
    return result


def bound(s, h):
    f = (0, 1, 2, 4, 1, 3, 1, 2)[s//4]
    c = 5 - 2*(s & 1) - ((s >> 1) & 1) - f
    discount = (h == 0 and s in (19, 21, 22, 23, 29)) or (h == 1 and s in (21, 23))
    return (h+c)//2 - int(discount)


def rho(u):
    def arm(t):
        a, b, c = t & 1, (t >> 1) & 1, (t >> 2) & 1
        return 2*c + 2*a + 2*b*(1-c) - a*b
    return (u & 1)+arm(u >> 1)+arm(u >> 4)-6


def certify():
    adj = edges(2, 2, 0, 0)
    moves = [(x, y, z) for y, row in enumerate(adj) for x, z in permutations(row, 2)]
    # Starting hole in R. The two cases with a forced first move are b_i,c_i.
    full = (1 << 14)-1
    for hole in range(5, 12):
        p = full ^ (1 << hole)
        if hole >= 6 and hole % 3 in (1, 2):
            [(x, y, z)] = [(x, y, z) for x, y, z in moves if z == hole]
            p ^= (1 << x) | (1 << y) | (1 << z)
        assert p & 31 == 31 and rho((p >> 5) & 127) <= bound(31, 0)
    # Once R has been touched, it remains in the active class, even if refilled.
    transitions = set()
    for x, y, z in moves:
        mask = (1 << x) | (1 << y) | (1 << z)
        for p in range(1 << 14):
            if p & mask != mask ^ (1 << z):
                continue
            t = p ^ mask
            r, r1 = (p >> 5) & 127, (t >> 5) & 127
            # Upper bound for the change in rho, lower bound for the new h.
            for dormant in (False, True):
                if dormant and r != 127:
                    continue
                dormant1 = dormant and r1 == 127
                if z == 12:
                    mode = 'return'
                elif z == 13:
                    mode = 'shift'
                elif x >= 12:
                    mode = 'consume'
                else:
                    mode = 'same'
                transitions.add((p & 31, t & 31, dormant, dormant1, rho(r1)-rho(r), mode))
    for s in range(32):
        if s.bit_count() >= 4:
            assert s not in (21, 22)
        for h in range(5):
            assert bound(s, h) <= bound(s, h+1)
            if h >= 2:
                assert bound(s, h+2) == bound(s, h)+1
            if not s & (s >> 1):
                v = bound(s, h)+2*s.bit_count()
                assert 2*v <= h+12
                if h < 2 and not s & 2:
                    assert v <= 5
    for s, t, dormant, dormant1, change, mode in transitions:
        for h in range(5):
            if dormant and h == 0 and s in (21, 22):
                continue
            if mode == 'return' and h == 0:
                continue
            h1 = {'return': h-1, 'shift': max(h, 1), 'consume': h+1, 'same': h}[mode]
            if dormant1:
                assert h1 > 0 or t not in (21, 22)
            else:
                assert (1 if dormant else bound(s, h))+change <= bound(t, h1)
    print('local certificate:', len(transitions), 'projected transitions')


def replay(k, length, n, c, visits):
    # visits=0 stands for the game before deletion. The other cases are after.
    head = 6*k
    graph = edges(k, length, n, c, before=visits == 0)
    live = set(range(len(graph)))-{5}
    q = head+length
    core = set(range(q, q+n))
    ports = set(range(q, q+c))

    def jump(x, y, z):
        assert x in graph[y] and z in graph[y] and x != z
        assert x in live and y in live and z not in live
        live.remove(x)
        live.remove(y)
        live.add(z)

    def fill(j):
        if j in live:
            return
        if j == q-1:
            u = min(live & ports)
            jump(max((live & core)-{u}), u, j)
        else:
            fill(j+1)
            if j == q-2:
                u = min(live & ports)
            else:
                fill(j+2)
                u = j+2
            jump(u, j+1, j)

    if visits == 0:
        v = q+n-1
        for i in [*range(6, head, 3), 0]:
            if v not in live:
                a, b = sorted(live & core, reverse=True)[:2]
                jump(a, b, v)
            jump(i+1, i, 5)
            jump(v, 5, i)
        jump(3, 2, 1)
        jump(head, 1, 2)
        assert len(live & core) == n-(4*k-3)
    else:
        for i in range(12, head, 6):
            jump(i+1, i, 5)
            jump(i+3, 5, i)
            jump(i+5, i+4, i+3)
        jump(7, 6, 5)
        jump(0, 5, 6)
        jump(10, 9, 5)
        jump(6, 5, 9)
        jump(head, 1, 0)
        jump(3, 2, 1)
        if visits == 1:
            jump(0, 1, 2)
        else:
            fill(head)
            jump(head, 1, 2)
    for i in range(head, q, 2):
        fill(i)
    if visits == 2:
        assert len(live & core) == n-fib(length+2)-1-(length % 2)
    target = max(core)
    if length % 2 and len(live & core) == 1:
        assert (live & core).isdisjoint(ports)
    while len(live & core) >= 2:
        a, b = sorted(live & core)[:2]
        if len(live & core) == 2 and length % 2:
            jump(a, b, target)
        else:
            jump(a, b, min(core-live-{target}))
    assert all(live.isdisjoint(graph[u]) for u in live)
    loss = 0 if visits == 0 else k+1-visits
    assert len(live) == 4*k-1+(length+1)//2+1-loss


def optimal(length, n, c):
    graph = edges(2, length, n, c)
    moves = [(1 << x | 1 << y, 1 << z) for y, row in enumerate(graph)
             for x, z in permutations(row, 2)]
    groups = [(12+length, c), (12+length+c, n-c)]

    def canonical(p):
        if (p >> 6) & 7 > (p >> 9) & 7:
            delta = ((p >> 6) ^ (p >> 9)) & 7
            p ^= (delta << 6) | (delta << 9)
        for i, size in groups:
            s = (p >> i) & ((1 << size)-1)
            p ^= (s ^ ((1 << s.bit_count())-1)) << i
        return p

    @cache
    def solve(p):
        best = 0
        for u, v in moves:
            if p & u == u and not p & v:
                best = max(best, solve(canonical(p ^ u ^ v)))
        return best or p.bit_count()

    full = (1 << len(graph))-1
    ans = max(solve(canonical(full ^ (1 << i))) for i in range(len(graph)))
    count = solve.cache_info().currsize
    solve.cache_clear()
    return ans, count


def main():
    certify()
    replays = 0
    for k in range(2, 9):
        for length in range(1, 9):
            p, q = fib(length+2), fib(length+3)
            for visits in (0, 1, 2):
                n = (4*k+3, 5, p+2+(length % 2))[visits]
                c = n if length % 2 == 0 else (n-1 if visits != 2 else q+4-n)
                replay(k, length, n, c, visits)
                replays += 1
    print('prescribed plays:', replays)
    total = 0
    cases = [(1, 4, 3, 7), (1, 5, 1, 7), (1, 5, 2, 8),
             (2, 4, 4, 7), (2, 5, 5, 8)]
    for length, n, c, expected in cases:
        answer, count = optimal(length, n, c)
        assert answer == expected, (length, n, c, answer)
        total += count
    print('all-move search:', len(cases), 'boards,', total, 'positions')


if __name__ == '__main__':
    main()
