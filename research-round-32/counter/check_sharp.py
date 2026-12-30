"""指定二穴での等号族。通常跳躍を全て調べ、切断の不変量も独立に点検する。"""

from functools import cache


def check(k, holes, extra=0):
    assert 1 <= k <= 8
    assert 1 <= holes <= 6
    assert extra in (0, 1) and (not extra or holes >= 2)
    n = 3 * k + holes + extra
    t = 3 * k + 1
    adj = [set() for _ in range(n)]

    def edge(u, v):
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u].add(v)
        adj[v].add(u)

    if holes >= 2:
        edge(0, t)
    for i in range(t, n-1):
        edge(i, i+1)
    for c in range(0, 3 * k, 3):
        edge(c, c + 1)
        edge(c, c + 2)
        edge(c + 2, c + 3)

    @cache
    def alpha(s):
        if not s:
            return 0
        i = s.bit_length() - 1
        r = s ^ (1 << i)
        return max(alpha(r), 1 + alpha(r & ~sum(1 << j for j in adj[i])))

    cuts = {frozenset((c + 2, c + 3)): c // 3 for c in range(0, 3 * k, 3)}
    moves = {}
    for v, row in enumerate(adj):
        for u in row:
            for w in row - {u}:
                cross = [cuts[e] for e in (frozenset((u, v)), frozenset((v, w)))
                         if e in cuts]
                assert len(cross) <= 1
                i = cross[0] if cross else None
                moves[u, v, w] = (1 << u) | (1 << v), 1 << w, i

    leaf = extra << (n-1)
    init = (1 << t) - 2 + leaf
    assert alpha(init) == 2 * k + extra
    states = {(init, 0)}
    todo = list(states)
    transitions = terminals = best = 0
    while todo:
        s, front = todo.pop()
        assert not (s & (1 << (3 * front)))
        slack = 0
        for j in reversed(range(front)):
            slack += 1 - ((s >> (3 * j + 2)) & 1) - ((s >> (3 * j)) & 1)
            assert slack >= 0
        for i in range(t, n, 2):
            slack += 1 - ((s >> i) & 1) - ((s >> (i+1)) & 1)
            assert slack >= 0
        assert all(s & (1 << i) for i in range(3 * front + 1, t))
        can = False
        for (u, v, w), (take, land, i) in moves.items():
            if s & take != take or s & land:
                continue
            can = True
            transitions += 1
            after = s ^ take ^ land
            done = front
            if i is not None:
                c = 3 * i
                assert i <= front
                if i == front:
                    assert (u, v, w) == (c + 3, c + 2, c)
                    assert after & (3 << c) == 3 << c
                    done += 1
            state = after, done
            if state not in states:
                states.add(state)
                todo.append(state)
        if not can:
            assert front == k
            assert all(not s >> u & 1 or not s >> v & 1
                       for u in range(n) for v in adj[u])
            terminals += 1
            best = max(best, s.bit_count())
    assert best == k + extra
    s = init
    for offset in (3, 1):
        for c in range(0, 3 * k, 3):
            step = (c + 3, c + 2, c) if offset == 3 else (c + 1, c, c + 2)
            take, land, _ = moves[step]
            assert s & take == take and not s & land
            s ^= take ^ land
    assert s == leaf + sum(1 << (3 * i + 2) for i in range(k))
    return k, n, len(states), transitions, terminals, alpha(init), best


def connected(k, h):
    """a_1 を除き t を新しい h 枚の葉の中心にした例。欠番 4 は使わない。"""
    assert 2 <= k <= 6 and 2 <= h <= 4
    t = 3*k+1
    edges = [(0,t)] + [(t,t+1+i) for i in range(h)]
    for i in range(0, 3*k, 3):
        edges.extend(((i,i+2), (i+2,i+3)))
        if i != 3:
            edges.append((i,i+1))
    pairs = [(1<<i, 1<<j) for i,j in edges+[(y,x) for x,y in edges]]
    moves = [(a|b,c) for a,b in pairs for d,c in pairs if b == d and a != c]

    @cache
    def play(s):
        nxt = [s ^ take ^ dest for take,dest in moves
               if s & take == take and not s & dest]
        if not nxt:
            assert not any(s & a and s & b for a,b in pairs)
            return s.bit_count()
        return max(map(play, nxt))

    result = play((1<<(t+1))-1-(1<<4))
    assert result == k
    return result


if __name__ == "__main__":
    for size in range(1, 9):
        print(*check(size, 2))
    for holes in (1, 3, 4, 5, 6):
        print("holes", holes, *check(6, holes))
    for holes in range(2, 7):
        print("odd", holes, *check(6, holes, 1))
    for h in (2, 3, 4):
        print("connected", h, *(connected(k, h) for k in range(2, 7)))
