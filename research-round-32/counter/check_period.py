"""共通周期の出力積による上界と、それを達成する例を小さい系で検査する。"""
from itertools import permutations, product
from math import prod


def paths(n, edges):
    """各始点から各到達点への単純路を一つずつ得る。"""
    out = []
    for v in range(n):
        found = {v: ()}
        todo = [v]
        while todo:
            x = todo.pop()
            for y in range(n):
                if (x, y) in edges and y not in found:
                    found[y] = found[x] + ((x, y),)
                    todo.append(y)
        out.append(found)
    return out


def route_test():
    n = 3
    arcs = list(product(range(n), repeat=2))
    cycles = []
    for length in range(1, n + 1):
        for c in permutations(range(n), length):
            if c[0] == min(c):
                cycles.append(tuple(zip(c, c[1:] + c[:1])))
    total = gains = ordinary = source = 0
    for labels in product((None, (1, 2), (2, 1)), repeat=len(arcs)):
        edges = {a: w for a, w in zip(arcs, labels) if w}
        reach = paths(n, edges)
        chosen = {}
        used = set()
        positive = set()
        for c in cycles:
            if not all(e in edges for e in c):
                continue
            delta = prod(edges[e][1] for e in c) - prod(edges[e][0] for e in c)
            if delta <= 0:
                continue
            v = c[0][0]
            if v in positive:
                continue
            positive.update(x for x in reach[v] if v in reach[x])
            for r, _ in c:
                chosen[r] = delta
            used.update(c)
        rest = set(edges) - used
        after = paths(n, rest)
        mass = prod(b for _, b in edges.values())
        period = prod(edges[e][1] for e in rest)
        # 同じ閉路を頂点の数だけ掛けない。
        for c in cycles:
            if set(c) <= used:
                period *= chosen[c[0][0]]
        assert 1 <= period <= mass
        if positive:
            assert period < mass
            gains += 1
        total += 1
        for v in range(n):
            for y in reach[v]:
                seeds = [r for r in chosen if r in reach[v] and y in after[r]]
                if v in positive:
                    assert seeds
                    ordinary += 1
                # v への出力三個の無入力手を別に加える場合。
                if y in after[v]:
                    packet = 3 * prod(edges[e][1] for e in after[v][y])
                    assert 3 * period % packet == 0
                else:
                    assert seeds
                source += 1
                for r in seeds:
                    packet = chosen[r] * prod(edges[e][1] for e in after[r][y])
                    assert period % packet == 0
    print("routes", total, gains, ordinary, source)


def send(state, edge):
    u, v, a, b = edge
    if u is not None:
        assert state[u] >= a
        state[u] -= a
    state[v] += b


def transmit(state, route):
    """始点の入力積個だけを終点へ通す。各手を一回ずつ実行する。"""
    quantity = prod(edge[2] for edge in route)
    for edge in route:
        a, b = edge[2:]
        assert quantity % a == 0
        for _ in range(quantity // a):
            send(state, edge)
        quantity = quantity // a * b


def pump_test():
    count = 0
    for n in range(1, 4):
        for labels in product(range(1, 4), repeat=2 * n):
            cycle = [(i, (i + 1) % n, labels[2*i], labels[2*i+1]) for i in range(n)]
            required = prod(labels[::2])
            delta = prod(labels[1::2]) - required
            if delta <= 0:
                continue
            for a, b in [(1, 1), (1, 2), (2, 1), (2, 2), (0, 0)]:
                tail = [(0, n, a, b)] if a else []
                for seed, factor, offset in product(range(1, 4), (1, 2), (0, 1)):
                    # 無入力の手が seed ずつ閉路の点に足せるとした局所検査。
                    state = [0] * (n + 1)
                    for _ in range(delta * required):
                        send(state, (None, 0, 0, seed))
                    times = (required * seed + offset) * factor
                    loops = times * (a or 1) - required * seed
                    assert loops >= 0
                    for _ in range(loops):
                        transmit(state, cycle)
                    for _ in range(times * delta):
                        transmit(state, tail)
                    expected = [0] * (n + 1)
                    expected[n if a else 0] = times * delta * (b or 1)
                    assert state == expected
                    count += 1
    print("pump", count)


def remove_test():
    count = 0
    for period, delay in product(range(1, 5), range(1, 3)):
        for terms in product((1, 2), repeat=period * (delay + 1)):
            removed = 0
            for start in range(0, len(terms), period):
                sums = {0: 0}
                acc = 0
                for x in terms[start:start + period]:
                    acc += x
                    if acc % period in sums:
                        removed += acc - sums[acc % period]
                        break
                    sums[acc % period] = acc
                else:
                    raise AssertionError(terms)
            assert removed % period == 0
            assert delay + 1 <= removed // period <= 2 * (delay + 1)
            count += 1
    print("removal", count)


def sharp_test():
    count = states = 0
    for n in range(1, 4):
        for labels in product(range(1, 4), repeat=n):
            bound = 2 * prod(labels)
            for source in (False, True):
                edges = [(i, (i+1) % n, 1, b) for i, b in enumerate(labels)]
                base = [0] * n
                if source:
                    edges[0] = (None, 1 % n, 0, labels[0])
                else:
                    base[0] = 1
                seen = {tuple(base)}
                todo = [base]
                while todo:
                    state = todo.pop()
                    for e in edges:
                        if e[0] is not None and not state[e[0]]:
                            continue
                        nxt = state.copy()
                        send(nxt, e)
                        if sum(nxt) <= bound and tuple(nxt) not in seen:
                            seen.add(tuple(nxt))
                            todo.append(nxt)
                actual = sorted(s[0] for s in seen if not any(s[1:]))
                period = prod(labels) - int(not source)
                expected = list(range(base[0], bound + 1, period)) if period else [1]
                assert actual == expected
                count += 1
                states += len(seen)
    print("sharp", count, states)


if __name__ == "__main__":
    route_test()
    pump_test()
    remove_test()
    sharp_test()
