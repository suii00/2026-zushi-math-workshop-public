"""強連結な二点系で整数格子の剰余と、各目標への構成を検算する。"""
from collections import deque
from itertools import combinations, product
from math import gcd, lcm, prod


def delta(move):
    u, v, a, b = move
    return tuple(b * (i == v) - a * (i == u) for i in (0, 1))


def fire(state, move, times):
    """同じ手を繰り返すとき、最小となる入力直前の個数を検査する。"""
    assert times >= 0
    if not times:
        return
    u, v, a, b = move
    if u is not None:
        loss = a - b if u == v else a
        assert state[u] >= a + (times - 1) * max(loss, 0)
        state[u] -= a * times
    if v is not None:
        state[v] += b * times


def transmit(state, path, times):
    amount = times * prod(e[2] for e in path)
    for e in path:
        assert amount % e[2] == 0
        times = amount // e[2]
        fire(state, e, times)
        amount = times * e[3]


def supplies(edges, output):
    """初期に各点四個あれば、選んだ増加閉路を直接使える。"""
    source = next((e for e in edges if e[0] is None), None)
    if source:
        point = source[1]
        gain = source[3]
        period = output
    else:
        cycles = [edges[:2]] + [(e,) for e in edges if e[0] == e[1]]
        for cycle in cycles:
            gain = prod(e[3] for e in cycle) - prod(e[2] for e in cycle)
            if gain > 0:
                break
        else:
            return None
        point = cycle[0][0]
        period = gain * output
    for target in (0, 1):
        path = [] if target == point else [edges[point]]
        packet = gain * prod(e[3] for e in path)
        assert period % packet == 0
        count = period // packet
        times = count * prod(e[2] for e in path)
        state = [4, 4]
        if source:
            fire(state, source, times)
        else:
            for _ in range(times):
                transmit(state, cycle, 1)
        transmit(state, path, count * gain)
        expected = [4, 4]
        expected[target] += period
        assert state == expected
    return period


def residues(columns, modulus):
    """発火条件を使わず、剰余の加法だけで全ての代表を集める。"""
    zero = (0, 0)
    queue = deque([zero])
    reps = {zero: (0,) * len(columns)}
    while queue:
        u, v = queue.popleft()
        for i, (a, b) in enumerate(columns):
            key = (u + a) % modulus, (v + b) % modulus
            if key in reps:
                continue
            counts = list(reps[u, v])
            counts[i] += 1
            assert counts[i] < modulus
            reps[key] = tuple(counts)
            queue.append(key)
    return reps


def test(edges):
    output = prod(e[3] or 1 for e in edges)
    period = supplies(edges, output)
    if period is None:
        return 0
    modulus = period * prod(e[2] or 1 for e in edges)
    columns = [delta(e) for e in edges]
    reps = residues(columns, modulus)
    index = gcd(*(a*d - b*c for (a, b), (c, d) in combinations(columns, 2)))
    assert index > 0 and index * len(reps) == modulus**2
    least = index // gcd(*(x for col in columns for x in col))
    d0 = min(d for d in range(1, modulus+1) if (d % modulus, 0) in reps)
    d1 = min(d for d in range(1, modulus+1) if (0, d % modulus) in reps)
    assert least == lcm(d0, d1)

    stock = len(edges) * 2 * modulus
    limit = (1 + output) * (4 + 2 * stock)
    for (a, b), counts in reps.items():
        residue = ((a + 4) % modulus, (b + 4) % modulus)
        for i in (0, 1):
            j = 1 - i
            # i だけを大きくし、反対側は最小の非負剰余か、それに 2M を加える。
            target = list(residue)
            target[i] += ((limit - residue[i] + modulus - 1) // modulus) * modulus
            target[j] += (2 * modulus if i else 0)
            w = [4 + stock, 4 + stock]
            for e, number in zip(edges, counts):
                fire(w, e, number)
            assert all(s % modulus == r for s, r in zip(w, residue))
            assert max(w) <= 4 + 2 * stock
            extra = w[j] - residue[j]
            assert extra % modulus == 0
            move = edges[j]
            repeats = extra // move[2]
            assert repeats % period == 0
            fire(w, move, repeats)
            assert w[j] == residue[j] and w[i] <= limit
            # 戻した後で不足する分を、初めの片座標増加で先に用意する。
            state = [4, 4]
            for k in (0, 1):
                add = stock + target[k] - w[k]
                assert add >= 0 and add % period == 0
                state[k] += add
            for e, number in zip(edges, counts):
                fire(state, e, number)
            fire(state, move, repeats)
            assert state == target
    return 2 * len(reps)


def examples():
    options = [None]
    for i in (0, 1):
        options.extend((None, i, 0, b) for b in (1, 2))
        options.extend((i, None, a, 0) for a in (1, 2))
        options.extend((i, i, a, b) for a, b in product((1, 2), repeat=2))
    for a, b, c, d in product((1, 2), repeat=4):
        for extra in options:
            yield [(0, 1, a, b), (1, 0, c, d)] + ([extra] if extra else [])


if __name__ == "__main__":
    results = [test(edges) for edges in examples()]
    print("systems", len(results), sum(bool(x) for x in results))
    print("targets", sum(results), max(results))
