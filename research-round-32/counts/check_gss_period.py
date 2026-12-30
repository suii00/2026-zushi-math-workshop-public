"""GssPeriod.md の増加列と小さい閉路を検査。Python 3.12。"""

from itertools import product
from math import prod


def fire(state, edge, count):
    u, v, a, b = edge
    assert count > 0
    # 同一点を入出力に使う場合にも一回ずつの可能性を確認する。
    if u == v:
        assert state[u] >= a + (count-1)*max(0, a-b)
    else:
        assert state[u] >= count*a
    state[u] -= count*a
    state[v] += count*b


def send(state, path, amount):
    for edge in path:
        a, b = edge[2:]
        assert amount > 0 and amount % a == 0
        fire(state, edge, amount//a)
        amount = (amount//a)*b


def increase(state, closed, times):
    a = prod(e[2] for e in closed)
    for _ in range(times):
        send(state, closed, a)


def test_local():
    # P と Q は互いに反対向きの一辺。Z は別の二辺からなる増加閉路。
    counts = [0, 0, 0]
    worst = 0
    for a, b, c, d, e, f, g, h, j, k in product(range(1, 4), repeat=10):
        if f*h <= e*g:
            continue
        p, q = (0, 1, a, b), (1, 0, c, d)
        z = ((1, 2, e, f), (2, 1, g, h))
        for y in range(4):
            # y は v, r, 閉路の中間点, 別の点を全て試す。
            if b*d > a*c:
                counts[0] += 1
                initial = a*c
                state = [initial, 0, 0, 0]
                delta = b*d-a*c
                increase(state, (p, q), j)
                send(state, [(0, y, j, k)], j*delta)
            else:
                counts[1 if b*d == a*c else 2] += 1
                delta = f*h-e*g
                unit = e*g*delta
                initial = a*d*unit
                state = [initial, 0, 0, 0]
                send(state, [p], initial)
                increase(state, z, (a*c-b*d)*unit//delta)
                increase(state, z, j)
                send(state, [(1, y, j, k)], j*delta)
                send(state, [q], c*a*unit)
            expected = [initial, 0, 0, 0]
            expected[y] += k*delta
            assert state == expected
            worst = max(worst, initial)
    print("local", *counts, worst)


def test_return():
    # 二点の正の閉路を正確に探索。手の使用回数 (i,j) で状態は一意。
    cycles = 0
    pairs = 0
    for a, b, c, d in product(range(1, 4), repeat=4):
        delta = b*d-a*c
        if delta <= 0:
            continue
        cycles += 1
        for u, v in product(range(4), repeat=2):
            bound = 40
            todo, seen = [(0, 0)], {(0, 0)}
            while todo:
                i, j = todo.pop()
                x, y = u-a*i+d*j, v+b*i-c*j
                for next_pair, possible in (((i+1, j), x >= a), ((i, j+1), y >= c)):
                    if possible and max(next_pair) <= bound and next_pair not in seen:
                        seen.add(next_pair)
                        todo.append(next_pair)
            for i, j in seen:
                if max(i, j) + 3 > bound:
                    continue
                x, y = u-a*i+d*j, v+b*i-c*j
                if x >= a*c:
                    assert (i+c, j+b) in seen
                    assert u-a*(i+c)+d*(j+b) == x+delta
                    pairs += 1
                if y >= c*a:
                    assert (i+d, j+a) in seen
                    assert v+b*(i+d)-c*(j+a) == y+delta
                    pairs += 1
    print("return", cycles, pairs)


def test_remainders():
    # §4 の剰余の一致。各和で取り除く連続部分を実際に得る。
    cases = 0
    for period in range(1, 8):
        for terms in product(range(1, 5), repeat=period):
            seen = {0: 0}
            total = 0
            for j, value in enumerate(terms, 1):
                total += value
                residue = total % period
                if residue in seen:
                    removed = sum(terms[seen[residue]:j])
                    assert removed % period == 0 and 1 <= removed//period <= 4
                    break
                seen[residue] = j
            else:
                raise AssertionError((period, terms))
            cases += 1
    print("remainders", cases)


if __name__ == "__main__":
    test_local()
    test_return()
    test_remainders()
