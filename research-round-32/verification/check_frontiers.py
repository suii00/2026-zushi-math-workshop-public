"""両方向からの接続と、一周期だけの増減を圧縮した反復で検算。"""
from itertools import product
from math import prod


def run(s, e, times):
    u, v, a, b = e
    assert times >= 0
    if times:
        assert s[u] >= a + (times - 1) * max(0, a - b * (u == v))
        s[u] -= a * times
        s[v] += b * times


def transport(s, path, units):
    assert units >= 0
    for e in path:
        assert units % e[2] == 0
        run(s, e, units // e[2])
        units = units // e[2] * e[3]


def bridge():
    # 二点、正向きに左で増やし逆向きに右で増やす。
    count = negative = 0
    for b, c, a, d in product(range(2, 5), range(2, 5), range(1, 4), range(1, 4)):
        edges = [(0, 0, 1, b), (0, 1, a, d), (1, 1, c, 1)]
        back = [(v, u, j, i) for u, v, i, j in edges[::-1]]
        p, q = (b - 1) * b * d, (c - 1) * c * a
        modulus = p * q
        # 入口と出口は各一個で局所増加を始められる。
        for h in product(range(-3, 4), repeat=3):
            start = [1, 0]
            end = [1 + (b - 1) * h[0] - a * h[1], d * h[1] - (c - 1) * h[2]]
            if min(end) < 0 or end[1] < 1:
                continue
            stock = (max(end) + 3 * max(a, b, c, d) + 1) * modulus
            w = list(start)
            run(w, edges[0], (stock + a * (stock // d)) // (b - 1))
            run(w, edges[1], stock // d)
            assert w == [1 + stock, stock]
            for e, t in zip(edges, h, strict=True):
                run(w, e, t % modulus)
            x, y = w[0] - end[0], w[1] - end[1]
            assert min(x, y) >= 0 and x % modulus == y % modulus == 0
            z = list(end)
            run(z, back[0], (y + d * (x // a)) // (c - 1))
            run(z, back[1], x // a)
            assert z == w
            count += 1
            negative += min(h) < 0
    print("bridge", count, negative)


def increase(s, edges, j, units):
    # 0→1→2 の鎖。0,1 に増加ループ、1 から 3 に域外送出。
    first, to_one, second, to_two, _ = edges
    # 入口 0 での増加を一度使うと、1 の増加閉路にも種を作れる。
    g = first[3] - first[2]
    h = second[3] - second[2]
    old = list(s)
    if j == 0:
        run(s, first, units // g)
    else:
        suffix = [] if j == 1 else [to_two]
        d = g * to_one[3]
        seed = h * second[2]
        run(s, first, seed * to_one[2])
        run(s, to_one, seed * g)
        q, rem = divmod(units, h * prod(e[3] for e in suffix))
        assert rem == 0
        times = q * prod(e[2] for e in suffix)
        run(s, second, times - second[2] * d)
        transport(s, suffix, h * times)
    old[j] += units
    assert s == old


def one_period():
    count = 0
    for a, b, c, d, f, g in product((1, 2), (3, 4), (1, 2), (3, 4), (1, 2), (1, 2)):
        edges = [(0, 0, a, b), (0, 1, f, g), (1, 1, c, d), (1, 2, g, f),
                 (1, 3, f, 2)]
        A, B = (prod(e[j] for e in edges) for j in (2, 3))
        D = B // (b*d) * (b-a) * (d-c)
        P = A * B**3 * D
        M = A * P
        R = len(edges) * 4 * M
        start = [a, 0, 0, 0]
        for r in (0, 1, 7):
            # 元の列の大きな回数には法 M の剰余も付ける。
            bulk = 1000 * B * R
            raw = [20 * bulk + r, 5 * bulk + 2*r, 5 * bulk + 3*r,
                   bulk + 4*r, bulk + 5*r]
            target = list(start)
            for e, t in zip(edges, raw, strict=True):
                run(target, e, t)

            def replay(add):
                w = list(start)
                for j in range(3):
                    increase(w, edges, j, R + add[j])
                for e, t in zip(edges, raw, strict=True):
                    run(w, e, t % M)
                return w

            w = replay([0, 0, 0])
            lots = []
            for j in (0, 1):
                extra = w[j] - target[j] % M
                assert extra >= 0 and extra % M == 0
                lots.append(extra)
                transport(w, [edges[1], edges[3]][j:], extra)
            for sign in (-1, 1):
                goal = list(target)
                goal[2] += sign * D
                add = [goal[j] - w[j] for j in range(3)]
                assert add[2] >= P and add[2] % D == 0
                other = raw[4] - raw[4] % M
                add[1] += f * other
                z = replay(add)
                for j in (0, 1):
                    transport(z, [edges[1], edges[3]][j:], lots[j])
                run(z, edges[4], other)
                assert z == goal
                count += 1
    print("period", count)


if __name__ == "__main__":
    bridge()
    one_period()
