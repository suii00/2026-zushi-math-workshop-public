"""Equality.md 第2、3節の実行を有限例で検査する。Python 3.12。"""

from itertools import combinations, product
from math import factorial


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def scale(x, k):
    return tuple(k*a for a in x)


def unit(n, v, k=1):
    return tuple(k if i == v else 0 for i in range(n))


def delta(move):
    a, b = move
    return add(b, scale(a, -1))


def summary(n, word):
    """列を (必要な初期個数の最小値, 収支) で表す。"""
    need = net = (0,) * n
    for t in word:
        need = tuple(max(need[i], t[0][i] - net[i]) for i in range(n))
        net = add(net, delta(t))
    return need, net


def run(x, word, times=1):
    """各座標で一回目と最後の開始時の小さい方だけで反復の全てを検査。"""
    assert times >= 0
    if times == 0:
        return x
    need, net = summary(len(x), word)
    assert all(a + min(0, (times-1)*b) >= c
               for a, b, c in zip(x, net, need, strict=True))
    return add(x, scale(net, times))


def det(rows):
    if not rows:
        return 1
    return sum((-1)**j * a * det([r[:j]+r[j+1:] for r in rows[1:]])
               for j, a in enumerate(rows[0]))


def primitive(n, v, C, moves, J):
    """小行列を列挙し、等式を満たす整数解を見つける。"""
    for k in range(1, len(C)+1):
        for cols in combinations(moves, k):
            data = [delta(t) for t in cols]
            for rows in combinations(sorted(C), k):
                mat = [[c[i] for c in data] for i in rows]
                d = det(mat)
                if not d:
                    continue
                f = []
                for j in range(k):
                    sub = [r[:j] + [int(i == v)] + r[j+1:]
                           for i, r in zip(rows, mat, strict=True)]
                    f.append(det(sub) * (1 if d > 0 else -1))
                if min(f) < 0:
                    continue
                D = abs(d)
                assert max([D] + f) <= J
                check = (0,) * n
                for c, a in zip(data, f, strict=True):
                    check = add(check, scale(c, a))
                if check == unit(n, v, D):
                    return D, list(zip(cols, f, strict=True))
    raise AssertionError("no solution")


def test(n, sigma):
    u, gain = summary(n, sigma)
    if min(gain) < 0 or sum(g > 0 for g in gain) != 1:
        return None
    v, d = gain.index(max(gain)), max(gain)
    C = {v}
    tree = {}
    while True:
        before = len(C)
        for a, b in sigma:
            if not any(b):
                continue
            j = b.index(max(b))
            if j not in C:
                continue
            for w in range(n):
                if a[w] and w not in C:
                    C.add(w)
                    tree[w] = j, (a, b)
        if before == len(C):
            break
    moves = list(dict.fromkeys(t for t in sigma if any(t[1][i] for i in C)))
    W = max(2, *(max(vec) for t in sigma for vec in t))
    m = len(set(sigma))
    J = factorial(n)*W**n
    D, tau = primitive(n, v, C, moves, J)
    H = 1 + m*J*W
    r = {j: H for j in C}
    for w, (j, t) in reversed(tree.items()):
        r[j] += t[1][j]*r[w]
    M = (sum(r.values())+D-1)//D*D
    assert M <= n*n*H*W**n+J
    left = run(u, sigma, r[v])
    for w, (j, t) in tree.items():
        assert left[j]-u[j] >= t[1][j]*r[w]
        i = sigma.index(t)
        left = run(left, sigma[:i]+sigma[i+1:], r[w])
    left = run(left, sigma, M-sum(r.values()))
    E = add(left, scale(u, -1))
    assert min(E) >= 0 and min(E[j] for j in C) >= H
    assert sum(E) <= M*(d+n*W)
    z = E
    for t, count in tau:
        z = run(z, (t,), count)
    assert z == add(E, unit(n, v, D))

    def finish(y):
        for w, (_, t) in reversed(tree.items()):
            y = run(y, (t,), r[w])
        return y

    assert finish(E) == unit(n, v, M*d)
    k = D*(M+sum(E)+1)
    # σ の k 本の前後に全ての u と v の 1 個を消す列と多出力の手を挟む。
    # σ の部分を置き換えた場合は y_v に W+1 個の余裕を残す。
    base = unit(n, v, W+1)
    y = run(add(u, base), sigma, k)
    yp = add(left, base)
    clear = (u, (0,)*n)
    y, yp = run(y, (clear,)), run(yp, (clear,))
    assert sum(yp) < sum(y)
    new = (unit(n, v, 1), (1,)*n)
    x = run(y, (new,))
    xp = run(yp, (new,))
    # E での一周は検証済み。収支非負なので何周でもそのまま使える。
    assert min(add(xp, scale(E, -1))) >= 0
    times, rem = divmod((k-M)*d, D)
    assert times >= 0 and not rem
    assert finish(add(xp, unit(n, v, D*times))) == x
    return len(C), D, M, k


def main():
    moves = [((a, b), out) for a, b in product(range(3), repeat=2)
             for out in ((0, 0), (1, 0), (2, 0), (0, 1), (0, 2))]
    for size in range(1, 4):
        results = [r for sigma in product(moves, repeat=size)
                   if (r := test(2, sigma)) is not None]
        print("pairs", size, len(results), sum(r[0] > 1 for r in results),
              max(r[1] for r in results), max(r[2] for r in results))
    # a, b, c, v の順。c を使う手が σ には現れるが、τ には不要。
    a, b, c, v = (unit(4, i) for i in range(4))
    sigma = ((a, scale(a, 3)), (b, scale(b, 2)), (add(a, b), scale(v, 2)),
             (a, c), (c, (0,)*4))
    assert summary(4, sigma) == (add(a, b), scale(v, 2))
    r = test(4, sigma)
    assert r[:2] == (3, 4)
    print("prune", *r)


if __name__ == "__main__":
    main()
