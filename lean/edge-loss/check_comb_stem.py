"""CombStem.md. Small boards by raw jumps, with exact rooted costs."""
from itertools import combinations_with_replacement, product

from check_comb_plays import Star
from check_comb_stars import price
from check_stem_limit import direct


def fib(k):
    a, b = 0, 1
    for _ in range(k):
        a, b = b, a+b
    return a


def formula(arms, k):
    sizes = sorted(map(len, arms))
    p = len(sizes)
    base = sum(sizes)+p
    s, e = divmod(k, 2)
    t = s+e
    a, b = price(sizes), price(sizes[:-1])
    if k == 0:
        return base+1+a, base
    if p == 2:
        return base+1+t+a, base+min(2*t, 1+s+a)
    if e:
        ordinary = base+1+s+b
    elif p == 1:
        ordinary = base+1+s+a
    else:
        ordinary = base+1+s+min(a, 1+b)
    choices = [t+b]
    for r in range(p//4+1):
        h = p-4*r
        if h >= 2:
            choices.append(sum(sizes[:r])+r+2*t+(h > 2)+max(0, h-3)*fib(k))
    return ordinary, base+min(choices)


def small(arms, cap):
    checked = wins = 0
    star = Star(arms)
    n, edges = star.n, star.e
    root = 0
    for k in range(cap-n+1):
        expected = formula(arms, k)
        actual = direct(n+k, edges, root)
        assert expected == actual, (arms, k, expected, actual)
        tau = 1+sum(star.sizes)+len(arms)+k//2
        assert 5*(actual[1]-tau) <= n+k
        checked += 1
        if k:
            wins += actual[1] < min(actual[0], prev)
        prev = actual[0]
        edges.append((root, n+k))
        root = n+k
    return checked, wins


def main():
    for cap, types in [(18, [v for j in range(1, 5) for v in product((1, 2), repeat=j)]),
                       (23, [(1,)*j for j in range(1, 7)])]:
        for p in range(1, 5):
            data = [small(a, cap) for a in combinations_with_replacement(types, p)
                    if 1+sum(2+2*len(v)+sum(v) for v in a) <= cap]
            if data:
                print("boards", cap, p, len(data), *map(sum, zip(*data)), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
