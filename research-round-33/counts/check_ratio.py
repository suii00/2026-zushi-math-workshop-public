"""Rational arithmetic checks for the sharp thresholds of Ratio.md."""
from fractions import Fraction as F
from math import gcd, lcm


def critical(b):
    if b <= 5:
        return {3: F(3), 4: F(2), 5: F(128, 81)}[b]
    return F((b - 1)**2, b * (b - 3))


def alphabet(b):
    return sorted({F(i, j) for i in range(2, b + 1) for j in range(1, i)})


def inverse(word):
    return tuple(1 / p for p in reversed(word))


def reduction(b):
    """Keep all letters. Return two words realizing the terminal ratios."""
    rules = {x: (x,) for x in alphabet(b)}
    factor = F(1)
    count = 0
    while True:
        x, y, *rest = sorted(rules)
        if not rest or rest[0] >= x * y:
            assert factor * x * y == critical(b)
            assert count == (0 if b <= 4 else 4 if b == 5 else 1)
            return x, y, rules[x], rules[y]
        update = {x: rules[x]}
        for q in [y, *rest]:
            update[q / x] = rules[q] + inverse(rules[x])
        factor *= x
        rules = update
        count += 1
        assert count <= 4


def finite_component(b):
    """Explore a strictly subcritical interval, with a finite safety bound."""
    bound = critical(b) - F(1, 1000)
    moves = [x for x in alphabet(b) if x <= bound]
    moves += [1 / x for x in moves]
    todo, seen = [F(1)], {F(1)}
    for pos in todo:
        for step in moves:
            nxt = pos * step
            if 1 <= nxt <= bound and nxt not in seen:
                todo.append(nxt)
                seen.add(nxt)
        assert len(seen) <= 100000
    return len(seen)


def rotation(b, length):
    x, y, up, down = reduction(b)
    at = F(1)
    path = []
    for _ in range(length):
        if at < y:
            path.extend(up)
            at *= x
        else:
            path.extend(inverse(down))
            at /= y
        assert 1 <= at < x * y
    pos = F(1)
    for p in path:
        assert 1 <= p.numerator <= b and 1 <= p.denominator <= b
        pos *= p
        assert 1 <= pos < critical(b)
    assert pos == at
    return tuple(path) + inverse(path)


def parameters(path, dual):
    """Build the closure as ratios of w, or of q, and derive the other."""
    n = len(path)
    a = [x.numerator for x in path]
    b = [x.denominator for x in path]
    # In the w-walk, b[i] is production at i+1. In the q-walk it is at i.
    if not dual:
        b = b[-1:] + b[:-1]
    w = [F(1)]
    for i in range(n):
        w.append(w[-1] * a[i] / b[(i + 1) % n])
    assert w.pop() == 1
    scale = lcm(*(x.denominator for x in w))
    weights = [int(x * scale) for x in w]
    q = [v * k for v, k in zip(weights, a)]
    r = lcm(*q)
    c = [r // x for x in q]
    assert gcd(*c) == 1
    for i in range(n):
        assert q[i - 1] == b[i] * weights[i]
        assert a[i] * c[i] == b[i] * c[i - 1]
    return F(max(weights), min(weights)), F(max(c), min(c)), max(c)


def main():
    for b in range(3, 81):
        reduction(b)
    print("full alphabets 3..80 verified")
    for b in range(3, 13):
        size = finite_component(b)
        path = rotation(b, 160)
        r1, _, k1 = parameters(path, False)
        _, r2, k2 = parameters(path, True)
        assert r1 == r2 < critical(b)
        print(b, critical(b), size, len(path), k1.bit_length(), k2.bit_length())


if __name__ == "__main__":
    main()
