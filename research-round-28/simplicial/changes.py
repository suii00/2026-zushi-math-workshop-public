"""Classify unit-step non-expansive orbits and test the sharp prefix length."""
from perturb import maps, play


def circuit(m, selected):
    if not selected:
        return lambda x: ((x << 1) | 1) & ((1 << m)-1)
    last = selected.bit_length()-1

    def f(x):
        y = 0
        carry = (x >> last) & 1
        for i in list(range(last+1, m)) + list(range(last+1)):
            if not i:
                carry ^= 1
            z = (x >> i) & 1
            if selected >> i & 1:
                out, carry = carry, z
            else:
                out, carry = carry | z, carry & z
            y |= out << i
        return y

    return f


def classify(f, x, n):
    assert (x ^ f(x)).bit_count() == 1
    indices = {}
    labels = []
    states = {}
    y = x
    for t in range(3*n+1):
        if y in states:
            pre = states[y]
            period = t-pre
            break
        states[y] = t
        d = y ^ f(y)
        assert d.bit_count() <= 1
        if d:
            labels.append(indices.setdefault(d, len(indices)))
        y = f(y)
    else:
        raise AssertionError("long orbit")

    m = len(indices)
    assert labels[:m] == list(range(m))
    S = sorted(set(labels[m:]))
    if S:
        assert period == 2*len(S)
        assert all(a == S[i % len(S)] for i, a in enumerate(labels[m:]))
    else:
        assert period == 1
    transient = ((1 << m)-1) ^ sum(1 << i for i in S)
    assert pre == transient.bit_length()
    assert pre <= n and pre+period <= max(2*n, 3*n-2)
    y = x
    from_prefix = set()
    for i in range(2*m):
        d = y ^ f(y)
        if i >= m and d:
            from_prefix.add(indices[d])
        y = f(y)
    assert sorted(from_prefix) == S
    return m, sum(1 << i for i in S), pre, period


def main():
    for n in range(1, 4):
        types = set()
        count = 0
        for f in maps(n):
            for x, y in enumerate(f):
                if (x ^ y).bit_count() == 1:
                    m, s, _, _ = classify(f.__getitem__, x, n)
                    types.add((m, s))
                    count += 1
        assert len(types) == (1 << (n+1))-2
        print("cube", n, "tested", count, "types", len(types))

    cases = 0
    for n in range(1, 11):
        for mask in range(1 << n):
            f = circuit(n, mask)
            assert classify(f, 0, n)[:2] == (n, mask)
            cases += 1
    print("circuits", cases)

    for n in range(2, 257):
        a = 1 << n
        b = a | (a >> 1)
        start = play(0, a)
        f = lambda x: play(x, a)
        g = lambda x: play(x, b)
        assert classify(f, start, n)[2:] == (0, 2*n)
        assert classify(g, start, n)[2:] == (n, 2*(n-1))
        x = start
        for _ in range(2*n-1):
            assert f(x) == g(x)
            x = f(x)
        assert not x and f(x) != g(x)
    print("greedy examples", 255)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    main()
