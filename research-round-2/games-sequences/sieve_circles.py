"""One full residue cycle and a direct matching of surplus labels."""

from math import gcd, prod


def circle(n, primes):
    """Return a circle when the direct surplus pairs are safe, or None."""
    modulus = prod(primes)
    assert modulus > 3 and modulus % 2 and n >= 2 * modulus
    first = 3 if n % 2 else 1
    additional = [[] for _ in range(modulus)]
    for j in range(modulus, n // 2):
        u, v = (first + 2 * j) % modulus, (2 + 2 * j) % modulus
        if gcd(u * v - 1, modulus) != 1:
            return None
        additional[u].append(v)

    inverse = [0] * modulus
    for t in range(modulus):
        for p in primes:
            partial = modulus // p
            value = pow(t, -1, p) if t % p else 0
            inverse[t] += partial * pow(partial, -1, p) * value
        inverse[t] %= modulus

    # Even vertices are encoded by y + M; odd vertices by x.
    vertices = []
    for j in range(modulus):
        x = 2 * j % modulus
        vertices.append(x)
        for v in additional[x]:
            vertices.extend((modulus + v, x))
        vertices.append(modulus + inverse[(x + 1) % modulus])
    labels = [0] * (2 * modulus)
    for j in range(modulus):
        labels[(first + 2 * j) % modulus] = first + 2 * j
        labels[modulus + (2 + 2 * j) % modulus] = 2 + 2 * j
    values = []
    for vertex in vertices:
        values.append(labels[vertex])
        labels[vertex] += 2 * modulus

    if n % 2:
        i = next(i for i, even in enumerate(vertices)
                 if even == modulus + inverse[2] and vertices[(i + 1) % len(vertices)] == 3)
        assert values[i] > 2
        j = (i + 1) % len(vertices)
        k = values.index(3)
        values[j], values[k] = values[k], values[j]
        values.insert(i + 1, 1)
    else:
        one, two = values.index(1), values.index(2)
        if (one - two) % n in (1, n - 1):
            odd_slots = (one, values.index(1 + 2 * modulus))
            even_slots = (two, values.index(2 + 2 * modulus))
            i, j = next((i, j) for i in odd_slots for j in even_slots
                        if (i - j) % n not in (1, n - 1))
            values[one], values[i] = values[i], values[one]
            values[two], values[j] = values[j], values[two]
    return values


def check(n, modulus, values):
    assert sorted(values) == list(range(1, n + 1))
    parity_edges = []
    for i, a in enumerate(values):
        b = values[(i + 1) % n]
        if (a - b) % 2 == 0:
            parity_edges.append({a, b})
        assert a * b - 1 > 1 and gcd(a * b - 1, modulus) == 1
    assert parity_edges == ([{1, 3}] if n % 2 else [])


def main():
    for primes in ((7,), (13,), (3, 7), (3, 13), (7, 13), (3, 7, 13),
                   (5,), (3, 5), (5, 7), (3, 5, 7)):
        modulus = prod(primes)
        count = 0
        for n in range(2 * modulus, 4 * modulus):
            result = circle(n, primes)
            if result is not None:
                check(n, modulus, result)
                count += 1
        assert circle(2 * modulus, primes) and circle(2 * modulus + 1, primes)
        if all(pow(5, (p - 1) // 2, p) == p - 1 for p in primes):
            assert count == 2 * modulus
        print("modulus, verified lengths, total lengths", modulus, count, 2 * modulus)
    assert circle(73, (5, 7)) is None


if __name__ == "__main__":
    main()
