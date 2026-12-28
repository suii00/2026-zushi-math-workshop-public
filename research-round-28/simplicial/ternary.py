"""Independent tests for the ternary dynamics of signed comparators."""
from itertools import product, permutations


def generate(n, values):
    code = {x: i for i, x in enumerate(values)}

    def action(i, j, gate):
        table = []
        for x in values:
            z = list(x)
            if i == j:
                z[i] = gate(x[i])
            else:
                z[i], z[j] = gate(x[i], x[j])
            table.append(code[tuple(z)])
        return bytes(table + [0] * (256 - len(table)))

    gates = []
    for i in range(n):
        gates.extend(action(i, i, unary)
                     for unary in (lambda x: 2 - x, lambda _: 0, lambda _: 2))
    for i, j in permutations(range(n), 2):
        gates.append(action(i, j, lambda x, y: (min(x, y), max(x, y))))
        if i < j:
            gates.append(action(i, j, lambda x, y: (y, x)))

    queue = [bytes(range(len(values)))]
    known = set(queue)
    for mapping in queue:
        yield mapping
        for table in gates:
            other = mapping.translate(table)
            if other not in known:
                queue.append(other)
                known.add(other)


def check(n):
    values = list(product(range(3), repeat=n))  # 0, ?, 1 as 0, 1, 2
    bits = {i for i, x in enumerate(values) if 1 not in x}
    wt = [x.count(2) for x in values]
    data = {}
    count = hi = 0
    for f in generate(n, values):
        count += 1
        key = tuple(f[i] for i in sorted(bits))
        if key not in data:
            image = bits
            transient = 0
            while True:
                nxt = {f[i] for i in image}
                if nxt == image:
                    break
                assert nxt < image
                image = nxt
                transient += 1
            data[key] = transient, image
        transient, recurrent = data[key]
        hi = max(hi, transient)
        s = 0
        j = values.index((1,) * n)
        while f[j] != j:
            assert all(a == 1 or a == b for a, b in zip(values[j], values[f[j]]))
            j = f[j]
            s += 1
            assert s <= n
        fixed = values[j]
        m = fixed.count(1)
        assert s <= n - m
        assert transient <= s + m*m <= n*n
        assert (m == 0) == (len(recurrent) == 1)
        box = {i for i in bits if all(a == 1 or a == b for a, b in zip(fixed, values[i]))}
        assert recurrent <= box and all(f[i] in box for i in box)
        assert len({(wt[f[i]] - wt[i]) % 2 for i in box}) == 1
        if m:
            assert {wt[i] % 2 for i in recurrent} == {0, 1}
    print("n ternary binary worst", n, count, len(data), hi)


if __name__ == "__main__":
    for dimension in range(1, 4):
        check(dimension)
