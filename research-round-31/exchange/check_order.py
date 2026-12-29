"""Compare all two-color orders with the pair test, including many outputs."""
from itertools import permutations


def subsets(a):
    b = a
    while True:
        yield b
        if not b:
            return
        b = (b-1) & a


def words(full, s, k):
    if not k:
        yield [], s
        return
    for x in subsets(s):
        for y in subsets(s ^ full):
            if x or y:
                for rest, t in words(full, s ^ x ^ y, k-1):
                    yield [(x, y)] + rest, t


def test(n, s, w, t):
    common = ((1 << n)-1) ^ s ^ t
    empty = common & ~s
    mark = {}
    links = []
    for v in range(n):
        b = 1 << v
        visits = [i for i, (x, y) in enumerate(w) if (x | y) & b]
        if visits and common & b:
            mark[b] = visits.pop(0)
        links += list(zip(visits[::2], visits[1::2]))

    feasible = set()
    for mask in range(1 << len(w)):
        color = [(mask >> i) & 1 for i in range(len(w))]
        pairs = all(color[i] == color[j] for i, j in links)
        order = sorted(range(len(w)), key=lambda i: (color[i], -i if color[i] else i))
        for changes in subsets(common):
            expected = pairs and all(bool(changes & b) == color[i] for b, i in mark.items())
            p = s ^ changes
            for i in order:
                x, y = w[i]
                if x & ~p or y & p:
                    assert not expected
                    break
                p ^= x ^ y
            else:
                assert expected and p == t ^ changes
                feasible.add(changes & empty)

    excess = sum(max(y.bit_count()-1, 0) for x, y in w)
    assert len(feasible).bit_count() == 1
    assert len(feasible) << excess >= 1 << empty.bit_count()
    return len(feasible) < 1 << empty.bit_count()


def main():
    if not __debug__:
        raise SystemExit("Assertions are required.")
    for n, k in [(2, 5), (3, 4), (4, 3), (5, 2)]:
        total = loss = 0
        for s in range(1 << n):
            for w, t in words((1 << n)-1, s, k):
                loss += test(n, s, w, t)
                total += 1
        print(n, k, total, loss)
    good = []
    for order in permutations([1, 2, 3]):
        p = set('ab')
        for i in order:
            a, y = [None, ('a', 'bc'), ('b', 'd'), ('c', 'e')][i]
            if a not in p or p.intersection(y):
                break
            p.remove(a)
            p.update(y)
        else:
            assert p == set('bde')
            good.append(order)
    assert good == [(2, 1, 3)]
    print('only', good)


if __name__ == '__main__':
    main()
