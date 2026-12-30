"""Exceptional cycles in ManyPorts and ShortPorts. No external input."""
from functools import cache
from itertools import product


def cycle(n, marks, chords):
    nb = [{(i - 1) % n, (i + 1) % n} for i in range(n)]
    for x, yes in zip(marks, chords, strict=True):
        if yes:
            a, b = (x - 1) % n, (x + 1) % n
            nb[a].add(b)
            nb[b].add(a)
    return nb


def verify(nb, marks, path, outside, protected, search):
    n = len(nb)
    vertices = set(range(n))
    x, p, y = path
    assert x in nb[p] and y in nb[p] and p in marks
    assert len(set(path)) == 3 and len(protected) == 3
    assert all(not (set(nb[a]) & protected) for a in path)
    assert set(path).isdisjoint(protected) and outside & protected
    assert sum(len(nb[a] & protected) for a in protected) >= 4
    u = vertices - outside
    assert (set(marks) | set(path)) <= u
    reached = {p}
    while True:
        more = set().union(*(nb[a] & u for a in reached))
        if more <= reached:
            break
        reached |= more
    assert reached == u

    def matching(left):
        if not left:
            return []
        a = min(left)
        for b in sorted(nb[a] & left):
            z = matching(left - {a, b})
            if z is not None:
                return [(a, b)] + z
        return None

    edges = matching(u - set(path))
    assert edges is not None
    if not search:
        return 0

    @cache
    def two(pegs):
        if len(pegs) <= 1:
            return False
        independent = True
        for b in pegs:
            for a in nb[b] & pegs:
                independent = False
                for c in nb[b] - pegs:
                    if two((pegs - {a, b}) | {c}):
                        return True
        return independent

    total = 0
    choices = [[set(), {a}, {b}] for a, b in edges]
    on_path = [{a} for a in path] + [set(path) - {a} for a in path]
    for parts in product(on_path, *choices):
        assert two(frozenset(outside.union(*parts)))
        total += 1
    return total


def check(k):
    boards = states = 0

    def test(nb, contacts, path, outside, protected):
        nonlocal boards, states
        boards += 1
        states += verify(nb, contacts, path, outside, protected, k <= 4)

    for defect in range(-1, k if k >= 4 else 0):
        n = 3 * k - (defect >= 0)
        contacts = [3 * i - (defect >= 0 and i > defect) for i in range(k)]
        if defect in (0, 1) and n % 2:
            outside, protected = {6, 7}, {5, 6, 7}
        elif defect >= 0:
            outside = {4, 5} if n % 2 else {4}
            protected = {4, 5, 6}
        else:
            outside = {4, 5} if n % 2 else {4}
            protected = {3, 4, 5}
        for chords in product((False, True), repeat=k):
            nb = cycle(n, contacts, chords)
            test(nb, contacts, (n - 1, 0, 1), outside, protected)

    if k >= 4:
        n = 3 * (k - 1)
        old = list(range(0, n, 3))
        for chords in product((False, True), repeat=k - 1):
            for w in old:
                nb = cycle(n, old, chords)
                nb.extend(({w, n + 1}, {w, n}))
                nb[w].update((n, n + 1))
                contacts = (set(old) - {w}) | {n, n + 1}
                if w:
                    test(nb, contacts, (n - 1, 0, 1),
                         {4, 5} if n % 2 else {4}, {3, 4, 5})
                elif n % 2:
                    test(nb, contacts, (w, n, n + 1), {1, 2}, {2, 3, 4})
                else:
                    test(nb, contacts, (w, n, n + 1), {5}, {4, 5, 6})

    print(k, boards, states)


if __name__ == "__main__":
    for size in range(3, 9):
        check(size)
