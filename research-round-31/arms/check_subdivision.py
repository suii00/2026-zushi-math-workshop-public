"""Subdivision.md: all recurrent states and all local orders, Python 3.12."""

from itertools import permutations, product

from check_two_slopes import backward, forward


def valid_counts(w):
    x = w.count("C") - w.count("D")
    y = w.count("L") - w.count("U")
    return abs(x) <= 2 and abs(y) <= 2 and -2 <= y + w.count("C") + w.count("D") <= 3


def recurrent():
    # Include empty words and words beginning with C or L.
    words = ("".join(row) for length in range(7)
             for row in product("UDCL", repeat=length))
    nodes = set(product(filter(valid_counts, words), range(2)))
    a = forward(nodes)
    assert a == backward(nodes)
    for i in range(7):
        print(i, len(a), sum(map(len, a.values())))
        if i < 6:
            alive = set().union(*a.values()) & {node for node in a if a[node]}
            a = {node: a[node] & alive for node in alive}

    # Mutual reachability classes using the transitive closure.
    reach = {v: a[v] | {v} for v in a}
    for u in a:
        for v in a:
            if u in reach[v]:
                reach[v].update(reach[u])
    classes = {frozenset(u for u in reach[v] if v in reach[u]) for v in a}
    assert all(v not in a[v] for v in a)
    assert sum(len(part) == 1 for part in classes) == 18
    pairs = {tuple(sorted(part)) for part in classes if len(part) != 1}
    assert pairs == {
        (("D", 1), ("U", 0)), (("C", 1), ("L", 0)),
        (("DU", 0), ("UD", 0)), (("CL", 0), ("LC", 0)),
        (("DL", 0), ("UC", 0)), (("CU", 0), ("LD", 0)),
    }
    print("components", len(classes), len(pairs))


def pattern(pair, size):
    states = [pair[j % 2] for j in range(size)]
    # +1 lands on the right, -1 on the left.
    jumps = {j: 1 if c == "U" else -1
             for j, (w, _) in enumerate(states) for c in w if c in "UL"}
    return states, jumps


def lawful(pair, size, seq):
    states, jumps = pattern(pair, size)
    assert set(seq) == set(jumps) and len(seq) == len(jumps)
    for j in range(size - 1):
        letters = []
        for i in seq:
            if i == j:
                letters.append("U" if jumps[i] == 1 else "L")
            elif i == j + 1:
                letters.append("D" if jumps[i] == 1 else "C")
        if "".join(letters) != states[j][0]:
            return False
    for j in range(1, size - 1):
        occupied = 1
        for i in seq:
            if abs(i - j) <= 1:
                lands = i + jumps[i] == j
                if occupied == lands:
                    return False
                occupied = 1 - occupied
        if occupied != states[j][1]:
            return False
    return True


def edits(pair, seq):
    shorter = [i if i < 3 else i - 2 for i in seq if i not in (3, 4)]
    longer = [i if i < 3 else i + 2 for i in seq]
    # Insert 3 directly after the old 3, which is now 5.
    longer.insert(longer.index(5) + 1, 3)
    if 4 in seq:
        # With DU/UD insert 4 before the old 4. With DL/UC insert it after.
        delta = int(pair[0][0] == "DL")
        longer.insert(longer.index(6) + delta, 4)
    assert lawful(pair, 6, shorter)
    assert lawful(pair, 10, longer)


def orders():
    for pair in [(("D", 1), ("U", 0)), (("DU", 0), ("UD", 0)),
                 (("DL", 0), ("UC", 0))]:
        _, jumps = pattern(pair, 8)
        count = 0
        for seq in permutations(jumps):
            if lawful(pair, 8, seq):
                count += 1
                edits(pair, seq)
        print(pair[0][0], pair[1][0], count)


if __name__ == "__main__":
    recurrent()
    orders()
