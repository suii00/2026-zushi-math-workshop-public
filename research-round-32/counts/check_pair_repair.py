"""Problem 13. Check three plays, repairs and shortcuts on the enlarged ring."""

from collections import deque
from itertools import combinations
from random import Random

# Lowercase letters stand for primed rows in PairRepair.md.
ROWS = {
    "A": ("D", "", 9, "1346", "aD 210 401 654 876"),
    "B": ("", "L", 9, "1346", "bD 123 401 654 876"),
    "C": ("U", "", 9, "136", "aU4 210 654 401 876"),
    "e": ("D", "D", 12, "348", "aD 210 401 854 bL2 123 678"),
    "f": ("U", "D", 12, "38", "aU4 210 854 401 bL2 123 678"),
    "J": ("D", "U", 12, "1368", "aD 540 104 321 bC 765 456"),
    "j": ("U", "U", 12, "134", "aU4 854 765 540 104 321 bC"),
    "K": ("U", "D", 10, "247", "aU4 210 bL2 854 045 654"),
    "M": ("DU", "D", 9, "246", "aD 210 aU4 bL2 654 876"),
    "Q": ("L", "D", 12, "146", "U12 aL1 bL2 210 401 654 876"),
    "R": ("L", "U", 12, "1348", "U45 aL4 765 540 104 321 bC"),
    "r": ("L", "U", 12, "1346", "U10 321 540 765 856 aL4 bC"),
    "S": ("", "U", 9, "13468", "U67 456 104 321 bC"),
    "s": ("", "U", 11, "1346", "U65 785 456 104 321 bC"),
    "T": ("", "U", 9, "13468", "U78 458 104 321 bC"),
    "Y": ("L", "DU", 13, "1346", "U12 aL1 bL2 210 401 bC 654 876"),
}
EDGES = ((0, 1), (1, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8), (5, 8))
DUAL = dict(zip("DLCU", "LDUC"))


def check_rows():
    for left, right, e, _, moves in ROWS.values():
        tokens = moves.split()
        assert left == "".join(t[1] for t in tokens if t[0] == "a")
        assert right == "".join(DUAL[t[1]] for t in tokens if t[0] == "b")
        assert e == 2 * len(tokens) - len(left) - len(right)


def pattern(k, root):
    def w(j):
        return "JK" * (j // 2) + "e" * (j % 2)

    first = {0: "r", 1: "r", 2: "Q", 4: "R", 5: "R", 6: "S", 7: "S", 8: "T"}[root]
    end = "AB" if root < 6 else "A"
    p = k - 1 - len(end)
    if not p:
        row = first + ("AB" if root == 2 else "CB")
        return p, [row] * 3
    if root == 2:
        rows = ["Q" + "e" * p, "YM" + w(p - 1), "Q" + w(p)]
    else:
        even = "f" if p == 1 else "j" + w(p)[1:]
        rows = [first + "f" + "e" * (p - 1), first + "K" + w(p - 1), first + even]
    return p, [s + end for s in rows]


def join(rows, postpone):
    """Merge a/b actions as soon as their two sides are ready."""
    k = len(rows)
    pending = [deque(ROWS[c][4].split()) for c in rows]
    suffix = {}
    if postpone:
        for i, c in enumerate(rows):
            if c in "ef":
                for center in (7, 2):
                    suffix[9 * i + center] = tuple(9 * i + int(z) for z in pending[i].pop())
    assert any(not ROWS[c][0] for c in rows)
    assert all(ROWS[c][0] == ROWS[rows[i-1]][1] for i, c in enumerate(rows))
    seq = []
    while any(pending):
        for i, q in enumerate(pending):
            if not q or q[0][0] == "b":
                continue
            token = q[0]
            x, y = 9 * i, 9 * ((i - 1) % k) + 3
            if token[0] == "a":
                other = pending[i-1]
                if not other or other[0][0] != "b":
                    continue
                b = other.popleft()
                assert b[1] == DUAL[token[1]]
                if token == "aD":
                    assert b == "bL2"
                    move = (x, y, y-1)
                elif token == "aU4":
                    assert b == "bC"
                    move = (x+4, x, y)
                else:
                    assert token in ("aL1", "aL4") and b == "bD"
                    move = (y, x, x+int(token[2]))
            else:
                move = tuple(x+int(z) for z in token.removeprefix("U"))
            q.popleft()
            seq.append(move)
            break
        else:
            raise AssertionError(rows)
    assert 2 * (len(seq) + len(suffix)) == sum(ROWS[c][2] for c in rows)
    return seq, suffix


def replay(n, root, moves, edges, hole=None):
    occupied = set(range(n))
    if hole is not None:
        occupied.remove(hole)
    for i, move in enumerate(moves):
        if hole is None and not i:
            assert len(move) == 2 and root in move
        else:
            assert len(move) == 3
        assert len(set(move)) == len(move) and all(0 <= v < n for v in move)
        assert all((x, y) in edges or (y, x) in edges for x, y in zip(move, move[1:]))
        a, b, *target = move
        occupied.remove(a)
        occupied.remove(b)
        if target:
            assert target[0] not in occupied
            occupied.add(target[0])
    assert all(x not in occupied or y not in occupied for x, y in edges)
    return occupied


def match(edges):
    touched = set()
    for a, b in edges:
        if a not in touched and b not in touched:
            touched.update((a, b))
            yield a, b


def reflected(v, k):
    i, j = divmod(v, 9)
    if j in (1, 2, 3):
        return 9 * ((-i) % k) + (4-j)
    return 9 * ((1-i) % k) + j


def check(k, x, rng, special=False):
    root = 1 if x == 3 else x
    p, shapes = pattern(k, root)
    if special:
        assert root == 6
        shapes = [s.replace("S", "s") for s in shapes]
        firsts = [(5, 6, 7)]
    else:
        firsts = {0: [(0, 1, 2), (1, 0, 4)], 2: [(2, 1, 0), (1, 2, 3)],
                  3: [(3, 9, 10)], 4: [(4, 5, 6), (4, 5, 8)], 6: [(7, 6, 5)]}.get(x, [])
    assert all(len(rows) == k for rows in shapes)
    base = {(9*i + a, 9*i + b) for i in range(k) for a, b in EDGES}
    base.update((9*i + 3, 9*((i+1) % k)) for i in range(k))
    b_side = {9*i + v for i in range(k) for v in (0, 2, 5, 7)}
    if x == 3:
        assert reflected(1, k) == 3
        assert {reflected(v, k) for v in b_side} == b_side
        assert {frozenset(reflected(v, k) for v in e) for e in base} == {
            frozenset(e) for e in base
        }

    plays, slots = [], []
    for j, rows in enumerate(shapes):
        seq, suffix = join(rows, j == 0)
        if j == 0:
            q = suffix
            assert set(q) == {9*i+v for i in range(1, p+1) for v in (2, 7)}
            assert all(triple == (v-1, v, v+1) for v, triple in q.items())
        plays.append(seq)
        full = seq + list(suffix.values())
        assert len(full) == 6*k - 3 + special - (0, (p+1)//2, p//2)[j]
        end = replay(9*k, root, full, base)
        assert end == {9*i+int(z) for i, c in enumerate(rows) for z in ROWS[c][3]}
        slots.append(end & b_side)

    assert not slots[0] and slots[1].isdisjoint(slots[2])
    assert (slots[1] | slots[2]) <= set(q)
    # Only these edges can be occupied at the end of play 1 or 2.
    relevant = [e for s in slots for e in combinations(sorted(s), 2)]
    masks = range(1 << len(relevant)) if k <= 6 else [
        0, (1 << len(relevant)) - 1, *(rng.getrandbits(len(relevant)) for _ in range(6))
    ]
    for mask in masks:
        extra = [e for i, e in enumerate(relevant) if (mask >> i) & 1]
        if k > 6:
            rng.shuffle(extra)
        pairs = list(match(extra))
        used = {z for e in pairs for z in e}
        short = plays[0] + [t for v, t in q.items() if v not in used]
        short += [(u, v, v+1) for u, v in pairs]
        modified = [short]
        for j in (1, 2):
            modified.append(plays[j] + [(u, v, v-1) for u, v in pairs if u in slots[j]])
        assert sum(map(len, modified)) == 3*(6*k-3+special) - p
        assert 3 * min(map(len, modified)) <= 17*k - 6 - (x >= 6) + 3*special
        edges = base | set(extra)
        count = 0
        for seq, s in zip(modified, slots):
            if x == 3:
                seq = [tuple(reflected(v, k) for v in jump) for jump in seq]
                new_edges = {(reflected(a, k), reflected(b, k)) for a, b in edges}
                s = {reflected(v, k) for v in s - used}
            else:
                new_edges = edges
                s = s - used
            end = replay(9*k, x, seq, new_edges)
            assert (end & b_side) == s
            count = max(count, len(end))
            for move in firsts:
                assert set(seq[0]) == set(move[:2])
                game = [move] + seq[1:]
                assert replay(9*k, x, game, new_edges, move[-1]) == end
        assert 3*count >= 10*k + (4 if x == 6 and not special else 1)
    return len(masks)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    check_rows()
    rng = Random(32013)
    for first, last in ((3, 6), (7, 32)):
        count = sum(check(k, x, rng) for k in range(first, last+1) for x in range(9))
        extra = sum(check(k, 6, rng, True) for k in range(first, last+1))
        print(first, last, count, "triples", extra, "special")
