"""Finite lower bounds for the recursive components of BlockCost.md.

Only the five (or two or eight) local vertices are stored as a peg mask.
The children may run any word starting in D or U. Their terminal costs
are bounded by the induction hypothesis, with no bound on word length.
"""

from heapq import heappop, heappush
from itertools import combinations

# The three records are small integers. Zero always stands for the empty word.
# For the eight-vertex child, retain prefixes of the E=0 words, then just
# the parity of D+U. For a recursive child, distinguish D, U, DU, UD,
# then retain the parity and the presence of U and L.
SMALL = ("", "D", "U", "DC", "DL", "UC")
SPECIAL = ("", "D", "U", "DU", "UD")


def advance(kind, q, op):
    if kind == "game":
        return 1
    prefix = SMALL if kind == "arm" else SPECIAL
    if q < len(prefix):
        word = prefix[q]
        if word + op in prefix:
            return prefix.index(word + op)
        flags = (word.count("D") + word.count("U")) % 2
        if kind == "record":
            flags |= 2 * ("U" in word) | 4 * ("L" in word)
    else:
        flags = q - len(prefix)
    flags ^= int(op in "DU")
    if kind == "record":
        flags |= 2 * (op == "U") | 4 * (op == "L")
    return len(prefix) + flags


def required(kind, q, peg):
    assert q
    if kind == "game":
        return 1
    if kind == "arm":
        if q < len(SMALL):
            return int(SMALL[q] in ("DC", "UC") and not peg) * 2
        return 1 if (q - len(SMALL)) % 2 == 0 else 2
    if q < len(SPECIAL):
        if SPECIAL[q] == "D":
            return 0 if peg else 2
        if SPECIAL[q] == "U":
            return 2
        return 3 if peg else 1
    flags = q - len(SPECIAL)
    odd, has_u, has_l = flags & 1, flags & 2, flags & 4
    if has_u or (odd and not has_l):
        return 3 - odd
    return 1 - odd


def moves(n, edges, joint, children, kind):
    # Occupied bits to consume, empty bits to fill, cost, outer letter,
    # and child letters. Root = 0. The joint is distinct from the root.
    nbr = [[] for _ in range(n)]
    for i, j in edges:
        nbr[i].append(j)
        nbr[j].append(i)
    for b in range(n):
        for i, j in combinations(nbr[b], 2):
            for a, c in ((i, j), (j, i)):
                yield (1 << a) | (1 << b), 1 << c, 1, "", ()
    game = kind == "game"
    yield 0, 1, 1, "C", ()
    yield 1, 0, int(game), "D", ()
    for y in nbr[0]:
        yield 1 | (1 << y), 0, int(not game), "U", ()
        yield 1, 1 << y, 2 * int(game), "L", ()
    for i in range(children):
        assert joint != 0
        v = 1 << joint
        yield 0, v, 0, "", ((i, "U"),)
        yield v, 0, 1, "", ((i, "L"),)
        for z in nbr[joint]:
            yield v | (1 << z), 0, 0, "", ((i, "C"),)
            yield v, 1 << z, 1, "", ((i, "D"),)
        for j in range(children):
            if i != j:
                yield v, 0, 0, "", ((i, "D"), (j, "C"))


def check(label, n, edges, joint, children, child_kind, b, kind):
    steps = list(moves(n, edges, joint, children, kind))
    start = ((1 << n) - 1, 0, (0,) * children)
    dist = {start: 0}
    heap = [(0, start)]
    tests = arcs = 0
    minimum = None
    while heap:
        d, state = heappop(heap)
        if d != dist[state]:
            continue
        mask, word, sub = state
        if word and all(sub) and all(not (mask >> i & mask >> j & 1) for i, j in edges):
            # If the joint is occupied, each child root must be empty.
            allowed = (0,) if mask >> joint & 1 else (0, 1)
            extra = sum(min(required(child_kind, q, r) for r in allowed) for q in sub)
            score = b - n - mask.bit_count() + d + extra
            gap = score - required(kind, word, mask & 1)
            assert gap >= 0, (label, kind, gap, state)
            minimum = gap if minimum is None else min(minimum, gap)
            tests += 1
        for take, put, cost, op, updates in steps:
            if mask & take != take or mask & put:
                continue
            if any(not sub[i] and letter not in "DU" for i, letter in updates):
                continue
            records = list(sub)
            for i, letter in updates:
                records[i] = advance(child_kind, records[i], letter)
            w = advance(kind, word, op) if op else word
            successor = (mask ^ take ^ put, w, tuple(sorted(records)))
            arcs += 1
            if successor not in dist or d + cost < dist[successor]:
                dist[successor] = d + cost
                heappush(heap, (d + cost, successor))
    assert tests and minimum == 0
    print(label, kind, len(dist), arcs, tests, minimum)


def main():
    arm = [(0, 1), (1, 2), (2, 3), (3, 4), (1, 5), (5, 6), (6, 7)]
    stem = [(0, 1), (1, 2), (2, 3), (1, 4)]
    cycle = stem + [(3, 4)]
    check("P", 8, arm, 0, 0, None, 7, "arm")
    for kind in ("record", "game"):
        check("Q", 5, cycle, 0, 0, None, 5, kind)
        check("T", 2, [(0, 1)], 1, 3, "arm", 2, kind)
        check("join", 5, stem, 3, 2, "record", 3, kind)
        check("join-cycle", 5, cycle, 3, 2, "record", 3, kind)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
