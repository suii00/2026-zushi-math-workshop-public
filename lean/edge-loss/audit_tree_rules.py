"""Derive the tree rules from local actions. Read export_tree_optimal output on stdin."""

import sys
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product

WORDS = ("", *"D U DC DD DL DU UC UD UL DLC UCC UCD UCL UCU UCUC DDD DUC DLL".split())
SAVE = "D,U_ D,UC D,UCU_ U_,DD U_,DL U_,DL_".split()


def cost(w):
    return 31 * (w.count("C") + w.count("L") - w.count("U"))


def index(w):
    return 2 * WORDS.index(w.rstrip("_")) + int(w.endswith("_"))


def effect(letter):
    # The first bit is the root, the second is a neighbour.
    if letter == "C":
        return {(0, k): (1, k) for k in (0, 1)}
    if letter == "D":
        return {(1, k): (0, k) for k in (0, 1)}
    if letter == "L":
        return {(1, 0): (0, 1)}
    if letter == "U":
        return {(1, 1): (0, 0)}
    raise AssertionError(letter)


def compatible():
    # For u-x-y-v, record the domain and output of every jump across x-y.
    effects = {}
    for i in (0, 1):
        for a, b, c in [(i, i+1, i+2), (i+2, i+1, i)]:
            table = {}
            for s in product((0, 1), repeat=4):
                if (s[a], s[b], s[c]) == (1, 1, 0):
                    table[s] = tuple(k ^ (j in (a, b, c)) for j, k in enumerate(s))
            effects[tuple(sorted(table.items()))] = ""
    for letter in "UL":
        table = {}
        for s in product((0, 1), repeat=4):
            if s[1:3] in effect(letter):
                table[s] = s[:1] + effect(letter)[s[1:3]] + s[-1:]
        effects[tuple(sorted(table.items()))] = letter

    # Compare with the actions on the two separate rooted pieces.
    pairs = {}
    for a, b in product("CDUL", repeat=2):
        table = {}
        for (x, u), (x1, u1) in effect(a).items():
            for (y, v), (y1, v1) in effect(b).items():
                table[u, x, y, v] = (u1, x1, y1, v1)
        key = tuple(sorted(table.items()))
        if key in effects:
            pairs[a, b] = effects[key]
    assert len(effects) == len(pairs) == 6
    return pairs


def blocks(w):
    # Allow neutral pairs at the start and on both sides of each letter.
    yield "DC", True
    for c in w:
        yield ("CD" if c == "C" else "DC"), True
        yield c, False
        yield ("DC" if c == "C" else "CD"), True


def variants(limit):
    out = defaultdict(set)
    for i, w in enumerate(WORDS):
        prefixes = {""}
        for piece, repeatable in blocks(w):
            if repeatable:
                prefixes = {s + j*piece for s in prefixes
                            for j in range(1 + (limit-len(s)) // 2)}
            else:
                prefixes = {s + piece for s in prefixes if len(s) < limit}
        for p in prefixes:
            out[p].add(i)
    return out


@cache
def placements(n, m):
    return [dict(zip(place, range(m))) for place in combinations(range(n), m)]


def generate():
    pairs = compatible()
    left, right = variants(10), variants(6)
    rules = set()
    for a, inputs in left.items():
        for b, children in right.items():
            if not 0 <= len(a) - len(b) <= 4:
                continue
            for align in placements(len(a), len(b)):
                output = []
                for k, c in enumerate(a):
                    if k in align:
                        letter = pairs.get((c, b[align[k]]))
                        if letter is None:
                            break
                        output.append(letter)
                    else:
                        output.append(c)
                else:
                    w = "".join(output)
                    if w in WORDS:
                        for i, j in product(inputs, children):
                            rules.add((WORDS.index(w), i, j))
    return rules


def verify():
    triples = generate()
    assert len(triples) == 334
    singles = set()
    for out, i, j in triples:
        for empty in (0, 1):
            for a, b in [(0, 1), (1, 0)]:
                if empty and not a:
                    continue
                singles.add((2*out + empty, 2*i + a, 2*j + b))
    back = {38+k: tuple(map(index, s.split(","))) for k, s in enumerate(SAVE)}

    def decode(i, j):
        if i < 38:
            assert 0 <= i <= j < 38
            return i, j
        assert j == -1
        return back[i]

    records = Counter()
    checked = set()
    for row in sys.stdin:
        kind, *v = row.split()
        records[kind] += 1
        if kind == "S":
            checked.add(tuple(map(int, v)))
        elif kind == "P":
            z, a, b, h, k = map(int, v)
            p, q = back[z] if z >= 38 else (z, z)
            x, y = decode(a, b), decode(h, k)
            assert any((p, x[i], y[j]) in singles and (q, x[1-i], y[1-j]) in singles
                       for i, j in product((0, 1), repeat=2))
        elif kind in ("A", "T"):
            t, s, *x = map(int, v)
            assert len(x) == 44 and t in (0, 1) and s in (0, 1)
            if kind == "T":
                assert max(x[2*i] - cost(w) for i, w in enumerate(WORDS)) >= 1
    assert checked == singles
    assert records == Counter(S=1002, P=642, A=4, T=1048)
    print("word triples", len(triples), "verified", dict(records))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    verify()
