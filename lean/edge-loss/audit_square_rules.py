"""Regenerate the direct square rules from jumps. Read export_square_rules on stdin."""
from collections import defaultdict
from itertools import permutations, product
import sys


WORDS = ("", "D", "U", "DC", "DD", "DL", "DU", "UC", "UD", "UL", "DLC",
         "UCC", "UCD", "UCL", "UCU", "UCUC", "DDD", "DUC", "DLL")
INDEX = {w: i for i, w in enumerate(WORDS)}
PREFIX = {w[:i] for w in WORDS for i in range(len(w)+1)}
DELTA = {(0, 0): "", (1, 0): "C", (-1, 0): "D", (-1, -1): "U", (-1, 1): "L"}
# The individual slots have indices 2*i and 2*i+1 (root empty).
PAIRS = [(2, 5), (2, 14), (2, 29), (5, 8), (5, 10), (5, 11)]
MISSING = -1000


def square(side):
    # Bare vertices 0 (parent) and 1. Child roots 2 and 3.
    if side:
        return {(0, 1), (1, 2), (2, 3), (0, 3)}
    return {(0, 2), (0, 3), (1, 2), (1, 3)}


def independent(pegs, edges):
    return all(u not in pegs or v not in pegs for u, v in edges)


def events(side):
    edges = square(side) | {(2, 4), (3, 5)}
    both = edges | {(j, i) for i, j in edges}
    jumps = [(a, b, c) for a, b, c in permutations(range(6), 3)
             if (a, b) in both and (b, c) in both]
    out = [set() for _ in range(4)]
    for state in range(64):
        pegs = {i for i in range(6) if state >> i & 1}

        def emit(post, action):
            def letter(root):
                return DELTA[tuple(int(i in post) - int(i in pegs)
                                   for i in (root, root+2))]
            assert action or letter(2) or letter(3)
            dest = sum(1 << i for i in post if i < 2)
            out[state & 3].add((dest, action, letter(2), letter(3)))

        if 0 in pegs:
            emit(pegs-{0}, "D")
            for i in range(4):
                if (0, i) in both:
                    emit(pegs ^ {0, i}, "U" if i in pegs else "L")
        else:
            emit(pegs | {0}, "C")
        for a, b, c in jumps:
            if a in pegs and b in pegs and c not in pegs:
                emit((pegs-{a, b}) | {c}, "")
    return out


def rules(side):
    arcs = events(side)
    states = {(3, "", "", "")}
    todo = list(states)
    best = defaultdict(lambda: -1)
    while todo:
        bits, parent, left, right = todo.pop()
        for dest, a, b, c in arcs[bits]:
            successor = (dest, parent+a, left+b, right+c)
            if successor not in states and all(w in PREFIX for w in successor[1:]):
                todo.append(successor)
                states.add(successor)
        if not all(w in INDEX for w in (parent, left, right)):
            continue
        for x, y, z in product(range(2), repeat=3):
            if x and bits & 1:
                continue
            # An unrestricted input has to be safe even with its root occupied.
            final = {i for i in range(2) if bits >> i & 1}
            if not y:
                final.add(2)
            if not z:
                final.add(3)
            if not independent(final, square(side)):
                continue
            key = 2*INDEX[parent]+x, 2*INDEX[left]+y, 2*INDEX[right]+z
            best[key] = max(best[key], 13*bits.bit_count())
    return len(states), dict(best)


def correction(side, mask):
    # A child whose bit is set loses one if we forbid its root.
    options = []
    for pattern in range(16):
        selected = {i for i in range(4) if pattern >> i & 1}
        if not independent(selected, square(side)):
            continue
        loss = sum(mask >> (i-2) & 1 for i in (2, 3) if i not in selected)
        options.append((len(selected & {0, 1}) - loss, 0 in selected))
    gain = max(value for value, _ in options)
    without = max(value for value, root in options if not root)
    return gain - without, 4 - 13*gain


def basis(best, side, mask, i, j):
    bit, shift = correction(side, mask)
    residue = (i + j + 4) % 26
    ceiling = 13 + residue % 13
    raw = [best[k, i, j] + shift if (k, i, j) in best else MISSING for k in range(40)]
    raw.extend(raw[x] + raw[y] for x, y in PAIRS)
    result = [bit, residue]
    for k, value in enumerate(raw):
        scale = 1 + (k >= 40)
        result.append(MISSING if value < -42*scale else min(value, ceiling*scale))
    return result


def main():
    expected = [rules(side) for side in range(2)]
    seen = set()
    exported = [{}, {}]
    pairs = set()
    for line in sys.stdin:
        kind, *row = line.split()
        if kind == "word":
            i, w = row
            assert 0 <= int(i) < len(WORDS) and int(i) not in seen
            assert w == (WORDS[int(i)] or "-")
            seen.add(int(i))
        elif kind == "rule":
            side, k, i, j, score = map(int, row)
            assert side in (0, 1) and (k, i, j) not in exported[side]
            exported[side][k, i, j] = score
        else:
            assert kind == "pair"
            side, mask, i, j, *data = map(int, row)
            key = side, mask, i, j
            assert key not in pairs
            pairs.add(key)
            assert data == basis(expected[side][1], *key), key
    assert seen == set(range(19))
    assert pairs == set(product(range(2), range(4), range(38), range(38)))
    for side, (states, best) in enumerate(expected):
        assert best == exported[side], list(best.items() ^ exported[side].items())[:3]
        print("adjacent", side, "states", states, "rules", len(best))
    print("single-entry pairs", len(pairs))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    main()
