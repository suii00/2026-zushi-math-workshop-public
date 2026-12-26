"""Boundary bounds for all full binary trees, including one initial hole.

Project a play onto its first five vertices. Each child either has zero
excess and an inductive language, or is charged only one extra move and
may then use arbitrary letters after its first. Depth is unrestricted.
"""

from collections import defaultdict, deque
from itertools import product


# Minimum possible root occupation, given a word of zero excess.
FULL = {"D": 1, "U": 0, "UC": 0, "UCC": 1, "UCU": 0, "UCUC": 1}
HOLE = {"C": 1}


def transitions(edges, count):
    # Bits removed, bits added, residual cost, outer letter, child letters.
    directed = edges + [(b, a) for a, b in edges]
    for i, j in directed:
        for u, v in directed:
            if j == u and i != v:
                yield (1 << i) | (1 << j), 1 << v, 1, "", ()
    yield 0, 1, 0, "C", ()
    yield 1, 0, 1, "D", ()
    yield 3, 0, 1, "U", ()
    yield 1, 2, 1, "L", ()
    for i in range(count):
        yield 0, 16, 0, "", ((i, "U"),)
        yield 16, 0, 0, "", ((i, "L"),)
        for a, b in directed:
            if b == 4:
                yield 16, 1 << a, 0, "", ((i, "D"),)
                yield 16 | (1 << a), 0, 1, "", ((i, "C"),)
        yield 16, 0, 0, "", ((i, "D"), (1 - i, "C"))


def project(cycle, source, charges, rows):
    # source = "none", "local", or 0 (the children can be interchanged).
    count = len(charges)
    edges = [(0, 1), (1, 2), (1, 3), (3, 4)] + [(2, 4)] * cycle
    pairs = [(1 << i) | (1 << j) for i, j in edges]
    steps = list(transitions(edges, count))
    tables = [{"*": 0} if extra else HOLE if source == i else FULL
              for i, extra in enumerate(charges)]
    starts = [31 ^ (1 << i) for i in range(5)] if source == "local" else [31]
    queue = deque((mask, 0, "", ("",) * count) for mask in starts)
    seen = set()
    offset = sum(charges) + (source == "local") - 3
    while queue:
        state = queue.popleft()
        if state in seen:
            continue
        seen.add(state)
        mask, cost, word, children = state
        if (word and all(mask & p != p for p in pairs)
                and all(w in table and not (mask & 16 and table[w])
                        for w, table in zip(children, tables, strict=True))):
            excess = cost + offset
            assert excess >= 0, (state, source, charges)
            rows[source != "none", excess].add((word, mask & 1))
        for take, fill, price, op, updates in steps:
            if cost + offset + price > 2 or mask & take != take or mask & fill:
                continue
            if not word and source != "none" and op in ("D", "U"):
                continue
            new = list(children)
            for i, u in updates:
                if not new[i] and u not in ("CL" if source == i else "DU"):
                    break
                if charges[i]:
                    new[i] = "*"
                else:
                    new[i] += u
                    if not any(w.startswith(new[i]) for w in tables[i]):
                        break
            else:
                queue.append((mask ^ take ^ fill, cost + price, word + op, tuple(new)))
    return len(seen)


def main():
    rows = defaultdict(set)
    total = cases = 0
    for count, cycle in ((0, 1), (2, 0), (2, 1)):
        for source in (("none", "local", 0) if count else ("none", "local")):
            for charges in product((0, 1), repeat=count):
                total += project(cycle, source, charges, rows)
                cases += 1
    print("cases", cases, "states", total)
    for hole, table in enumerate((FULL, HOLE)):
        for a in range(3):
            result = rows[hole, a]
            assert result
            if a == 0:
                assert {w: min(bit for u, bit in result if u == w)
                        for w, _ in result} == table
            gains = defaultdict(list)
            for word, bit in result:
                c, d, u, l = map(word.count, "CDUL")
                gain = c - u + l - a
                if not hole:
                    assert gain <= 1
                    if a <= 1 and gain >= 0:
                        assert c - d >= (-1 if gain == 0 else 0)
                else:
                    assert gain <= 2
                    if gain >= 1:
                        assert c - d >= gain
                if a == 0 and gain == 1:
                    assert bit
                gains[gain].append(c - d)
            print("hole", hole, "a", a, "words", len({w for w, _ in result}),
                  "pairs", len(result), "max gain", max(gains),
                  "min C-D", [(g, min(gains[g])) for g in sorted(gains) if g >= 0])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
