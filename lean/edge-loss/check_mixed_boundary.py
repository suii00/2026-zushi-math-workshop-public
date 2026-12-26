"""Tight boundary words for MixedFans.md, including a single initial hole."""
from collections import deque
from itertools import product

from check_binary_boundary import FULL, HOLE
from check_block_cost import moves


TREE = dict(FULL, DU=0, UD=0, UCUCU=0, UU=0, UUC=1)
INITIAL = dict(HOLE, CU=0)
STEM = [(0, 1), (1, 2), (2, 3), (1, 4)]
SQUARE = STEM + [(3, 4)]
SHORT = [(0, 1), (1, 2)]
LONG = SHORT + [(2, 3), (3, 4), (1, 5), (5, 6), (6, 7)]
SIX = SHORT + [(1, 3), (3, 4), (4, 5)]


def project(n, edges, joint, source, tables, budget):
    # source is -2 for full, -1 for local hole, or the index of a child.
    # A table maps an allowed word to a lower bound for the final root bit.
    # None accepts any nonempty word starting on the correct side.
    steps = list(moves(n, edges, joint, len(tables), "record"))
    prefixes = [None if tab is None else
                {w[:j] for w in tab for j in range(1, len(w)+1)} for tab in tables]
    full = (1 << n)-1
    holes = [1 << j for j in range(n)] if source == -1 else [0]
    todo = deque((full ^ h, int(bool(h)), "", ("",)*len(tables)) for h in holes)
    seen = set()
    result = set()
    while todo:
        state = todo.popleft()
        if state in seen:
            continue
        seen.add(state)
        mask, cost, word, sub = state
        if (word and all(sub) and all(not (mask >> a & mask >> b & 1) for a, b in edges)
                and all(tab is None or (w in tab and not (mask >> joint & 1 and tab[w]))
                        for tab, w in zip(tables, sub, strict=True))):
            result.add((word, mask & 1, cost))
        for take, fill, _, op, changes in steps:
            if mask & take != take or mask & fill:
                continue
            if op and not word and op not in ("DU" if source == -2 else "CL"):
                continue
            # Use the actual remaining move count, not the weight in moves().
            paid = int(op != "C" and not any(letter in "DUL" for _, letter in changes))
            if cost + paid > budget:
                continue
            new = list(sub)
            for i, letter in changes:
                if not new[i] and letter not in ("CL" if i == source else "DU"):
                    break
                if prefixes[i] is None:
                    new[i] = "*"
                else:
                    new[i] += letter
                    if new[i] not in prefixes[i]:
                        break
            else:
                todo.append((mask ^ take ^ fill, cost+paid, word+op, tuple(new)))
    return result, len(seen)


def arms():
    out = {(h, c): {} for h in (False, True) for c in range(4)}
    for label, n, edges, base in (("short", 3, SHORT, 1), ("long", 8, LONG, 4)):
        for h in (False, True):
            rows, size = project(n, edges, 0, -1 if h else -2, [], base+3)
            assert rows and min(c for _, _, c in rows) >= base
            for w, bit, cost in rows:
                for c in range(cost-base, 4):
                    t = out[h, c]
                    t[w] = min(t.get(w, 1), bit)
            if not h:
                for w, c in (("D", 1), ("U", 0), ("UC", 0)):
                    assert any(z == w and t == base+c for z, _, t in rows)
            print(label, "hole", int(h), size, len(rows))
    return out


def verify(label, n, edges, joint=0, children=0, arm=None):
    cases = states = 0
    recorded = [set(), set()]
    for source in ([-2, -1, 0] if children else [-2, -1]):
        for charges in product(range(4 if arm else 2), repeat=children):
            if sum(charges) + (source == -1) > 3:
                continue
            if arm:
                tables = [arm[i == source, c] for i, c in enumerate(charges)]
            else:
                tables = [None if c else INITIAL if i == source else TREE
                          for i, c in enumerate(charges)]
            rows, size = project(n, edges, joint, source, tables, 3-sum(charges))
            cases += 1
            states += size
            h = source != -2
            for w, bit, cost in rows:
                assert cost + sum(charges) == 3, (label, source, charges, w, bit, cost)
                table = (INITIAL if h else TREE) if arm else (HOLE if h else FULL)
                assert w in table and bit >= table[w], (label, source, charges, w, bit)
                recorded[h].add((w, bit))
    assert ("D", 1) in recorded[0] and ("UC", 1) in recorded[0]
    assert ("C", 1) in recorded[1]
    print(label, cases, states, *map(len, recorded))


def sizes():
    count = 0
    for k in range(2, 501):
        for a in range(k+2):
            r = max(2-a, k % 2, (k+7-2*a)//6)
            s = min(a, (k+2-2*r)//2)
            q = 6*r+2*s-2-k
            assert 0 <= r <= k and 0 <= s <= a and r+s >= 2 and 0 <= q <= 4*r
            assert 31*r+10*s-10-5*q == 5*k+r
            assert 6*(5*k+r-1) <= max(30*k, 31*k-2*a) + (4 if k <= 4 else 1)
            count += 1
    print("branch size checks", count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    small = arms()
    verify("three arms", 2, [(0, 1)], 1, 3, small)
    verify("six", 6, SIX)
    verify("square", 5, SQUARE)
    verify("join", 5, STEM, 3, 2)
    verify("join-cycle", 5, SQUARE, 3, 2)
    sizes()
