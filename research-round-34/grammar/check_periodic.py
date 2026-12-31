"""Finite checks for Periodic.md. Run from the repository root on Python 3.12."""

from itertools import permutations, product
from typing import NamedTuple


class Symbol(NamedTuple):
    word: str
    tag: int = 0
    children: tuple = ()


def merge(row, ends, tag):
    """Each element in ends gives a nonempty block's exclusive right endpoint."""
    ans = []
    start = 0
    for end in ends:
        block = row[start:end]
        assert block
        if len(block) == 1:
            ans.append(block[0])
        else:
            ans.append(Symbol("".join(x.word for x in block), tag, block))
        start = end
    assert start == len(row)
    return tuple(ans)


def replay_on_circle(target, history):
    """Preserve the origin. Test *every* possible circular cut, including the seam."""
    row = tuple(map(Symbol, target.word))
    for tag, threshold, rank in history:
        active = [len(x.word) <= threshold for x in row]
        if rank is not None:
            assert all(x in rank for x, on in zip(row, active) if on)
        cuts = []
        for i in range(len(row)):
            # Test the boundary *before* i on a circle.
            if not active[i-1] or not active[i]:
                cuts.append(i)
            elif rank is None:
                if row[i-1] != row[i]:
                    cuts.append(i)
            else:
                left = row[(i-2) % len(row)]
                if rank.get(left, -1) > rank[row[i-1]] < rank[row[i]]:
                    cuts.append(i)
        assert cuts and cuts[0] == 0
        row = merge(row, cuts[1:] + [len(row)], tag)
    assert row == (target,)


def check_word(word, tagged, exhaustive):
    totals = [0, 0, 0]

    def visit(row, step, seen, history):
        if len(row) == 1:
            totals[0] += 1
            return
        threshold = 4**step // 3**step
        assert threshold <= 8 * len(word)
        tag = step + 1 if tagged else 1
        # A linear scan of the finite string, ending a maximal run at a time.
        ends = []
        seen = seen.copy()
        i = 0
        while i < len(row):
            x = row[i]
            j = i + 1
            if len(x.word) <= threshold:
                while j < len(row) and row[j] == x:
                    j += 1
            if j > i+1:
                totals[1] += 1
                if j == i+2:
                    totals[2] += 1
                u = x.word
                rotations = {u[t:] + u[:t] for t in range(len(u))}
                assert len(rotations) == len(u)
                assert seen.setdefault(min(rotations), (step, x)) == (step, x)
                replay_on_circle(x, history)
            ends.append(j)
            i = j
        mid = merge(row, ends, tag)
        active = tuple(dict.fromkeys(x for x in mid if len(x.word) <= threshold))
        orders = permutations(active) if exhaustive else [active]
        for order in orders:
            rank = {x: i for i, x in enumerate(order)}
            # Work on maximal active intervals, separately from circular replay.
            ends = []
            i = 0
            while i < len(mid):
                j = i + 1
                if mid[i] in rank:
                    while j < len(mid) and mid[j] in rank:
                        j += 1
                    for q in range(i+1, j-1):
                        if rank[mid[q-1]] > rank[mid[q]] < rank[mid[q+1]]:
                            ends.append(q+1)
                ends.append(j)
                i = j
            out = merge(mid, ends, -tag)
            visit(out, step+1, seen,
                  history + [(tag, threshold, None), (-tag, threshold, rank)])

    visit(tuple(map(Symbol, word)), 0, {}, [])
    return totals


def main():
    assert __debug__
    for tagged in (False, True):
        for alphabet, limit in (("01", 10), ("012", 7)):
            totals = [0, 0, 0]
            count = 0
            for length in range(1, limit+1):
                for letters in product(alphabet, repeat=length):
                    values = check_word("".join(letters), tagged, True)
                    totals = [x+y for x, y in zip(totals, values)]
                    count += 1
            print("tagged", int(tagged), "alphabet", len(alphabet),
                  "length", limit, "words", count, "counts", *totals)
        words = ["ababaababa", "abaaababb", "a", "abacaba", "abac", "aabc"]
        text = "#".join((u[i:]+u[:i])*64 for u in words for i in range(len(u)))
        print("rotations", int(tagged), len(text), *check_word(text, tagged, False))


if __name__ == "__main__":
    main()
