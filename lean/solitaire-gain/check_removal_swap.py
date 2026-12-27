"""Swap two batches of removals, preserving every ordinary jump, even its direction."""

from collections import Counter
from itertools import combinations, product


def exchange(start, a, moves, b):
    """Bit sets. The input trace is known to be legal. Return the new trace."""
    need = b
    tagged = []
    for take, put in reversed(moves):
        assert put.bit_count() == 1 and take & put == take & need == 0
        absorbed = bool(need & put)
        tagged.append((take, put, absorbed))
        if absorbed:
            need = (need ^ put) | take
    assert not (need & a) and need & start == need
    now = start
    left, middle, right = [], [], []
    for take, put, absorbed in reversed(tagged):
        action = (take, put)
        if not absorbed:
            right.append(action)
        elif now & put:
            middle.append(action)
        else:
            assert now & take == take
            now ^= take | put
            left.append(action)
    return left + ["B"] + middle[::-1] + ["A"] + right


def subset(mask):
    while mask:
        yield mask
        mask = (mask-1) & mask


def members(mask):
    return frozenset(i for i in range(mask.bit_length()) if mask >> i & 1)


def replay(start, a, b, moves):
    """Independent replay on sets. Check inputs, targets and the two labelled batches."""
    s = members(start)
    labels = ""
    jumps = []
    for action in moves:
        if isinstance(action, str):
            labels += action
            need = members({"A": a, "B": b}[action])
            assert need <= s
            s -= need
        else:
            take, put = map(members, action)
            assert take <= s and put.isdisjoint(s)
            s = (s - take) | put
            jumps.append(action)
    return s, labels, Counter(jumps)


def exhaustive(n):
    # All jump triples on n sites, all nonempty batches (possibly overlapping).
    count = 0
    full = (1 << n)-1
    legal = []
    for m in range(full+1):
        legal.append([(1 << x | 1 << y, 1 << z) for x, y in combinations(members(m), 2)
                      for z in members(full ^ m)])

    def extend(start, a, pos, seq):
        nonlocal count
        for b in subset(pos):
            swapped = exchange(start, a, seq, b)
            end, labels, real = replay(start, a, b, swapped)
            assert end == members(pos ^ b) and labels == "BA" and real == Counter(seq)
            count += 1
        for take, put in legal[pos]:
            extend(start, a, pos ^ take ^ put, seq+[(take, put)])

    for start in range(full+1):
        for a in subset(start):
            extend(start, a, start ^ a, [])
    print("sites", n, "traces", count)


def local():
    # For one step, each site belongs to at most one of the input and output.
    checked = 0
    for mask in range(32):
        for c in range(5):
            for p in range(32):
                if p >> c & 1 or p & mask != p:
                    continue
                for b in range(32):
                    if b & p:
                        continue
                    if b >> c & 1:
                        alt = [(p, 1 << c), "B"]
                        if mask >> c & 1:
                            alt.reverse()
                        if (b ^ (1 << c)) & mask != b ^ (1 << c):
                            continue
                        target = mask ^ p ^ b ^ (1 << c)
                    else:
                        if mask >> c & 1 or b & mask != b:
                            continue
                        alt = ["B", (p, 1 << c)]
                        target = (mask ^ p ^ b) | (1 << c)
                    assert replay(mask, 0, b, alt)[0] == members(target)
                    checked += 1
    print("local", checked)


def examples():
    # The full path 2-1-0-3. Separate removals reach the empty board.
    seq = [(6, 1), (9, 2)]
    assert replay(15, 1, 2, ["A", *seq, "B"])[0] == frozenset()
    assert replay(15, 1, 2, exchange(15, 1, seq, 2))[0] == frozenset()
    # Even on the same path, removing the middle pair together leaves isolated ends.
    assert replay(15, 3, 0, ["A"])[0] == {2, 3}

    # Seven sites. D then U is possible, but no U as the very first step works.
    edges = [(0, 1), (1, 2), (2, 3), (1, 4), (0, 5), (5, 6)]
    e = set(edges) | {(y, x) for x, y in edges}
    triples = [(1 << i | 1 << j, 1 << k) for i, j, k in product(range(7), repeat=3)
               if (i, j) in e and (j, k) in e and i != k]
    start, a, b = 123, 1, 3
    steps = [(18, 4), (12, 2), (96, 1)]
    assert all(m in triples for m in steps)
    assert not replay(start, a, b, ["A", *steps, "B"])[0]
    alt = exchange(start, a, steps, b)
    assert not replay(start, a, b, alt)[0]
    todo = [(start ^ u, True) for u in (3, 33)]
    seen = set()
    while todo:
        s, due = todo.pop()
        if (s, due) in seen:
            continue
        seen.add((s, due))
        if due and s & 1:
            todo.append((s ^ 1, False))
        for take, put in triples:
            if s & (take | put) == take:
                todo.append((s ^ take ^ put, due))
    assert (0, False) not in seen
    print("path and early U checked", len(seen))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    local()
    for size in range(2, 8):
        exhaustive(size)
    examples()
