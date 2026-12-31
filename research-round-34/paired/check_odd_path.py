"""Two opposite traversals of an even number of vertices. Python 3.12."""

from functools import cache
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_paired_core import (DUAL, FLAGS, LOW, N, TOP, WORDS, add_child,
                               children, closure, decode, encode, make_pair,
                               minimal, operation, use)

START = ("D", "U")
END = ("D", "U", "")
INTERNAL = tuple(product(START, START))
LEFT = tuple(product(START, END))
RIGHT = tuple(product(END, START))


@cache
def finish(s, a, b, end):
    """Best number of pegs on one edge after the opening. -1 means impossible."""
    if not (a or b or end):
        return s.bit_count()
    high = -1
    if a:
        for t in use(s, 1, DUAL[a[0]]):
            high = max(high, finish(t, a[1:], b, end))
    if b:
        for t in use(s, 2, DUAL[b[0]]):
            high = max(high, finish(t, a, b[1:], end))
    if end:
        for t in use(s, 2, DUAL[end]):
            high = max(high, finish(t, a, b, ""))
        if s & 2 and end == "D" and b.startswith("C"):
            high = max(high, finish(s ^ 2, a, b[1:], ""))
    return high


@cache
def best(start, end, a, b):
    # The first event is explicitly the opening, with no preceding local steps.
    high = max(finish(t, a, b, end) for t in use(3, 1, start))
    if start == "U" and a.startswith("D"):
        high = max(high, finish(2, a[1:], b, end))
    return high


@cache
def choices(start, end):
    return tuple(tuple(best(start, end, a, b) for b in WORDS) for a in WORDS)


def transition(left, right, x, y):
    i, k = left
    m, j = right
    first = choices(i, m)
    second = choices(j, k)
    for a, b in decode(x):
        for c, d in decode(y):
            p, q = first[a][c], second[d][b]
            if p >= 0 and q >= 0 and p + q >= 1:
                return True
    return False


def retain(matrices):
    out = []
    for mat in sorted(set(matrices), key=lambda m: sum(row.bit_count() for row in m)):
        assert any(mat)
        if not any(all(a & b == a for a, b in zip(prev, mat, strict=True))
                   for prev in out):
            out.append(mat)
    return sorted(out)


def multiply(a, b):
    result = []
    for row in a:
        assert 0 <= row < 1 << len(b)
        mask = 0
        for j, bits in enumerate(b):
            if row & (1 << j):
                mask |= bits
        result.append(mask)
    return tuple(result)


def path(groups):
    def local(left, right):
        return retain(tuple(sum(1 << h for h, col in enumerate(right)
                                if transition(row, col, x, y)) for row in left)
                      for x, y in product(groups, repeat=2))

    mid = local(INTERNAL, INTERNAL)
    left = local(LEFT, INTERNAL)
    right = local(INTERNAL, RIGHT)
    single = local(LEFT, RIGHT)
    print("internal, left, right, single", len(mid), len(left), len(right), len(single))
    all_mid = mid
    while True:
        extra = [multiply(a, b) for a, b in product(all_mid, mid)]
        new = retain(all_mid + extra)
        print("internal closure", len(new))
        if new == all_mid:
            break
        all_mid = new
    two = [multiply(a, b) for a, b in product(left, right)]
    more = [multiply(multiply(a, b), c) for a, b, c in product(left, all_mid, right)]
    return retain(single + two + more)


def check(directory, groups, matrices):
    assert LOW == ("", "D", "U", "UC", "UL", "UCU") and TOP == ("D", "U", "UC")
    view = encode((i, j) for i in range(N) for j in range(N)
                  if WORDS[i] in LOW and WORDS[j] in LOW)
    short = minimal(g & view for g in groups)
    # One specified port has at least one matching edge as a child. Add it last.
    edges = minimal(operation(make_pair, x, y) for x, y in product(groups, repeat=2))
    special = minimal(operation(add_child, g, p) & view for g, p in product(groups, edges))
    print("projected groups, matrices", len(short), len(matrices), flush=True)
    print("specified port", len(special), flush=True)
    lines = [f"{len(short)} {len(special)} {len(matrices)}"]
    for g in short + special:
        pairs = decode(g)
        items = [LOW.index(WORDS[u]) for pair in pairs for u in pair]
        lines.append(" ".join(map(str, [len(pairs)] + items)))
    for matrix in matrices:
        assert len(matrix) == 6 and all(0 <= row < 64 for row in matrix)
        lines.append(" ".join(map(str, matrix)))
    exe = directory / "center"
    run(["c++", *FLAGS, Path(__file__).with_suffix(".cpp"), "-o", exe], check=True)
    run([exe], input="\n".join(lines) + "\n", text=True, check=True)


def main():
    assert __debug__
    with TemporaryDirectory() as temp:
        directory = Path(temp)
        groups = closure(children(directory))
        check(directory, groups, path(groups))


if __name__ == "__main__":
    main()
