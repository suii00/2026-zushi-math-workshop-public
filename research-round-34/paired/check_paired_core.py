"""Pairs of procedures outside a five-vertex subgraph. Python 3.12."""

from functools import cache
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_fan import CHILD, FLAGS, expand, forward, interleave, simplify

WORDS = ("",) + CHILD[:16]
N = len(WORDS)
DUAL = dict(D="L", U="C", C="U", L="D")
TOP = ("D", "U", "UC")
LOW = ("", "D", "U", "UC", "UL", "UCU")
NONE = 1  # Only the pair of empty words.


def encode(pairs):
    result = 0
    for a, b in pairs:
        result |= 1 << (N * a + b)
    return result


@cache
def decode(mask):
    pairs = []
    while mask:
        k = (mask & -mask).bit_length() - 1
        pairs.append(divmod(k, N))
        mask &= mask - 1
    return tuple(pairs)


def minimal(masks):
    small = []
    for m in sorted(set(masks), key=int.bit_count):
        assert m
        if not any(s & m == s for s in small):
            small.append(m)
    return sorted(small)


def children(directory):
    code = forward()
    at = "while (step(g)) ++g;"
    assert code.count(at) == 1
    block = r"""
    assert(W==20 && words[0]=="" && missing==-1000000);
    cout<<"words";
    for(int j=1;j<W;++j) cout<<' '<<words[j];
    cout<<'\n';
    for(int type:{E,D})for(const auto& a:single[type].members) {
        cout<<"row ";
        for(int i=1;i<=16;++i)for(int j=1;j<=16;++j) {
            int k=ord[i][j], price=both(a.t[i],a.t[j]);
            if(k>=W)price=max(price,a.t[unordered_slot(k)]);
            cout<<(price>=0?'1':'0');
        }
        cout<<'\n';
    }
"""
    path = directory / "children.cpp"
    path.write_text(code.replace(at, at + block), encoding="utf-8")
    exe = path.with_suffix("")
    run(["c++", *FLAGS, path, "-o", exe], check=True)
    log = run([exe], text=True, check=True, capture_output=True).stdout
    rows = []
    assert log.count("words ") == 1 and N == 17
    for line in log.splitlines():
        if line.startswith("words "):
            assert tuple(line.split()[1:]) == CHILD
        elif line.startswith("row "):
            data = line.split()[1]
            assert len(data) == 256 and set(data) <= {"0", "1"}
            rows.append(encode((i, j) for i in range(1, N) for j in range(1, N)
                               if data[16 * (i - 1) + j - 1] == "1"))
        else:
            print(line)
    base = minimal(rows)
    print("children, minimal", len(rows), len(base), flush=True)
    return base


@cache
def combine(a, b):
    # a is the existing group. b is a single child with an actual root.
    assert a and b
    out = set()
    for long_word in expand(WORDS[b]):
        for w in interleave(WORDS[a], long_word):
            out.update(simplify(w))
    return tuple(i for i in range(1, N) if WORDS[i] in out)


@cache
def add_child(a, b, c, d):
    return encode(product(combine(a, c), combine(b, d)))


@cache
def use(s, x, c):
    # Two adjacent vertices 1 and 2.
    if c == "C":
        return () if s & x else (s | x,)
    if not s & x:
        return ()
    if c == "D":
        return (s ^ x,)
    assert c in "UL"
    return (s ^ 3,) if (s == 3) == (c == "U") else ()


@cache
def pegs(s, top, left, right):
    if not (top or left or right):
        return s.bit_count()
    best = -1
    # The neighbour for U or L above may be in the group at vertex 1.
    if top and left and s & 1 and top[0] + left[0] in ("UD", "LC"):
        best = pegs(s ^ 1, top[1:], left[1:], right)
    if top:
        for t in use(s, 1, top[0]):
            best = max(best, pegs(t, top[1:], left, right))
    if left:
        for t in use(s, 1, DUAL[left[0]]):
            best = max(best, pegs(t, top, left[1:], right))
    if right:
        for t in use(s, 2, DUAL[right[0]]):
            best = max(best, pegs(t, top, left, right[1:]))
    return best


@cache
def possible(i, j, need):
    return tuple(k for k in range(1, N)
                 if pegs(3, WORDS[k], WORDS[i], WORDS[j]) >= need)


@cache
def make_pair(a, b, c, d):
    return (encode(product(possible(a, c, 1), possible(b, d, 0))) |
            encode(product(possible(a, c, 0), possible(b, d, 1))))


@cache
def operation(rule, left, right):
    if rule == add_child and left == NONE:
        return right
    result = 0
    for a, b in decode(left):
        for c, d in decode(right):
            result |= rule(a, b, c, d)
    return result


def closure(base):
    groups = base
    while True:
        sides = [NONE] + groups
        pairs = minimal(operation(make_pair, x, y) for x, y in product(sides, repeat=2))
        branches = minimal(pairs + base)
        added = [operation(add_child, x, y) for x, y in product(sides, branches)]
        new = minimal(groups + added)
        print("groups, pairs, branches, new", len(groups), len(pairs), len(branches),
              len(new), flush=True)
        if groups == new:
            return sides
        groups = new


def solve_on(edges):
    neighbors = [[] for _ in range(5)]
    for i, j in edges:
        neighbors[i].append(j)
        neighbors[j].append(i)

    @cache
    def act(s, i, c):
        x = 1 << i
        if c == "C":
            return () if s & x else (s | x,)
        if not s & x:
            return ()
        if c == "D":
            return (s ^ x,)
        assert c in "UL"
        return tuple(s ^ x ^ (1 << j) for j in neighbors[i]
                     if bool(s & (1 << j)) == (c == "U"))

    @cache
    def jumps(s):
        return tuple(t | (1 << j) for i in range(5) for t in act(s, i, "U")
                     for j in neighbors[i] if not s & (1 << j))

    @cache
    def best(s, top, lower):
        if not top and not any(lower):
            return 0 < s < 31
        if top:
            for t in act(s, 0, top[0]):
                if best(t, top[1:], lower):
                    return True
        for i, w in enumerate(lower):
            if w:
                for t in act(s, i, DUAL[w[0]]):
                    if best(t, top, lower[:i] + (w[1:],) + lower[i + 1:]):
                        return True
        return any(best(t, top, lower) for t in jumps(s))

    good = {(top, low) for top in TOP for low in product(LOW, repeat=5)
            if best(31, top, low)}
    best.cache_clear()
    return good


def center(groups):
    view = encode((i, j) for i in range(N) for j in range(N)
                  if WORDS[i] in LOW and WORDS[j] in LOW)
    short = minimal(g & view for g in groups)
    options = [tuple((WORDS[i], WORDS[j]) for i, j in decode(group)) for group in short]
    good = set.intersection(
        solve_on(((0, 1), (1, 2), (2, 3), (3, 4), (4, 0))),
        solve_on(((0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0))),
        solve_on(((0, 1), (1, 2), (2, 0), (1, 3), (3, 4), (4, 1))))
    print("projected groups, common words", len(short), len(good), flush=True)
    for top in TOP:
        count = 0
        for pattern in product(options, repeat=5):
            for selection in product(*pattern):
                a, b = zip(*selection, strict=True)
                if (top, a) in good and (top, b) in good:
                    break
            else:
                raise AssertionError((top, pattern))
            count += 1
        print("top, products", top, count, flush=True)


def main():
    assert __debug__
    with TemporaryDirectory() as temp:
        base = children(Path(temp))
    center(closure(base))


if __name__ == "__main__":
    main()
