"""Six root words, arbitrary lists of arms and all inputs through twelve vertices."""

from functools import cache
from itertools import product
import sys

from check_clique_products_small import EIGHT, family, check, roots, tree
from check_rank_three_small import WORDS


SIX = ("D", "U", "DD", "DL", "DU", "UC")
COLS = tuple(1+2*WORDS.index(w) for w in SIX)
STAR_U = 2+2*WORDS.index("U")


@cache
def extra(words, full):
    """Extra paid moves beyond those counted in the projected arm plays."""
    if not words:
        return int(full)  # clear a remaining peg at the root
    cost = 100
    for j, w in enumerate(words):
        if j and w == words[j-1]:
            continue
        rest = list(words)
        rest[j] = w[1:]

        def short():
            return tuple(sorted(filter(bool, rest)))

        # To take U we may have to clear an occupied root. A single
        # arm C is paid as L of the root. Free fills are implicit.
        penalty = int(full and w[0] == "U") + int(w[0] == "C")
        cost = min(cost, penalty+extra(short(), w[0] == "U"))
        if w[0] == "D":
            for k, fill in enumerate(words):
                if k != j and fill[0] == "C":
                    rest[k] = fill[1:]
                    cost = min(cost, extra(short(), False))
                    rest[k] = fill
    return cost


def fee(roles):
    words = tuple(sorted(SIX[i] for i in roles))
    return 5*(extra(words, True) +
              sum(w.count("C")+w.count("L")-w.count("U") for w in words))


FEES = tuple(fee((i,)) for i in range(6))
assert FEES == (0, 5, 0, 5, 0, 10)


def project(row):
    return row[0], tuple(row[i] for i in COLS)


def score(row):
    return max(a-b for a, b in zip(project(row)[1], FEES))


def lower(a, b):
    return a[0] == b[0] and all(x <= y for x, y in zip(a[1], b[1]))


def minimal(rows):
    keep = []
    for r in rows:
        p = project(r)
        if any(lower(q, p) for q in keep):
            continue
        keep = [q for q in keep if not lower(p, q)]
        keep.append(p)
    return sorted(keep)


def groups(rows):
    # Each singleton already has a score >= -4, possibly by first
    # acting before the exterior play. Multi-arm tests only use ordinary
    # words at the end of the exterior play.
    last = {(i,) for i in range(len(rows))}
    print("singletons", len(last))
    for k in range(2, 6):
        active = {i for t in last for i in t}
        candidate = {v+(i,) for v in last for i in active if v[-1] <= i
                     and all(v[:j]+v[j+1:]+(i,) in last for j in range(k-1))}
        plans = [(w, fee(w)) for w in product(range(6), repeat=k)]
        last = set()
        worst = 0
        for t in candidate:
            vals = [rows[i][1] for i in t]
            best = max(sum(v[j] for v, j in zip(vals, w))-f for w, f in plans)
            if best >= 0:
                continue
            assert best >= -4
            optional = sum(rows[i][0] == 0 for i in t)
            assert optional <= (k == 2)
            last.add(t)
            worst = min(worst, best)
        print("size", k, "tested", len(candidate), "left", len(last), "worst", worst)
    assert not last


def read_rows(lines):
    n = int(next(lines))
    rows = [tuple(map(int, next(lines).split())) for _ in range(n)]
    assert rows and all(len(r) == 41 and r[0] in (0, 1) for r in rows)
    return rows


def verify(a, multi, more):
    assert len(a) == 4412 and len(multi) == 1230
    normal = [r for r in a if r[1] == -1000]
    assert len(normal) == 4411
    special = [r for r in normal if score(r) < -4]
    assert len(special) == 4
    assert all(r[0] == 1 and r[STAR_U] >= -1 for r in special)
    assert all(r[0] == 1 and -4 <= score(r) < 0 for r in more)
    assert all(score(r) >= -4 for r in multi)
    print("exceptions", sorted((score(r), r[STAR_U]) for r in special))

    cases = [r for r in normal if -4 <= score(r) < 0]
    cases.extend(r for r in special if r[STAR_U] < 0)
    groups(minimal(cases+more))

    # Repeat the bounded DFS proof, omitting all four exceptional rows.
    safe = [r for r in a if r not in special]
    lines = [str(len(safe))]+[" ".join(map(str, r)) for r in safe]
    whole = family(iter(lines), EIGHT)
    for n in range(2, 13):
        stats = [0, 0, 0]
        for shape in roots(n):
            check(*tree(shape), stats, whole)
        print(n, len(roots(n)), *stats, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    with open(sys.argv[1]) as source, open(sys.argv[2]) as second:
        a, multi = read_rows(source), read_rows(source)
        more = read_rows(second)
        assert not source.read().strip() and not second.read().strip()
    verify(a, multi, more)
