"""One independent vertex joining components covered by cycles, Problem 13."""
from functools import cache
from itertools import product
import check_long_cycles as c

NORMAL = c.TABLES
EVEN, ODD, IW = c.options(0), c.options(1), c.wire_options(0)
EXTRA = (
    ((0, -5, 0, -1000, 0), (4, -6, -1, -1000, -1),
     (-1, -1, 4, -1000, 4), (8, -2, 3, -1000, -2), (2, -3, 2, -1000, 2)),
    ((3, 8, 8, -7, 3),),
)
SPECIAL = [((0, j),) for j in range(4, 9)] + [((1, 5),)]
Z = SPECIAL[-1]
PAIRS = [((1, j), Z[0]) for j in range(5)]
BASE = tuple(tuple(tuple(v-3 for v in row) for row in t) for t in NORMAL)
GOAL = tuple(BASE[i] + EXTRA[i] for i in range(2))


def gap(rows, scores):
    return min(max(v - s for v, s in zip(row, scores)) for row in rows)


def hub(group):
    choices = [c.WORDS[0]] + [c.WORDS[1]] * len(group)
    rules = [(1, 0, ((0, "D"),)), (0, 1, ((0, "C"),))]
    for j in range(1, len(group)+1):
        rules += [(0, 1, ((j, "U"),)), (1, 0, ((j, "L"),)),
                  (1, 0, ((0, "U"), (j, "D"))), (1, 0, ((0, "L"), (j, "C")))]
        for k in range(1, len(group)+1):
            if k != j:
                rules.append((1, 0, ((j, "D"), (k, "C"))))
    stack = [(1, ("",)*len(choices))]
    out = [c.NEG]*5
    while stack:
        mask, words = stack.pop()
        if all(w in ws for w, ws in zip(words, choices)):
            val = 1 - 5*(1-mask) + sum(c.table(t)[c.WORDS[1].index(w)]
                                        for t, w in zip(group, words[1:]))
            j = c.WORDS[0].index(words[0])
            out[j] = max(out[j], val)
        for take, fill, labels in rules:
            if mask != take:
                continue
            nxt = list(words)
            for j, a in labels:
                nxt[j] += a
                if not any(w.startswith(nxt[j]) for w in choices[j]):
                    break
            else:
                stack.append((fill, tuple(nxt)))
    return tuple(out)


def check_hub():
    for group in EVEN:
        if group:
            result = hub(group)
            assert gap(GOAL[0], result) <= 0 and result[0] >= -2, (group, result)
    for rows in GOAL:
        assert min(row[0] for row in rows) >= -5
        assert all(max(row[0], row[1] + 5) >= 0 for row in rows)
    assert all(t[0] + u[2] >= -3 for t in EXTRA[0] for u in sum(NORMAL, ()))


def transfer(seq):
    groups = tuple(g for cell in seq for g in cell)
    return min(c.wire(((),)+groups), c.wire(groups[::-1]+((),)))


def short_transfer(seq):
    groups = tuple(g for cell in seq for g in cell)
    for choice in product(*(c.retain(i+1, g) for i, g in enumerate(groups))):
        active = tuple(g for g, _ in choice)
        if sum(map(len, active)) > 4:
            continue
        val = sum(v for _, v in choice)
        if transfer(tuple(zip(active[::2], active[1::2]))) + val >= -2:
            return True
    return False


def wires():
    usual = list(product(ODD, IW))
    marked = list(product(SPECIAL, IW)) + list(product(ODD, [Z]))
    one = {a: transfer((a,)) for a in usual + marked}
    assert min(one[a] for a in usual) >= -1
    two = {}
    for i, j in [(usual, usual), (usual, marked), (marked, usual)]:
        for a, b in product(i, j):
            v = one[a]+one[b]
            if v < (1 if i is usual and j is usual else -2):
                v = max(v, transfer((a, b)))
            two[a, b] = v
    low = [k for k, v in two.items() if v < -2]
    assert len(low) == 3 and min(two.values()) == -3
    for a, b in product(usual, repeat=2):
        assert two[a, b] >= 1 or min(two[a, b], one[a], one[b]) >= 0
    count = 0
    for j in range(3):
        for a, b, d in product(*(marked if k == j else usual for k in range(3))):
            if max(one[a]+two[b, d], two[a, b]+one[d]) < -2:
                assert short_transfer((a, b, d)), (a, b, d)
                count += 1
    print("wires", len(marked), len(two), len(low), count)
    return two


def special_groups():
    for j in range(4):
        pools = [EVEN, ODD, EVEN, ODD]
        pools[j] = SPECIAL if j % 2 else [Z] + PAIRS
        yield from product(*pools)


def squares(s):
    plain = {g: c.square(s, g, gate=True) for g in product(EVEN, ODD, EVEN, ODD)}
    marked = {}
    high = []
    for g in special_groups():
        v = c.square(s, g, gate=True)
        if any(a in PAIRS for a in g):
            assert gap(BASE[s], v) <= -1
            continue
        marked[g] = v
        k = gap(GOAL[s], v)
        if k > 0:
            assert gap(GOAL[s], c.square(s, g)) <= 0
            if k > 1:
                assert s == 1 and g[:3] == ((), (), ()) and g[3] in SPECIAL[:5]
            high.append(k)
    print("squares", s, len(plain), len(marked), high)
    return plain, marked


def omitted(i, g):
    if g in SPECIAL:
        return [(g, 0)]
    choices = list(c.retain(i, g))
    if i % 2 == 0 and g == (c.B_FIRST,)*2:
        choices.append(((), -2))
    if len(g) == 1 and g[0][0] == 1:
        choices.append(((), c.table(g[0])[3]))
    return choices


@cache
def local(s, active, touch):
    ports = tuple(i for i, g in enumerate(active) for _ in g)
    children = [t for g in active for t in g]
    styles = tuple(t[0] for t in children)
    out = [c.NEG]*5
    for (j, *indexes), own in c.schedules(len(active), s, ports, False, touch, styles):
        v = own + sum(c.table(t)[a] for t, a in zip(children, indexes))
        out[j] = max(out[j], v)
    return tuple(out)


def direct(s, groups, initial):
    out = list(initial)
    for lim in (2, 3, 4):
        for q in product(*(omitted(i, g) for i, g in enumerate(groups))):
            active = tuple(g for g, _ in q)
            if sum(map(len, active)) > lim:
                continue
            d = sum(v for _, v in q)
            touch = sum(1 << j for j, g in enumerate(active) if not j % 2 and groups[j] and not g)
            out = [max(a, b+d) for a, b in zip(out, local(s, active, touch))]
            if gap(GOAL[s], out) <= 0:
                return True
    return False


@cache
def cell(a, b):
    if a in SPECIAL:
        return max(transfer(((a, h),))+v for h, v in c.retain(0, b) if h or not b)
    if b in SPECIAL:
        return transfer(((a, b),))
    return max(transfer(((g, h),))+u+v for g, u in c.retain(1, a) for h, v in c.retain(0, b)
               if len(g)+len(h) <= 4)


def hexagons(s, plain, marked):
    count = 0
    pools = [(plain, list(product(SPECIAL, EVEN)) + list(product(ODD, [Z]))),
             (marked, list(product(ODD, EVEN)))]
    assert min(cell(a, b) for a, b in product(ODD, EVEN)) >= -1
    for cores, cells in pools:
        for (a, b, d, f), v in cores.items():
            req = gap(GOAL[s], v)
            for x, y in cells:
                bonus = cell(x, y)
                if bonus >= req:
                    continue
                g = a, b, d, x, y, f
                h = tuple(g[(2*s-j) % 6] for j in range(6))
                if h < g:
                    continue
                k = h[:3]+h[-1:]
                w = plain[k] if k in plain else marked[k]
                e = cell(h[3], h[4])
                both = tuple(max(t+bonus, u+e) for t, u in zip(v, w))
                if gap(GOAL[s], both) > 0:
                    assert direct(s, g, both), (s, g, both)
                    count += 1
    print("hexagons", s, count)


def octagons(s, plain, marked, two):
    def score(g):
        a, b, d, x, y, u, v, f = g
        k = a, b, d, f
        core = plain[k] if k in plain else marked[k]
        t = two[(x, reduced(y)), (u, reduced(v))]
        return tuple(z+t for z in core)

    def reduced(g):
        return g if g in IW or g == Z else ()

    def candidates():
        for (a, b, d, f), v in marked.items():
            need = gap(GOAL[s], v)
            if need > 0:
                for x, y, u, z in product(ODD, EVEN, ODD, EVEN):
                    if two[(x, reduced(y)), (u, reduced(z))] < need:
                        yield a, b, d, x, y, u, z, f
        for (left, right), value in two.items():
            if value >= -2:
                continue
            for (a, b, d, f), v in plain.items():
                if gap(GOAL[s], v) <= value:
                    continue
                choices = [[g] if g or not i % 2 else [h for h in EVEN if not reduced(h)]
                           for i, g in enumerate(left+right)]
                for x, y, u, z in product(*choices):
                    yield a, b, d, x, y, u, z, f

    total = count = 0
    for g in candidates():
        total += 1
        h = tuple(g[(2*s-j) % 8] for j in range(8))
        both = tuple(max(a, b) for a, b in zip(score(g), score(h)))
        if gap(GOAL[s], both) > 0:
            assert direct(s, g, both), (s, g, both)
            count += 1
    print("octagons", s, total, count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    check_hub()
    c.TABLES = tuple(NORMAL[i]+EXTRA[i] for i in range(2))
    pairs = wires()
    for root in (0, 1):
        regular, distinguished = squares(root)
        hexagons(root, regular, distinguished)
        octagons(root, regular, distinguished, pairs)
