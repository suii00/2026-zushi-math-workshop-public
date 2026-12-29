"""Finite induction for Problem 13, with alternating cycles and independent connectors."""
from functools import cache
from itertools import combinations_with_replacement, product

# A cycle at B, a connector, and a cycle at I (the last can only be the top).
B = ("D", "U", "UC", "UL", "UCL", "DL")
W = ("D", "U", "UC")
I = ("D", "U")
BR = ((-3, 2, 2, -3, 2, 2), (-1, -1, -1, -1, 4, 4),
      (-1, 4, 4, -6, -1, -1), (1, 1, 1, 1, 6, 1),
      (1, 1, 6, -8, 1, -4), (2, -3, -1, 2, 2, -3))
WR = ((-2, -2, 3), (0, -5, 0), (3, -7, -2))
NEG = -10000


def gap(root, scores):
    if root == 0:
        return -1 - min(scores)
    return min(max(x-y for x, y in zip(row, scores)) for row in BR)


def prefixes(choices):
    return {w[:j] for w in choices for j in range(len(w)+1)}


@cache
def star_templates(inside, words):
    """One vertex with children. Each transition determines the letters on its incident edges."""
    pre = tuple(map(prefixes, words))
    tests = [(1, ((0, "D"),)), (0, ((0, "C"),))]
    for i in range(1, len(words)):
        tests += [(0, ((i, "U"),)), (1, ((i, "L"),)),
                  (1, ((0, "U"), (i, "D"))), (1, ((0, "L"), (i, "C")))]
        for j in range(1, len(words)):
            if j != i:
                tests.append((1, ((i, "D"), (j, "C"))))
    first = (1, ("",)*len(words))
    stack, seen, out = [first], {first}, []
    while stack:
        peg, seq = stack.pop()
        if (inside or not peg) and all(w in ws for w, ws in zip(seq, words)):
            out.append((1-5*(int(inside)-peg), tuple(ws.index(w) for w, ws in zip(seq, words))))
        for need, labels in tests:
            if peg != need:
                continue
            nxt = list(seq)
            for j, c in labels:
                nxt[j] += c
                if nxt[j] not in pre[j]:
                    break
            else:
                key = 1-peg, tuple(nxt)
                if key not in seen:
                    seen.add(key)
                    stack.append(key)
    return tuple(out)


def star(inside, top, children):
    data = tuple(tuple(x.values()) for x in children)
    words = (top,)+tuple(tuple(x) for x in children)
    best = {}
    for score, (i, *js) in star_templates(inside, words):
        total = score+sum(t[j] for t, j in zip(data, js))
        best[top[i]] = max(best.get(top[i], NEG), total)
    return best


def check_stars():
    def pair(a, b):
        return max(a[0]+b[2], b[0]+a[2])

    assert all(min(a[:2]) >= -3 and max(a[:2]) >= -1 for a in BR)
    assert all(pair(a, b) >= 0 for a, b in combinations_with_replacement(WR, 2))
    bad = [(a, b) for a, b in combinations_with_replacement(BR, 2) if pair(a, b) < 0]
    assert bad == [(r, r) for r in BR[:2]]
    assert all(r[0]+r[1]+r[4] >= 0 for r in BR[:2])
    groups = [(r,) for r in BR]
    for k in (2, 3):
        groups.extend(combinations_with_replacement(BR, k))
    groups.extend([(r,)*4 for r in BR[:2]])
    for g in groups:
        scores = star(True, W, [dict(zip(B, r)) for r in g])
        assert any(all(scores.get(w, NEG) >= a for w, a in zip(W, row)) for row in WR)
        if len(g) >= 2:
            assert scores["D"] >= -2 and scores["U"] >= -1
    print("connectors", len(groups))


@cache
def schedules(k, root, active, gate):
    """Projected local moves on a 2k-cycle or on a (2k+1)-vertex path."""
    path = root is None
    n = 2*k+int(path)
    full = (1 << n)-1
    odd = sum(1 << j for j in range(1, n, 2))
    top = ("",) if path else (I if root == 0 else B)
    pre = prefixes(top)
    # Inputs, outputs, outer letter, fresh mark, C after U, gate usage.
    moves = []
    if not path:
        moves += [(1 << root, 0, "D", 0, 0, 0), (0, 1 << root, "C", 0, 0, 0)]
    for p in range(n):
        bit = 1 << p
        if bit & active:
            moves.append((0, bit, "", bit, -1, 0))  # child U
            if root == p:
                moves += [(bit, 0, "U", bit, 0, 0), (bit, 0, "L", 0, bit, 0)]
        for d in (1, -1):
            q, z = (p+d) % n, (p-d) % n
            if path and abs(p-q) != 1:
                continue
            edge = int(gate and {p, q} == {2, 3})
            if p == root:
                moves += [(bit | (1 << q), 0, "U", 0, 0, 0),
                          (bit, 1 << q, "L", 0, 0, 0)]
            if bit & active:
                moves += [(bit, 1 << q, "", bit, 0, edge),
                          (bit | (1 << q), 0, "", 0, bit, edge)]
            if path and abs(p-z) != 1:
                continue
            if gate and p == 2:
                continue
            moves.append((bit | (1 << q), 1 << z, "", 0, 0, int(gate and p == 3)))

    first = (full-int(path), "", active, 0, 0, 0)
    stack, seen, out = [first], {first}, {}
    while stack:
        mask, word, new, sent, pending, used = stack.pop()
        good = not new and word in top and not mask & odd
        if path:
            good = good and mask & 1 and not mask >> (n-1)
        if gate:
            good = good and (used or not mask & 4)
        if good:
            result = word, sent, pending
            f = 2*k-5*(k-mask.bit_count())
            out[result] = max(out.get(result, NEG), f)
        for take, fill, c, mark, back, inc in moves:
            if used+inc > 1 or mask & take != take or mask & fill or new & mark != mark:
                continue
            if back >= 0 and pending & back != back or word+c not in pre:
                continue
            key = (mask ^ take ^ fill, word+c, new ^ mark, sent | (mark if back < 0 else 0),
                   pending ^ (mark if back < 0 else back), used+inc)
            if key not in seen:
                seen.add(key)
                stack.append(key)
    return out


@cache
def evaluate(seq, root, gate=False):
    top = ("",) if root is None else (I if root == 0 else B)
    branches = [(1 << (2*i+1), WR[h-1]) for i, h in enumerate(seq) if h]
    active = sum(b for b, _ in branches)
    result = {w: NEG for w in top}
    for (w, sent, pending), score in schedules(len(seq), root, active, gate).items():
        val = score + sum(row[0 if not sent & b else 1 if pending & b else 2]
                          for b, row in branches)
        result[w] = max(result[w], val)
    return tuple(result.values())


@cache
def block(seq):
    return min(evaluate(seq, None)[0], evaluate(seq[::-1], None)[0])


def extend(state, j):
    suffix, scores = state
    s = suffix+(j,)
    value = max(scores[-i]+block(s[-i:]) for i in range(1, len(s)+1))
    return s[-2:], scores[-2:]+(value,)


@cache
def price(seq):
    state = (), (0,)
    for j in seq:
        state = extend(state, j)
    return state[1][-1]


def check_paths():
    for n in (2, 3):
        for seq in product(range(4), repeat=n):
            assert block(seq) >= max(2*n-7*sum(i != 0 for i in seq), -3 if n == 2 else -4)
    # Saturate positive values at zero. Negative values that can occur are bounded below.
    start = (), (0,)
    seen, stack = {start}, [start]
    while stack:
        state = stack.pop()
        for j in (1, 2, 3):
            seq, scores = extend(state, j)
            if len(seq) == 2:
                assert scores[-1] >= -2
            key = seq, tuple(min(0, t) for t in scores)
            if key not in seen:
                seen.add(key)
                stack.append(key)
    print("dense paths", len(seen))


def reflect(seq, root):
    return tuple(seq[(root-1-j) % len(seq)] for j in range(len(seq)))


def combine(seq, root):
    best = [NEG]*len(I if root == 0 else B)
    for s in (seq, reflect(seq, root)):
        for size in (3, 4):
            core = s[:1]+s[1-size:]
            extra = price(s[1:1-size])
            local = evaluate(core, root, True)
            best = [max(a, b+extra) for a, b in zip(best, local)]
    return best


# For the remaining cycles, cut one edge and evaluate the two paths toward the root.
RAY = ("",)+tuple("".join(w) for j in range(1, 4) for w in product("DUCL", repeat=j)
                  if w[0] in "DU")


def node(x, top, children):
    if x > 0:
        children.append(dict(zip(W, WR[x-1])))
    return star(x < 0, top, children)


@cache
def ray(seq):
    return node(seq[0], RAY, [ray(seq[1:])] if len(seq) > 1 else [])


def cut(seq, root, best):
    full = tuple(t for j in seq for t in (-1, j))
    full = full[root:]+full[:root]
    top = I if root == 0 else B
    for i in range(1, len(full)+1):
        arms = [ray(s) for s in (full[1:i], full[i:][::-1]) if s]
        result = node(full[0], top, arms)
        best = [max(a, result.get(w, NEG)) for a, w in zip(best, top)]
        if gap(root, best) <= 0:
            break
    return best


def nonpositive(n, limit):
    """Middle strings with price at most zero. The tests use only achievable lower bounds."""
    def visit(seq, state, left):
        r = n-len(seq)
        actual = state[1][-1]
        if r == 0:
            if actual <= 0:
                yield seq, actual, left
            return
        if r >= 2 and actual+max(2*r-7*left, -3*(r//2)-r%2) > 0:
            return
        for j in range(4 if left else 1):
            yield from visit(seq+(j,), extend(state, j), left-(j != 0))
    yield from visit((), ((), (0,)), limit)


@cache
def cores(root, gain, left):
    return [s for s in product(range(4), repeat=4) if sum(t != 0 for t in s) <= left
            and gap(root, evaluate(s, root, True)) > gain]


def check_cycles():
    small = 0
    for k in (2, 3, 4):
        for root in (0, 1):
            for s in product(range(4), repeat=k):
                assert gap(root, evaluate(s, root)) <= 0
                small += 1
                if k == 4:
                    g = gap(root, evaluate(s, root, True))
                    assert g <= 1
                    if all(s[1:]) and (s[0] or root == 1):
                        assert g <= -2
    print("small cycles", small)
    counts = []
    exceptions = []
    for k in range(5, 29):
        limit = k if k <= 17 else 7
        need_cut = 0
        for middle, gain, left in nonpositive(k-4, limit):
            for root in (0, 1):
                for base in cores(root, gain, left):
                    seq = base[:1]+middle+base[1:]
                    if seq > reflect(seq, root):
                        continue
                    best = combine(seq, root)
                    if gap(root, best) <= 0:
                        continue
                    need_cut += 1
                    best = cut(seq, root, best)
                    if gap(root, best) <= 0:
                        continue
                    # The top cycle needs only these two columns.
                    assert min(best[:2]) >= -4 and (root == 0 or max(best[:2]) >= -1), (seq, root, best)
                    if root == 1:
                        assert k > 17 and not seq[0] and sum(i != 0 for i in seq) == 7
                    exceptions.append((k, root, best[0], best[1]))
        counts.append(need_cut)
        ray.cache_clear()
        price.cache_clear()
    print("cuts", sum(counts), counts)
    print("top only", sorted(exceptions))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    check_stars()
    check_paths()
    check_cycles()
