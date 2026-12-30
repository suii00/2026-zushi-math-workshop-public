"""GcfHome.md の第3～5節を小さい状態と線形集合で照合。Python 3.12。"""

from itertools import combinations, combinations_with_replacement, product
from math import factorial


def add(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def mass(x):
    return 2*x[0] + x[1] + x[2]


def small():
    """二次元で各成分の絶対値が一以下。真部分で零和を作れない長さ。"""
    vectors = list(product(range(-1, 2), repeat=2))
    covers = {}
    zero = (0, 0)
    for length in range(9):
        for cols in combinations_with_replacement(vectors, length):
            total = tuple(map(sum, zip(*cols))) if cols else zero
            if not cols:
                covers[cols] = {zero}
            else:
                covers[cols] = covers[cols[:-1]].union(
                    add(p, cols[-1]) for p in covers[cols[:-1]])
            assert total in covers[cols]
    primitive = []
    for cols in covers:
        if cols and all(-1 <= sum(c) <= 1 for c in zip(*cols)):
            # 非空の零和部分があれば同じ和を作る短い部分にできる。
            if all(tuple(-x for x in v) not in covers[cols[:i]+cols[i+1:]]
                   for i, v in enumerate(cols)):
                primitive.append(cols)
    T, N = factorial(3), 3**2
    F = N*T + 2*T*(1+N*T)
    assert max(map(len, primitive)) <= F
    print("vectors", len(covers), len(primitive), max(map(len, primitive)))


def relation(states, actions):
    """全手の重み付き合計が不変なので、箱から外への移動はない。"""
    graph = {x: {x} for x in states}
    for x, (a, b) in product(states, actions):
        assert mass(a) == mass(b)
        rest = sub(x, a)
        if min(rest) >= 0:
            graph[x].add(add(rest, b))
    for y in states:
        for x in states:
            if y in graph[x]:
                graph[x].update(graph[y])
    return graph


def ext(values, reach):
    return set().union(*(reach[x] for x in values))


def presentations(states, periods, bound):
    """同じ x でも y と u の全ての表示を列挙する。"""
    reps = {x: [] for x in states}
    for coeff in product(range(bound+1), repeat=len(periods)):
        pu = (0, 0, 0)
        for a, p in zip(coeff, periods, strict=True):
            pu = add(pu, tuple(a*i for i in p))
        for x in states:
            y = sub(x, pu)
            if min(y) >= 0:
                reps[x].append((y, coeff))
    return reps


def core(states, reach, b, reps):
    target = {x for x in states if any(y == b for y, _ in reps[x])}
    selected = set()
    certificates = set()
    for x in states:
        possible = bool(reach[x] & target)
        least = min(sum(y) for z in reach[x] for y, _ in reps[z])
        for y, u in reps[x]:
            if not possible and sum(y) == least:
                certificates.add((y, u))
                selected.add(x)
    for x in states:
        if not (reach[x] & target):
            assert reach[x] & selected
        else:
            assert x not in selected
    pairs = 0
    for y, u in certificates:
        for reduced in product(*(range(i+1) for i in y)):
            if reduced != y and sum(reduced) <= sum(b):
                continue
            for coeff in product(*(range(i+1) for i in u)):
                assert (reduced, coeff) in certificates
                pairs += 1
    return target, selected, pairs


def fewest(values, reach):
    """終端の類の数と、部分集合を直接調べた最小値を比較。"""
    terminals = {min(reach[x]) for x in values
                 if all(x in reach[y] for y in reach[x])}
    assert all(reach[x] & terminals for x in values)
    for k in range(len(values)+1):
        for subset in combinations(sorted(values), k):
            if all(reach[x].intersection(subset) for x in values):
                assert len(terminals) == k
                return k
    raise AssertionError("no finite set")


def families():
    p, q, r = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    actions = [(p, add(q, r)), (add(q, q), p), (q, r), (r, q)]
    bound = 4
    states = [x for x in product(range(bound+1), repeat=3) if mass(x) <= bound]
    bases = [(0, 0, 0), p, q]
    periods = [[], [q], [add(r, r)], [add(p, q)], [q, r]]
    all_reps = [presentations(states, t, bound) for t in periods]
    stats = [0]*6
    for mask, reverse in product(range(1 << len(actions)), (False, True)):
        edges = [(b, a) if reverse else (a, b) for i, (a, b) in enumerate(actions)
                 if mask >> i & 1]
        reach = relation(states, edges)
        families = [core(states, reach, b, reps)
                    for b, reps in product(bases, all_reps)]
        stats[0] += 1
        stats[1] += len(families)
        stats[2] += sum(f[2] for f in families)
        for s in states:
            a = reach[s]
            minimum = fewest(a, reach)
            stats[3] += 1
            for (t1, c1, _), (t2, c2, _) in product(families, repeat=2):
                direct = all(reach[x] & (t1 | t2) for x in a)
                chain = bool(ext(a & c1, reach) & c2)
                assert direct != chain
                if direct:
                    assert len((t1 | t2) & a) >= minimum
                stats[4] += 1
                stats[5] += direct
    print("families", *stats)


def sparse(cols, n):
    """各生成元の選択を一周の二択に替える。"""
    periods = []
    for c in cols:
        items = [1 << j for j in range(c.bit_length()) if c >> j & 1]
        assert items
        for i, item in enumerate(items):
            first = 1 << (n + 2*i)
            later = 1 << (n + 2*((i+1) % len(items)))
            periods.extend([first | (first << 1) | item, (first << 1) | later])
        n += 2*len(items)
    assert all(c.bit_count() in (2, 3) for c in periods)
    assert all(sum((c >> i) & 1 for c in periods) <= 3 for i in range(n))
    return periods, n


def exact(end, periods):
    """末尾の一点をどの生成元で覆うか全て試す。"""
    if not end:
        return True
    high = 1 << (end.bit_length() - 1)
    return any(exact(end ^ c, periods) for c in periods if c & high and c & end == c)


def formulae():
    """∀u ∃v。終端の 0/1 ベクトルに対し単一線形集合への所属を直接検査。"""
    literals = list(product(range(2), repeat=2))  # 変数番号と真になる値
    clauses = list(combinations_with_replacement(literals, 3))
    checked = terminals = yes = 0
    for k in range(3):
        for cs in combinations_with_replacement(clauses, k):
            # 未決の p はどの終端でも零。残りは t0,t1,e,(d,l1,l2,l3)*k 順。
            cols = []
            for var, bit in literals:
                col = 1 << (bit if not var else 2)
                for j, clause in enumerate(cs):
                    for r, (w, val) in enumerate(clause):
                        if var == w and val != bit:
                            col |= 1 << (4 + 4*j + r)
                cols.append(col)
            for j, r in product(range(k), range(3)):
                slot = 1 << (4 + 4*j + r)
                cols.extend([slot, slot | (1 << (3 + 4*j))])
            # 各生成元は非零。0/1 に収まる和なら各一回でよい。
            sums = {0}
            for c in cols:
                sums |= {s | c for s in sums if not s & c}
            n = 3 + 4*k
            periods, m = sparse(cols, n)
            answers = []
            for u in range(2):
                end = ((1 << (3 + 4*k)) - 1) ^ (1 << (1-u))
                possible = any(all(any((u, v)[w] == val for w, val in clause)
                                   for clause in cs) for v in range(2))
                assert (end in sums) == possible
                assert exact(end | ((1 << m) - (1 << n)), periods) == possible
                answers.append(possible)
                terminals += 1
            checked += 1
            yes += all(answers)
    print("formulae", checked, terminals, yes)


if __name__ == "__main__":
    small()
    families()
    formulae()
