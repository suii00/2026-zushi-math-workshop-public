"""一度まで送る通信列と枝の合成式を、直接の最適化で検査する。"""

from functools import cache
from itertools import combinations_with_replacement, product

from check_prices import ARMS, pairs, search


def penalty(words, cap):
    d = sum(w.count('D') for w in words)
    c = sum(w.count('C') for w in words)
    ok = (not d or any(w and 'D' not in w for w in words)
          or any(i != j and 'CD' in w and 'DC' in v
                 for i, w in enumerate(words) for j, v in enumerate(words)))
    return max(0, d-c, d-cap, int(not ok))


@cache
def most(words):
    """Maximize the number of simultaneous pairs over all interleavings."""
    answer = 0
    for i, w in enumerate(words):
        if not w:
            continue
        left = list(words)
        left[i] = w[1:]
        answer = max(answer, most(tuple(sorted(left))))
        if w[0] == 'D':
            for j, v in enumerate(words):
                if v.startswith('C'):
                    left[j] = v[1:]
                    answer = max(answer, 1 + most(tuple(sorted(left))))
                    left[j] = v
    return answer


def check_words():
    catalogue = sorted(''.join(w) for length in range(5)
                       for w in product('CD', repeat=length) if w.count('D') <= 1)
    cases = 0
    for n in range(1, 6):
        for words in combinations_with_replacement(catalogue, n):
            d = sum(w.count('D') for w in words)
            matched = most(words)
            for cap in range(d+1):
                assert d - min(cap, matched) == penalty(words, cap)
                cases += 1
    both = ('DDCC', 'DDCC')
    assert most(both) == 2 and penalty(both, 4) == 1
    print('communication words', len(catalogue), 'with caps', cases)


def catalogue(edges, limit):
    """Compute minimum local cost per literal word with D at most once."""
    edges = {frozenset(e) for e in edges}
    verts = frozenset().union(*edges)
    nb = {a: [b for b in verts if {a, b} in edges] for a in verts}
    jump = [(a, b, c) for b in verts for a in nb[b] for c in nb[b] if a != c]

    @cache
    def paid(state):
        ans = set()
        if 0 in state:
            for v in nb[0]:
                ans.add((state - {0}) ^ {v})
        for a, b, c in jump:
            if a in state and b in state and c not in state:
                ans.add((state - {a, b}) | {c})
        return ans

    results = {}
    layer = {(verts, '')}
    seen = set()
    for h in range(limit + 1):
        layer |= {(s | {0}, w + 'C') for s, w in layer if 0 not in s}
        layer -= seen
        seen.update(layer)
        after = set()
        for s, w in layer:
            if not any(e <= s for e in edges):
                results.setdefault(w, h)
            if 0 in s and 'D' not in w:
                after.add((s - {0}, w + 'D'))
            for t in paid(s):
                after.add((t, w))
        layer = after
    return sorted((h, w) for w, h in results.items())


def check_graphs():
    # X has local minimum four. Other labels are as in check_prices.py.
    graphs = {name: ARMS[name] for name in 'JRSTYW'}
    graphs['X'] = pairs('04 13 15 16 25 26 34')
    size = {name: 1+max(max(e) for e in edges) for name, edges in graphs.items()}
    rows = {name: catalogue(edges, 14) for name, edges in graphs.items()}
    assert rows['X'][0][0] == 4
    cases = 0
    for count in range(1, 3):
        for arms in combinations_with_replacement(graphs, count):
            edges, start = [], 1
            for name in arms:
                edges.append((0, start))
                edges.extend((a+start, b+start) for a, b in graphs[name])
                start += size[name]
            for cap in [None, *range(count+1)]:
                expected = start
                for opts in product(*(rows[name] for name in arms)):
                    h = sum(cost for cost, _ in opts)
                    if h < expected:
                        words = [w for _, w in opts]
                        expected = min(expected, h + penalty(words, count if cap is None else cap))
                actual = search(edges, cap=cap)
                assert actual == expected, (arms, cap, actual, expected)
                cases += 1
    print('joined graphs with caps', cases)


if __name__ == '__main__':
    check_words()
    check_graphs()
