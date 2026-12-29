"""問題13。二つの四角形と五点の木を原規則で再生する。"""

from itertools import permutations


def cycle(*walk):
    return set(zip(walk, walk[1:] + walk[:1]))


def graph(size, pairs):
    vertices = frozenset(range(size))
    edges = {frozenset(pair) for pair in pairs}
    assert all(len(e) == 2 and e <= vertices for e in edges)
    return vertices, edges


R = graph(7, cycle(0, 1, 6, 2) | cycle(0, 3, 5, 4))
S = graph(5, [(0, 1), (1, 2), (1, 3), (2, 4)])


def terminal(state, edges):
    return all(not e <= state for e in edges)


def layers(board):
    """有料手の回数が等しい全手順を (占有集合, C-D) でまとめる。"""
    full, edges = board
    jumps = [(a, b, c) for a, b, c in permutations(full, 3)
             if {a, b} in edges and {b, c} in edges]
    root = {0}
    current = {(full, 0)}
    while current:
        current |= {(state | root, p + 1) for state, p in current if 0 not in state}
        yield sorted({p for state, p in current if terminal(state, edges)})
        after = set()
        for state, p in current:
            if 0 in state:
                after.add((state - root, p - 1))  # D
                for i in full:
                    if {0, i} in edges:
                        # i が駒なら U、穴なら L。
                        after.add(((state - root) ^ {i}, p))
            for a, b, c in jumps:
                if a in state and b in state and c not in state:
                    after.add(((state - {a, b}) | {c}, p))
        current = after


def local(name, board, m, w, price3):
    it = layers(board)
    values = [next(it) for _ in range(m + 2)]
    assert not any(values[:m]) and max(values[m]) == w
    # 残りは C <= h より 3h - (C-D) >= 2h >= 2(m+2)。
    assert min(3*h - p for h, row in enumerate(values) for p in row) == price3
    assert 2 * (m + 2) >= price3
    print(name, 'm', m, 'P', values[m], 'next', values[m + 1], '3F', price3)


def replay(receiver):
    """全頂点を区別した盤を作り、中心の D と通常跳躍だけで進める。"""
    x = ('x', 0)
    state = {x}
    edges = set()
    for label, (verts, pairs) in [('r', receiver)] + [(i, S) for i in range(1, 5)]:
        state |= {(label, v) for v in verts}
        edges |= {frozenset((label, v) for v in e) for e in pairs}
        edges.add(frozenset({x, (label, 0)}))
    n = len(state)
    assert n == len(receiver[0]) + 21
    state.remove(x)
    jumps = []
    expected = {('r', j) for j in receiver[0] - {1, 2, 3, 4}}
    for i in range(1, 5):
        jumps += [(('r', i), ('r', 0), x),
                  ((i, 0), x, ('r', 0)),
                  ((i, 2), (i, 1), (i, 0))]
        expected |= {(i, j) for j in [0, 3, 4]}
    for a, b, c in jumps:
        assert len({a, b, c}) == 3 and {a, b} in edges and {b, c} in edges
        assert a in state and b in state and c not in state
        state.remove(a)
        state.remove(b)
        state.add(c)
    assert x not in state and state == expected and terminal(state, edges)
    assert len(jumps) == 12
    print('n', n, 'edges', len(edges), 'D 1 O', len(jumps), 'pegs', len(state))


if __name__ == '__main__':
    local('R', R, 3, 0, 8)
    local('S', S, 2, -1, 7)
    replay(R)
