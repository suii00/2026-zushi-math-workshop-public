"""Ordinary jump replay. With --boards, write the connected inputs for C++."""
from itertools import permutations
from pathlib import Path
import sys


def graph(*paths):
    g = {}
    for path in paths:
        for x, y in zip(path, path[1:]):
            g.setdefault(x, set()).add(y)
            g.setdefault(y, set()).add(x)
    return g


def frontiers(tips):
    g = graph('aubdvz', *(['mu', 'nv'] if tips == 2 else []))
    moves = [(x, y, z) for y in g for x, z in permutations(g[y], 2)]
    stage = {frozenset(g)-{'u'}}
    sizes = []
    while stage:
        sizes.append(len(stage))
        after = set()
        for p in stage:
            steps = [(p-{x, y})|{z} for x, y, z in moves
                     if x in p and y in p and z not in p]
            assert bool(steps) == (len(p) > tips)
            after.update(steps)
        stage = after
    return sizes


def replay(g, hole, play, target):
    p = set(g)-{hole}
    for x, y, z in play.split():
        assert x in g[y] and z in g[y] and z not in p
        p.remove(x)
        p.remove(y)
        p.add(z)
    assert p == set(target), (p, target)


def check():
    # Distance five. Additional leaves in the first two words remain fixed.
    replay(graph('aubchdvz', 'xh'), 'u', 'cbu aub xhc vdh chd', 'bdz')
    replay(graph('aubchdvz', 'pXc', 'qYh'), 'u',
           'cbu aub pXc hcX vdh Yhd', 'bdzXq')
    replay(graph('aubchdvz', 'mu'), 'v', 'hdv bch zvd hdv mub', 'vba')
    # One point joining all four-edge arms.
    replay(graph('aubcphdvz'), 'u', 'cbu aub hpc cbu vdh', 'uhz')
    replay(graph('aubcphdvz', 'pqrst'), 'u',
           'cbu hpc rqp pcb ubc tsr vdh', 'hcrza')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    if sys.argv[1:] == ['--boards']:
        path = Path(__file__).resolve().parents[2] / 'lean' / 'edge-loss'
        sys.path.insert(0, str(path))
        from check_cut_residual import graphs
        for n, edges in graphs(8):
            print(n, ''.join(chr(i+97)+chr(j+97) for i, j in edges))
    else:
        assert len(sys.argv) == 1
        check()
        print('five openings ok')
        for t in (1, 2):
            print('tips', t, 'frontiers', frontiers(t))
