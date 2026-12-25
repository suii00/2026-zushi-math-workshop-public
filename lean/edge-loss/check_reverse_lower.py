"""The order-eight rooted pair for an increase after deleting an edge."""

from short_price import ZERO, PHI, ONE, add, bounds, extend, tables

H = {(0,1), (0,2), (0,3), (3,4), (4,5), (5,6), (6,7)}
G = H | {(1,2)}


def verify(edges, program, target, a, expected):
    n, moves, pairs = extend((8, edges), 1)
    states = [s for s in range(1 << n) if all(s & m != m for m in pairs)]
    largest = max(map(int.bit_count, states))
    best = [s for s in states if s.bit_count() == largest]
    assert largest == a and all(s >> 8 for s in best)
    assert len(best) == (1 if edges == H else 2)

    s = ((1 << n)-1) ^ (1 << 4)
    for src, dst, letter in program:
        x = sum(1 << i for i in src)
        y = sum(1 << i for i in dst)
        assert (x+y, x, letter) in moves and s & (x+y) == x
        s ^= x+y
    assert s == sum(1 << i for i in target) and s in best

    data = tables((8,edges), 1)
    assert data[0][a,1,"P"] == (PHI if edges == H else add(PHI,ONE))
    assert bounds(data, 1, 1, 0) == (expected,expected)
    print('HG'[edges == G], 'maximum', a, 'sets', len(best),
          'J', data[0][a,1,"P"], 'price', expected)


if __name__ == "__main__":
    common = [((5,6),(4,),""), ((3,4),(5,),"")]
    fill = ((),(8,),"F")
    verify(H, common + [((0,8),(3,),""), fill], (1,2,3,5,7,8), 6, ZERO)
    verify(G, common + [((0,1),(3,),""), ((8,),(0,),"S"), fill,
                        ((0,2),(1,),"")], (1,3,5,7,8), 5, (-1,1))
