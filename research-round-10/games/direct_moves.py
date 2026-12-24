"""Verify the seven direct cold moves by an independent bounded minimax."""
from functools import lru_cache


@lru_cache(None)
def winning(piles, cap):
    for i, pile in enumerate(piles):
        for t in range(1, min(pile, cap) + 1):
            q = list(piles)
            q[i] -= t
            if not winning(tuple(sorted(q)), 2*t):
                return True
    return False


def cold(*piles):
    return not winning(tuple(sorted(piles)), max(piles))


for pair in [(a,4) for a in range(3)] + [(3,b) for b in range(4)]:
    print('lower pair', pair, 'cold completions through 12', [c for c in range(13) if cold(*pair,c)])

for c in range(101):
    position = (3,4,c)
    direct = False
    for i, pile in enumerate(position):
        for take in range(1, pile+1):
            moved = list(position)
            moved[i] -= take
            direct |= cold(*moved)
    assert direct == (c in {0,1,2,3,4,6,7}) and not cold(*position)
print('all 101 starting positions agree with the all-c characterization')
