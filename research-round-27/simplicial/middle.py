"""Five heaps h,1,c,1,h+d. Python 3.12, no packages."""
from collections import Counter
from critical import low, solve

H, M, D = 150000, 256, 253


def middle(d, h):
    """Return the unique P height or -1 if absent."""
    if d == 0:
        return 0
    if d % 2 == 0 or not low(d-1, h):
        return -1
    count = 1
    while low(d-1, h-count*d):
        count += 1
        assert count < M
    if count % 2:
        return d
    return d+1 if h % 2 else -1


def conditions():
    sg = solve()
    conflicts = Counter()
    for d in range(1, D+1, 2):
        for h in range(H, H+M):
            if not (low(d-1, h) and low(d-1, h-d)):
                continue
            conflicts[d] += 1
            assert d in (13, 49, 193)
            # The SG offsets have joint period 768 starting at 65536.
            for j in range(3):
                u = h+j*M
                v = u+d
                left = u+sg[d+1][(u-65536) % 768]
                right = v+sg[d+1][(v-65536) % 768]
                assert left >= v and right > u
                assert (left > v) == bool(u % 2)
    print('successive low pairs by gap:', sorted(conflicts.items()))


def direct():
    # Recompute the five-heap game from zero, without Auxiliary Nim or
    # any assumptions about eventual behaviour. Keep c=0..D+1.
    mask = (1 << (D+2))-1
    width = D+3
    state = [(0, 0, 0, 0)] * (width+2)
    counts = Counter()
    for h in range(H+M):
        a, t, s, e = state[1]  # swap the two markers under reflection
        for d in range(width+1):
            u, v, w, z = state[d+1]
            # Mask bits 1 and 2 keep markers next to h+d and h respectively.
            bad = a | u
            x = (bad+1) & ~bad & mask
            bad = s | v | a | -x
            y = (bad+1) & ~bad & mask
            bad = t | w | u | -x
            q = (bad+1) & ~bad & mask
            bad = e | z | t | -q | v | -y
            r = (bad+1) & ~bad & mask
            if h >= H and d <= D:
                answer = r.bit_length()-1
                assert answer == middle(d, h), (h, d, answer)
                if d in (13, 49, 193):
                    counts[d, answer] += 1
            a, s, t, e = a | x, s | y, t | q, e | r
            state[d] = (u | x, v | y, w | q, z | r)
    print('direct comparisons:', M*(D+1))
    print('exceptional gaps (gap, answer), count:', sorted(counts.items()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    conditions()
    direct()
