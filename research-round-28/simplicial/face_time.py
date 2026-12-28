"""Worst first entry from distance one, with fixed signed permutation."""
from itertools import product
from math import gcd

from face_oracle import actual, all_maps, isometries
from face_cycles import power


def blocks(k, a):
    # Entries record a coordinate and the sign accumulated up to it.
    unseen = set(range(k))
    while unseen:
        i = min(unseen)
        seq = []
        bit = 1 << i
        sign = 0
        while bit.bit_length()-1 in unseen:
            unseen.remove(bit.bit_length()-1)
            seq.append((bit, sign))
            bit = a[bit] ^ a[0]
            sign ^= int(bool(a[0] & bit))
        assert bit == 1 << i
        yield seq, sign


def choose(k, m, g, local=False):
    best = (0, 1, ())
    for ell in range(1, m+1):
        for order, negative in blocks(k, power(g, ell)):
            r = len(order)
            if negative:
                h, test = r, ((order[0][0], 0),)
            elif local and r >= 2:
                h, test = r-1, ((order[0][0], 0),)
            elif r >= 2:
                h = r//2
                j, sign = order[h]
                test = ((order[0][0], 0), (j, 1-sign))
            else:
                continue
            best = max(best, (ell*h, ell, test))
    return best


def witness(k, m, g, local=False):
    extra, ell, test = choose(k, m, g, local)
    mask = (1 << k)-1

    def image(x):
        u, s = x >> k, x & mask
        if u.bit_count() != 1:
            return g[s]
        if u != 1 << (m-1):
            return g[s] | u << (k+1)
        if not test:
            return g[s]
        for j, val in test:
            if bool(s & j) != val:
                return g[s ^ j]
        return g[s] | 1 << (k+m-ell)

    f = [image(x) for x in range(1 << (k+m))]
    for i in range(k+m):
        assert all((y ^ f[x ^ (1 << i)]).bit_count() <= 1 for x, y in enumerate(f))
    times = [actual(x, f, k) for x in range(len(f))]
    if local:
        assert max(v for x, v in enumerate(times)
                   if (x >> k).bit_count() == 1 and v is not None) == m+extra
        return
    assert None not in times
    check_bounds(k, m, g, times, m+extra)
    assert max(v for x, v in enumerate(times) if (x >> k).bit_count() == 1) == m+extra
    assert (extra == k*m) == (not k or (gcd(k, m) == 1 and m % 2 == 1
                                        and len(list(blocks(k, g))) == 1
                                        and next(blocks(k, g))[1] == 1))


def search(k, m):
    # Enumerate all possible distance-one partial tables, without using
    # the signed-cycle decomposition or a bound on the time.
    mask = (1 << k)-1
    options = [(0, None)]
    for w in product((-1, 0, 1), repeat=k):
        yes = sum(1 << s for s in range(mask+1)
                  if all(t < 0 or (s >> j) & 1 == t for j, t in enumerate(w)))
        options.extend((yes, i) for i in range(m))

    def run(g, tables):
        longest = 0
        for start in range(m*(mask+1)):
            x = start
            seen = set()
            while x not in seen:
                seen.add(x)
                i, s = x >> k, x & mask
                live, dest = tables[i]
                if not (live >> s & 1):
                    break
                x = (dest << k) | g[s]
            else:
                return 0
            longest = max(longest, len(seen))
        return longest

    total = 0
    for g in isometries(k):
        assert max(run(g, rows) for rows in product(options, repeat=m)) == m+choose(k, m, g)[0]
        total += len(options)**m
    return total


def check_bounds(k, m, g, times, bound):
    order = 1
    while power(g, order) != list(range(1 << k)):
        order += 1
    limits = [0]
    for i in range(m):
        limits.append(limits[-1]+min(bound, order*(m-i), (k+1)*m-i))
    assert all(t <= limits[(x >> k).bit_count()] for x, t in enumerate(times))


def direct(k, m):
    mask = (1 << k)-1
    count = 0
    for g in isometries(k):
        best = finite = 0
        for h in all_maps(k, m):
            count += 1
            f = [g[z & mask] | (z & ~mask) for z in h]
            times = [actual(x, f, k) for x in range(len(f))]
            finite = max([finite]+[v for x, v in enumerate(times)
                                   if (x >> k).bit_count() == 1 and v is not None])
            if None not in times:
                check_bounds(k, m, g, times, m+choose(k, m, g)[0])
                best = max(best, max(v for x, v in enumerate(times)
                                     if (x >> k).bit_count() == 1))
        assert best == m+choose(k, m, g)[0]
        assert finite == m+choose(k, m, g, True)[0]
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("full maps", sum(direct(*pair) for pair in [(0, 2), (1, 1), (1, 2), (2, 1)]))
    print("partial tables", sum(search(*pair) for pair in [(0, 4), (1, 3), (2, 2), (3, 2)]))
    count = 0
    for k in range(5):
        for g in isometries(k):
            for m in range(1, 6):
                witness(k, m, g)
                witness(k, m, g, True)
                count += 1
    print("witnesses", count)
