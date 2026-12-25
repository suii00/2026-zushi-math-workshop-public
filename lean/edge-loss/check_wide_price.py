"""Check integer identities, the first hole, and assignment of repeated requests."""

from itertools import product


def verify_weights():
    checks = 0
    for f, s in product(range(1, 22), range(22)):
        for p, q in product(range(2), repeat=2):
            x, y = f+s+p-1, f
            x, y = x+y+q-1, x
            for z, t, cost in [(3, 2, 2*x+y), (5, 3, 3*x+2*y),
                               (8, 5, 5*x+3*y)]:
                assert (z+t)*f+z*s+z*(p-1)+t*(q-1) == cost
                checks += 1
    return checks


def verify_budgets():
    checks = 0
    for x, y, a, b in product(range(2, 18), range(1, 12),
                              range(2, 31), range(31)):
        d = a+b-2*x-y
        e = 2*a+b-3*x-2*y
        if min(d, e) < 0 or min(d, e) >= x:
            continue
        r = x+y-a
        assert r == d-e
        for first_s in (0, 1):
            xx, yy = x-1, y-first_s
            aa = a-first_s-1
            if r >= 0:
                bb = b-1-e
                assert bb == xx+2*r and aa == xx+yy-r
            else:
                if -r > d:
                    aa -= d+1
                    bb = b
                else:
                    bb = b-1-d
                assert aa >= xx+yy and aa+bb == 2*xx+yy
            assert min(aa, bb) >= 0
            checks += 1
    return checks


def verify_packets():
    checks = 0
    for n in range(1, 12):
        for w in product("FS", repeat=n):
            for r in range(n//2+1):
                a = n-r
                # Neighbors needed by each reusable position and by other positions.
                need = [[] for _ in range(a)]
                occupied = [True] * a
                far = iter(range(w.count("F")+2*r))
                used = []
                for j, letter in enumerate(w):
                    pos = j % a
                    if j >= a:
                        assert not occupied[pos]
                        start, middle = next(far), next(far)
                        need[pos].append(middle)
                        used.extend([start, middle])
                        occupied[pos] = True
                    assert occupied[pos]
                    occupied[pos] = False
                    if letter == "F":
                        start = next(far)
                        need[pos].append(start)
                        used.append(start)
                assert not any(occupied) and next(far, None) is None
                assert len(set(used)) == len(used)
                assert max(map(len, need)) <= 3
                required = sum(need, [])
                assert len(required) == len(set(required))
                checks += 1
    return checks


if __name__ == "__main__":
    print("two-step identities", verify_weights())
    print("first hole", verify_budgets())
    print("packets", verify_packets())
