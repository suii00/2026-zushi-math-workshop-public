"""Local replay of switching between overlapping routes in Routes.md.

Supply beyond the last low vertex is a boundary condition. This program
never assumes a count of supply pegs to infer legality inside a route.
"""
from functools import cache


# A letter at i is the ordered jump (relative to vertex i).
JUMP = {"F": (2, 1, 0), "S": (1, 0, -1),
        "E": (0, 1, 2), "R": (-1, 0, 1)}


def head_steps(occupied):
    # Keep only the two innermost sites. Their exterior is still free.
    for x, triple in JUMP.items():
        if all((i in occupied) == (pos != 2)
               for pos, i in enumerate(triple) if i <= 0):
            yield x, occupied ^ {i for i in triple if i <= 0}


def words(state, length):
    if length == 0:
        yield "", state
    else:
        for x, next_state in head_steps(state):
            for w, last in words(next_state, length-1):
                yield x+w, last


@cache
def expand(w, d):
    # Each event carries the original ordered triple, also when
    # it becomes internal. Only adjustments insert new triples.
    steps = [(x, triple) for x in w for triple in (JUMP[x],)]
    for i in range(1, d+1):
        full = True
        new = []
        for x, triple in steps:
            if x:
                if full == (x == "R"):
                    adjust = "E" if full else "F"
                    new.append((adjust, tuple(i+a for a in JUMP[adjust])))
                full = x == "R"
                x = {"F": "S", "E": "R", "S": "", "R": ""}[x]
            new.append((x, triple))
        if not full:
            new.append(("F", tuple(i+a for a in JUMP["F"])))
        steps = new
    for x, triple in steps:
        if x:
            assert tuple(a-d for a in triple) == JUMP[x]
        else:
            assert max(triple) <= d
    return tuple(steps)


def test_switch(d):
    # Both branches have a common stem, meet again just before
    # the two exits, and use the same exterior contact vertex.
    left = list(range(1, d+1))
    right = [v if v in (1, 2, d-1) else -v-5 for v in left]
    low = set(left+right)
    contact, donor = d+1, d+2

    def play(s, path, w):
        order = [-1, 0] + path + [contact, donor]
        for x, triple in expand(w, d):
            a, b, c = (order[j+1] for j in triple)
            if x:
                # Impose the supplied positions only on the exterior.
                for j in (a, b, c):
                    if j in (contact, donor):
                        if j == c:
                            s.discard(j)
                        else:
                            s.add(j)
            assert a in s and b in s and c not in s
            assert len({a,b,c}) == 3
            s.symmetric_difference_update((a, b, c))
        assert low <= s

    count = jumps = 0
    for h in range(4):
        initial = {j-1 for j in (0, 1) if (h >> j) & 1}
        for n in range(2, 9):
            for w, last in words(initial, n):
                for cut in range(1, n):
                    s = low | initial
                    play(s, left, w[:cut])
                    play(s, right, w[cut:])
                    assert s & {-1, 0} == last
                    count += 1
                    jumps += len(expand(w[:cut], d)) + len(expand(w[cut:], d))
    return count, jumps


def verify_prices():
    # Maximal pair/single counts obtained by replacing every lift
    # with P'=P+B+2, B'=P, even on words consisting entirely of R.
    fib = [0, 1]
    for _ in range(200):
        fib.append(sum(fib[-2:]))
    trials = 0
    for p in range(17):
        for b in range(17):
            a, c = p, b
            for d in range(121):
                # Shift both counts by two to homogenise the recurrence.
                assert 3*a+2*c+10 == fib[d+4]*(p+2) + fib[d+3]*(b+2)
                assert 5*a+3*c+16 == fib[d+5]*(p+2) + fib[d+4]*(b+2)
                a, c = a+c+2, a
                trials += 1
    return trials


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use ordinary Python without -O")
    for length in (5, 6, 7):
        print("distance", length, "switches and jumps", *test_switch(length))
    print("price pairs", verify_prices())
