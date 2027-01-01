"""Finite checks for Tolerance.md. Python 3.12, assertions required."""

from bisect import bisect_left, bisect_right
from math import isqrt


def thin(points, count, width):
    """Each run of width consecutive positions in [0,count) has a point."""
    grid = []
    end = width - 1
    while end < count:
        j = bisect_right(points, end) - 1
        assert j >= 0 and points[j] > end - width
        grid.append(points[j])
        end = points[j] + width
    assert grid[0] < width and grid[-1] >= count - width
    assert all(0 < b-a <= width for a, b in zip(grid, grid[1:]))
    assert all(c-a > width for a, c in zip(grid, grid[2:]))
    return grid


def all_candidates():
    cases = 0
    for n in range(1, 13):
        for mask in range(1, 1 << n):
            points = [x for x in range(n) if mask >> x & 1]
            for w in range(1, n+1):
                run = (1 << w) - 1
                if not all(mask & (run << i) for i in range(n+1-w)):
                    continue
                chosen = thin(points, n, w)
                for i in range(n+1-w):
                    assert any(i <= x < i+w for x in chosen)
                cases += 1
    return cases


def transport(tolerance):
    """One periodic representative per scale. Test R=4 and eta=1/8."""
    n = 130123
    unit = b"01001110101"
    word = (unit * (n//len(unit)+1))[:n]
    scales = [512, 2048, 8192, 32768]
    top = scales[-1]
    reps = {m: word[:3*m+len(unit)] for m in scales}
    reps[top] = word
    width = {m: 1 + tolerance(m)//8 for m in scales}
    grids, charts, links = {}, {}, {}
    boundary = 0
    for m in scales:
        rep = reps[m]
        count = len(rep)+1
        candidates = {}
        if m == scales[0]:
            grids[m] = thin(range(count), count, width[m])
            continue
        q = m//4
        charts[m] = []
        for i in range(len(rep)//q + 1):
            a = max(0, (i-1)*q)
            b = min(len(rep), (i+2)*q-1)
            shift = reps[q].index(rep[a:b]) - a
            charts[m].append((a, b, shift))
        for z in range(count+1-width[m]):
            i = z//q
            a, b, shift = charts[m][i]
            x = grids[q][bisect_left(grids[q], z+shift)]-shift
            assert a <= z <= x <= b and x-z < width[q]
            candidates[x] = i
        grids[m] = thin(sorted(candidates), count, width[m])
        links[m] = {x: candidates[x] for x in grids[m]}
        boundary += sum(i != x//q for x, i in links[m].items())

    def cut(z, m):
        t, v = top, z
        route = {}
        while t > m:
            i = v//(t//4)
            route[t] = i
            v += charts[t][i][2]
            t //= 4
        u = grids[m][bisect_left(grids[m], v-width[m]+1)]
        pos = z + u - v
        assert abs(pos-z) < width[m]
        while t > scales[0]:
            i = links[t][u]
            route[t] = i
            u += charts[t][i][2]
            t //= 4
        w = pos
        for t in reversed(scales[1:]):
            a, b, shift = charts[t][route[t]]
            assert a <= w <= b
            if t <= m:
                assert w in links[t]
            w += shift
        assert w == u and w in grids[scales[0]]
        return pos, route

    rows = [(0, n, None, None)]
    moves = forks = 0
    while len(rows)*scales[0] <= n:
        m = max(t for t in scales if t*len(rows) <= n)
        children = []
        for a, b, left, right in rows:
            z = (a+b)//2
            u, route = cut(z, m)
            assert a < u < b and abs(2*u-a-b) <= tolerance(b-a)
            moves += u != z
            for x, y, l, r in ((a, u, left, route), (u, b, route, right)):
                if l and r:
                    t, i, j = top, x, y
                    while t > m and l[t] == r[t]:
                        shift = charts[t][l[t]][2]
                        i, j = i+shift, j+shift
                        t //= 4
                    assert 0 <= i < j <= len(reps[t])
                    assert reps[t][i:j] == word[x:y]
                    forks += t > m
                children.append((x, y, l, r))
        rows = children
    assert moves and forks
    return boundary, moves, forks, len(set(word[a:b] for a, b, _, _ in rows))


def extraction():
    """Check interval covers of two skew trees with child ratio at most eight."""
    n = 123
    cases = 0
    for mode in range(2):
        def cover(a, b, start, end, w):
            if a <= start and end <= b:
                return [(start, end)]
            if end-start <= w:
                return [(max(a, start), min(b, end))]
            small = (end-start+8)//9
            cut = start+small if (start+mode) % 2 else end-small
            assert max(cut-start, end-cut) <= 8*min(cut-start, end-cut)
            result = []
            if a < cut:
                result.extend(cover(a, b, start, cut, w))
            if b > cut:
                result.extend(cover(a, b, cut, end, w))
            return result

        for a in range(n):
            for b in range(a+1, n+1):
                for w in (1, 3, 13, 64):
                    pieces = cover(a, b, 0, n, w)
                    assert pieces[0][0] == a and pieces[-1][1] == b
                    assert all(i < j for i, j in pieces)
                    assert all(j == k for (_, j), (k, _) in zip(pieces, pieces[1:]))
                    # At most two exposed pieces have a parent in each
                    # geometric interval [w*(9/8)^i, w*(9/8)^(i+1)).
                    steps, lower, upper = 0, w, 9*(b-a)
                    while lower <= upper:
                        lower *= 9
                        upper *= 8
                        steps += 1
                    assert len(pieces) <= 2 + 2*steps
                    cases += 1
    return cases


def phase(tolerance):
    """Enumerate all reachable lengths, including both children at each step."""
    h, depth = 2**14, 9
    sizes = {h << depth}
    for j in range(depth):
        average = h << (depth-j-1)
        children = set()
        for t in sizes:
            d = tolerance(t)
            children.update(range((t-d+1)//2, (t+d)//2+1))
        assert min(children) > 1
        assert max(abs(t-average) for t in children) <= 8*tolerance(average)
        sizes = children
    p = h-8*tolerance(h)-1
    assert p > h//2 and min(sizes) > p
    steps = p//(16*tolerance(h)+2)
    assert steps >= 2
    # Independent reachability by a bitset of possible cumulative shifts.
    shifts = 1
    for _ in range(steps-1):
        updated = 0
        for t in sizes:
            updated |= shifts << (t-p)
        assert updated.bit_length() <= p and not updated & 1
        shifts = updated
    return min(sizes), max(sizes), steps


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print("candidates", all_candidates(), "extract", extraction())
    for name, f in (("constant", lambda t: 32), ("root", isqrt),
                    ("capped", lambda t: min(96, isqrt(4*t)))):
        print(name, "grid", *transport(f), "phase", *phase(f))
