"""Greedy matchings for the (a,b,c,u,e,v) sections of CN(6,2). Python 3.12."""
from collections import defaultdict
from dataclasses import dataclass
from math import lcm
from pathlib import Path
import runpy

CAP = 28


@dataclass
class Mates:
    """At h, the signed offsets of the mates of L_h and R_h, or None."""
    history: list
    start: int
    period: int

    def __call__(self, h):
        if h >= self.start:
            h = self.start + (h-self.start) % self.period
        return self.history[h]


def permission(m, b, tables):
    # A move decreasing fixed coordinates can leave (u,v) unchanged (point),
    # decrease v or keep it (left), or decrease u or keep it (right).
    point = [tables[m, i] for i in range(b)]
    left, right = [], []
    if m & 1:
        left.append(tables[m-1, b])
        point.extend(tables[m-1, i] for i in range(b))
    if m & 2:
        right.append(tables[m-2, b])
        point.extend(tables[m-2, i] for i in range(b))
    if m & 4:
        left.append(tables[m-4, b])
        right.append(tables[m-4, b])

    def allowed(u, v):
        for row in left:
            offset = row(u)[0]
            if offset is not None and offset <= v-u:
                return False
        for row in right:
            offset = row(v)[1]
            if offset is not None and offset <= u-v:
                return False
        return all(row(u)[0] != v-u for row in point)

    lower = point + left + right
    start = max((row.start for row in lower), default=0)
    period = lcm(*(row.period for row in lower))
    return allowed, start, period


def plan(allowed, h, r, s):
    pairs = [(0, j) for j in range(s+1)] + [(i, 0) for i in range(1, r+1)]
    return [(i, j) for i, j in pairs if allowed(h+i, h+j)]


def step(h, r, edges, state, output=None, trace=None):
    # Left bit = matched. Right bit = available.
    x, y = state[:r] + [0], state[r:] + [1]
    for i, j in edges:
        if trace is not None:
            trace[h, i, j].add((x[i], y[j]))
        if not x[i] and y[j]:
            x[i], y[j] = 1, 0
            if output is not None:
                assert output[h+i][0] is None and output[h+j][1] is None
                output[h+i][0], output[h+j][1] = j-i, i-j
    return x[1:] + y[1:]


def wiring(r, s, plans, orbit):
    """Follow the same swaps across all phases of a periodic orbit."""
    trace = defaultdict(set)
    for state in orbit:
        for k, edges in enumerate(plans):
            state = step(k, r, edges, state, trace=trace)
    labels = list(range(r+s))
    for k, edges in enumerate(plans):
        x, y = labels[:r] + [None], labels[r:] + [None]
        for i, j in edges:
            if (0, 1) in trace[k, i, j]:
                assert (1, 0) not in trace[k, i, j]
                x[i], y[j] = y[j], x[i]
        labels = x[1:] + y[1:]
    varying = {i for i in range(r+s) if len({row[i] for row in orbit}) > 1}
    assert {labels[i] for i in varying} == varying
    for u, v in zip(orbit, orbit[1:] + orbit[:1]):
        assert all(u[labels[i]] == v[i] for i in varying)
    cycles = []
    while varying:
        i, cycle = min(varying), []
        while i in varying:
            varying.remove(i)
            cycle.append(i)
            i = labels[i]
        cycles.append(cycle)
    assert lcm(*(len(c) for c in cycles)) % len(orbit) == 0
    return cycles


def solve(m, b, tables):
    # Bounds for u-v and v-u respectively.
    r, s = b + (m == 1), b + (m == 2)
    allowed, start, period = permission(m, b, tables)
    state = [0]*r + [1]*s
    output = defaultdict(lambda: [None, None])
    seen, states, plans = {}, [], []
    h = 0
    while True:
        key = h % period, tuple(state)
        if h >= start:
            if key in seen:
                break
            seen[key] = h
        states.append(state)
        edges = plan(allowed, h, r, s)
        if h >= start + period:
            assert edges == plans[h-period]
        plans.append(edges)
        state = step(h, r, edges, state, output)
        h += 1

    first = seen[key]
    orbit = states[first:h:period]
    assert h-first == period * len(orbit)
    cycles = wiring(r, s, plans[first:first+period], orbit)
    if len(orbit) > 1:
        print("m", m, "b", b, "T", period, "cut", first,
              "factor", len(orbit), "cycles", cycles)

    # The mate of a vertex with index h may have been assigned at h-max(r,s).
    span = max(r, s)
    for i in range(span):
        state = step(h+i, r, plans[first + i%period], state, output)
    history = [tuple(output[i]) for i in range(h+span)]
    a, length = first+span, h-first
    p = next(p for p in range(1, length+1) if length % p == 0
             and history[a:-p] == history[a+p:])
    while a and history[a-1] == history[a-1+p]:
        a -= 1
    return Mates(history, a, p)


def compare(tables, count):
    # Round 26 uses a different algorithm, packing all b into one integer.
    old = Path(__file__).resolve().parents[2] / "research-round-26/simplicial/tail.py"
    code = runpy.run_path(str(old))
    assert CAP <= code["CAP"]
    mask = (1 << (CAP+1)) - 1
    swap, complete = code["SWAP"], code["complete"]
    state = [code["EMPTY"]] * (CAP+5)
    for h in range(count):
        expected = [[0]*8 for _ in range(CAP+4)]
        for (m, b), row in tables.items():
            x, y = row(h)
            assert tables[swap[m], b](h) == (y, x)
            if x is not None:
                assert row(h+x)[1] == -x
                if x >= 0:
                    expected[x][m] |= 1 << b
        left = [state[1][m] for m in swap]
        for d, target in enumerate(expected):
            up = state[d+1]
            q = [bits & mask for bits in complete(up, left)]
            assert q == target, (h, d)
            left = [x | y for x, y in zip(left, q)]
            state[d] = [x | y for x, y in zip(up, q)]
    print("compared", count*(CAP+4)*8*(CAP+1), "positions")


def main():
    tables = {}
    for b in range(CAP+1):
        for m in range(8):
            tables[m, b] = solve(m, b, tables)
    print("m=7 periods", *(tables[7, b].period for b in range(CAP+1)))
    print("m=7 common", lcm(*(tables[7, b].period for b in range(CAP+1))))
    print("all common", lcm(*(row.period for row in tables.values())))
    compare(tables, 2048)


if __name__ == "__main__":
    main()
