"""Cross-check paper equations (35)–(37) on the unscaled heap, with both pass rules."""


def mex(options):
    values = set(options)
    missing = 0
    while missing in values:
        missing += 1
    return missing


def review(a, n, positive):
    steps = (a, 2*a*n, (2*n+1)*a)
    last = 4 if n == 1 else 19 if n == 2 else 6*n + 4
    last_reverse = last - 1 if n <= 2 else last
    def witness(k):
        return a*k if positive else a*(k+1)-1
    threshold = witness(last)+1
    period = 4*a*n
    largest = max(steps)
    # Once the preceding move window repeats, both recursions repeat indefinitely.
    start = threshold + largest
    end = start + period + 2*largest
    g, h = [], []
    for x in range(end+1):
        prev = [x-s for s in steps if s <= x]
        g.append(mex(g[z] for z in prev))
        values = [h[z] for z in prev]
        pass_allowed = x > 0 if positive else bool(prev)
        if pass_allowed:
            values.append(g[x])
        h.append(mex(values))
    for row in (g, h):
        assert row[start:start+largest] == row[start+period:start+period+largest]
    last_past, last_future = -1, -1
    for x in range(start + period + largest):
        assert g[x] == 2*((x//(2*a*n))%2) + (x//a)%2
        assert g[x] == mex(g[x+s] for s in steps)
        if h[x] != mex(h[x-s] for s in steps if s <= x):
            last_past = x
        if h[x] != mex(h[x+s] for s in steps):
            last_future = x
    assert (last_past, last_future) == (witness(last), witness(last_reverse))
    # Least starting index for this specific period, independent of mex failures.
    last_period_miss = max(x for x in range(start+largest) if h[x] != h[x+period])
    assert last_period_miss == witness(last-1 if n <= 2 else last)
    return end+1


if __name__ == "__main__":
    heaps = sum(review(a,n,positive)
                for a in range(1,9) for n in range(1,25) for positive in (False,True))
    print(f"all 384 games, {heaps:,} heap values, both terminal rules")
    print("checked (35) everywhere, separate last failures of (36)/(37), and period windows")
