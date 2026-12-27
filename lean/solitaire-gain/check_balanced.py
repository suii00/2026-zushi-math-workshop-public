"""One-capacity cyclic firing. Compare a constructive proof and exact reachability."""
from functools import cache
from itertools import combinations_with_replacement, product
from random import Random


def bits(x):
    while x:
        yield x & -x
        x &= x-1


def possible(actions, start):
    # At every used point one can reach either deletion, or a point
    # whose colour differs. This is the closed-set condition.
    out = {}
    for take, give in actions:
        for x in bits(take):
            out[x] = out.get(x, 0) | (give or -1)
    for colour in (start, ~start):
        rest = sum(x for x in out if x & colour)
        while rest:
            bad = sum(x for x in bits(rest) if not out[x] & ~rest)
            if bad == rest:
                return False
            rest = bad
    return True


def solve(actions, start):
    """Actions are indexed, even with repeated labels. Return the actual order."""
    now = list(actions)
    undo = []
    while True:
        i = next((i for i, (a, b) in enumerate(now) if not a and b), None)
        if i is None:
            break
        x = now[i][1]
        now[i] = 0, 0
        for j, (a, b) in enumerate(now):
            if a & x:
                now[j] = a-x, b
                if possible(now, start):
                    undo.append((i, j, x))
                    break
                now[j] = a, b
        else:
            raise AssertionError("no legal reduction")

    # Decompose transfers into simple directed cycles.
    left = {i for i, (a, b) in enumerate(now) if a or b}
    loops = []
    while left:
        x = now[min(left)][0]
        trace = {}
        path = []
        while x not in trace:
            trace[x] = len(path)
            j = min(i for i in left if now[i][0] == x)
            path.append(j)
            x = now[j][1]
        cycle = path[trace[x]:]
        loops.append(cycle)
        left.difference_update(cycle)

    # Splice a cycle at a cut where its vertices have both colours.
    order = [i for i in range(len(now)) if not any(now[i])]
    while loops:
        for cycle in loops:
            area = sum(now[i][0] for i in cycle)
            s = start
            for j in range(len(order)+1):
                if s & area not in (0, area):
                    break
                if j < len(order):
                    a, b = now[order[j]]
                    s ^= a | b
            else:
                continue
            temp = s
            todo = set(cycle)
            word = []
            while todo:
                i = min(i for i in todo if temp & now[i][0] and not temp & now[i][1])
                todo.remove(i)
                a, b = now[i]
                temp ^= a | b
                word.append(i)
            assert temp == s
            order[j:j] = word
            loops.remove(cycle)
            break
        else:
            raise AssertionError("no splice")

    # A removed birth was temporarily retained in the word as a no-op.
    for i, j, x in reversed(undo):
        order.remove(i)
        pos = order.index(j)
        s = start
        for k in order[:pos]:
            a, b = now[k]
            s ^= a | b
        order.insert(pos+bool(s & x), i)
        now[i] = 0, x
        a, b = now[j]
        now[j] = a | x, b
    assert sorted(order) == list(range(len(actions)))
    s = start
    for i in order:
        a, b = actions[i]
        assert s & (a | b) == a
        s ^= a | b
    assert s == start
    return order


def brute(actions):
    @cache
    def go(s, rest):
        if not rest:
            return True
        for bit in bits(rest):
            a, b = actions[bit.bit_length()-1]
            if s & (a | b) == a and go(s ^ a ^ b, rest ^ bit):
                return True
        return False
    return lambda s: go(s, (1 << len(actions))-1)


def complete(n, k):
    # Enumerate just the actions with nonempty input. Balance forces
    # all omitted births uniquely. Identity actions are ignored.
    active = [(a, b) for a in range(1, 1 << n)
              for b in [0, *bits((1 << n)-1)] if not a & b]
    coords = list(bits((1 << n)-1))
    diff = {e: [int(bool(e[0] & u))-int(e[1] == u) for u in coords]
            for e in active}
    cases = accepted = nontrivial = 0
    for r in range(k+1):
        for rows in combinations_with_replacement(active, r):
            delta = [sum(ds) for ds in zip(*(diff[e] for e in rows))]
            if min(delta, default=0) < 0 or r+sum(delta) > k:
                continue
            word = rows+tuple((0, x) for x, count in zip(coords, delta)
                              for _ in range(count))
            check = brute(word)
            good = 0
            for s in range(1 << n):
                valid = possible(word, s)
                assert valid == check(s)
                good += valid
            assert good
            cases += 1
            nontrivial += good < 1 << n
            accepted += good
    print("exact", n, k, cases, accepted, nontrivial)


def generated():
    rng = Random(28)
    built = impossible = length = 0
    for n, k in product(range(2, 14), range(1, 81)):
        mask = (1 << n)-1
        word = []
        for _ in range(k):
            x = 1 << rng.randrange(n)
            y = rng.randrange(1 << n) & ~x
            word.append((y | x, 0))
            word.extend((0, z) for z in bits(y | x))
        # Merge a creation and a removal into one operation.
        rng.shuffle(word)
        arrivals = [j for j, (p, q) in enumerate(word) if q]
        for i, (a, b) in enumerate(word):
            if not a:
                continue
            for j in arrivals:
                out = word[j][1]
                if not a & out:
                    word[i] = a, out
                    word[j] = 0, 0
                    arrivals.remove(j)
                    break
        word = [e for e in word if any(e)]
        s = rng.randint(0, mask)
        if not possible(word, s):
            impossible += 1
            # Test a state satisfying all terminal components.
            s = next(t for t in range(mask+1) if possible(word, t))
        length += len(solve(word, s))
        built += 1
    print("replays", built, length, "changed start", impossible)
    for j in range(1, 4):
        word = [(0, 3), (2, 1), (1, 2), (3, 0)]*j
        check = brute(word)
        assert not any(check(s) for s in range(4))
    print("two outputs", 3)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    complete(3, 8)
    complete(4, 5)
    generated()
