"""Problem 13. Verify a fixed one-input SLP and query its word, without a scheduler."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Summary:
    length: int
    counts: tuple
    delta: tuple
    low: tuple
    high: tuple


def plus(a, b):
    return tuple(v+w for v, w in zip(a, b))


def concatenate(a, b):
    return Summary(a.length+b.length, plus(a.counts, b.counts), plus(a.delta, b.delta),
                   tuple(min(v, w+d) for v, w, d in zip(a.low, b.low, a.delta)),
                   tuple(max(v, w+d) for v, w, d in zip(a.high, b.high, a.delta)))


def within(v, bound):
    return type(v) is int and 0 <= v < bound


class Index:
    """Check all constraints by prefix extrema. All query indices are zero-based."""

    def __init__(self, moves, counts, x, t, b, rules, start):
        n, m = len(b), len(moves)
        if (not (len(x) == len(t) == n and len(counts) == m)
                or any(type(v) is not int or v <= 0 for v in b)
                or any(not within(y, cap+1) for state in (x, t) for y, cap in zip(state, b))
                or any(type(k) is not int or k < 0 for k in counts)):
            raise ValueError("Invalid instance")
        empty = Summary(0, (0,)*m, (0,)*n, (0,)*n, (0,)*n)
        actions = []
        for i, (p, out) in enumerate(moves):
            if (not within(p, n) or len(out) != n or out[p] != 0
                    or any(not within(k, cap+1) for k, cap in zip(out, b))):
                raise ValueError("Invalid action")
            delta = tuple(k-int(v == p) for v, k in enumerate(out))
            actions.append(Summary(1, tuple(int(i == j) for j in range(m)), delta,
                                   tuple(min(0, k) for k in delta), tuple(max(0, k) for k in delta)))
        self.rules = tuple(tuple(rule) for rule in rules)
        self.rows = []
        for i, rule in enumerate(self.rules):
            if len(rule) == 0:
                entry = empty
            elif len(rule) == 1 and within(rule[0], m):
                entry = actions[rule[0]]
            elif len(rule) == 2 and all(within(v, i) for v in rule):
                entry = concatenate(self.rows[rule[0]], self.rows[rule[1]])
            else:
                raise ValueError("Invalid SLP rule")
            self.rows.append(entry)
        if not within(start, len(self.rules)):
            raise ValueError("Invalid start rule")
        result = self.rows[start]
        if result.counts != tuple(counts) or plus(x, result.delta) != tuple(t):
            raise ValueError("Wrong multiplicities or endpoints")
        if any(y < 0 for y in plus(x, result.low)):
            raise ValueError("Negative count")
        if any(y > cap for y, cap in zip(plus(x, result.high), b)):
            raise ValueError("Capacity exceeded")
        self.x, self.top, self.length = tuple(x), start, result.length

    def at(self, j):
        """Return (move, state before, state after) for step j."""
        if not within(j, self.length):
            raise IndexError("No such step")
        state, v = self.x, self.top
        while len(self.rules[v]) == 2:
            left, right = self.rules[v]
            part = self.rows[left]
            if j < part.length:
                v = left
            else:
                v, j, state = right, j-part.length, plus(state, part.delta)
        return self.rules[v][0], state, plus(state, self.rows[v].delta)

    def prefix(self, length):
        """Return (state, action-count vector) after the first length steps."""
        if not within(length, self.length+1):
            raise IndexError("Invalid prefix length")
        state, v = self.x, self.top
        used = (0,)*len(self.rows[v].counts)
        while length:
            part = self.rows[v]
            if part.length == length:
                return plus(state, part.delta), plus(used, part.counts)
            left, right = self.rules[v]
            part = self.rows[left]
            if length <= part.length:
                v = left
            else:
                state, used = plus(state, part.delta), plus(used, part.counts)
                v, length = right, length-part.length
        return state, used

    def select(self, a, k):
        """Position of the k-th occurrence of action a, counting from zero."""
        counts = self.rows[self.top].counts
        if not within(a, len(counts)) or not within(k, counts[a]):
            raise IndexError("No such occurrence")
        v, skipped = self.top, 0
        while len(self.rules[v]) == 2:
            left, right = self.rules[v]
            part = self.rows[left]
            if k < part.counts[a]:
                v = left
            else:
                v, k, skipped = right, k-part.counts[a], skipped+part.length
        return skipped
