"""Problem 13. Polynomial-time construction of a finite-capacity schedule SLP.

Moves are pairs (source, output_tuple). No output may return to the source.
The result is (rules, start), where each rule is empty (), a move (a,), or
a pair (left, right) of earlier rule indices. See SLP.md.
"""

from collections import deque
from math import lcm


def check_instance(moves, counts, x, t, b):
    n = len(b)
    if (len(x) != n or len(t) != n or len(counts) != len(moves)
            or any(type(v) is not int or v < 0 for v in (*x, *t, *counts))
            or any(type(k) is not int or k <= 0 for k in b)
            or any(max(y, z) > k for y, z, k in zip(x, t, b))):
        raise ValueError("Invalid states, counts or capacities")
    final = list(x)
    for (p, out), r in zip(moves, counts):
        if (type(p) is not int or not 0 <= p < n or len(out) != n or out[p] != 0
                or any(type(v) is not int or not 0 <= v <= k for v, k in zip(out, b))):
            raise ValueError("Invalid one-input move")
        final[p] -= r
        for v, z in enumerate(out):
            final[v] += z*r
    if final != list(t):
        raise ValueError("Balance fails")


def explore(graph, starts):
    """Breadth-first predecessor map in a directed graph. Edges are (move, target)."""
    parent = {v: None for v in sorted(starts)}
    queue = deque(parent)
    while queue:
        v = queue.popleft()
        for a, w in graph[v]:
            if w not in parent:
                parent[w] = (a, v)
                queue.append(w)
    return parent


def marks(moves, r, s, t, b, test_only=False):
    """Two-entry criterion assuming balance. None for failure, otherwise minimal marks."""
    active = {p for a, (p, _) in enumerate(moves) if r[a]}
    ends = {v for v in active if t[v] < b[v]}
    initial = {v for v in active if s[v]}
    one = set()
    # The two special vertices are -1 (final vacancy), -2 (initial seed).
    for skip in [-1, -2]+[a for a, k in enumerate(r) if k == 1]:
        graph = {v: [] for v in active}
        for a, (p, out) in enumerate(moves):
            if r[a] and a != skip:
                graph[p].extend((a, v) for v in sorted(active) if out[v])
        from_end = set(explore(graph, ends if skip != -1 else ()))
        pos = initial if skip != -2 else set()
        if set(explore(graph, from_end | pos)) != active:
            return None
        if test_only or skip == -2 or from_end == active:
            continue
        reverse = {v: [] for v in active}
        for v in active:
            for a, w in graph[v]:
                reverse[w].append((a, v))
        for v in active - from_end:
            one.add(frozenset(explore(reverse, [v])))
    return sorted((m for m in one if not any(z < m for z in one)), key=min)


def choose(moves, r, s, t, b):
    """A feasible first move, only needed if neither major batch rule applies."""
    for a, (p, out) in enumerate(moves):
        if r[a] and s[p] and all(x+z <= cap for x, z, cap in zip(s, out, b)):
            new = [x+z for x, z in zip(s, out)]
            new[p] -= 1
            tail = list(r)
            tail[a] -= 1
            if marks(moves, tail, new, t, b, test_only=True) is not None:
                return a
    raise AssertionError("A feasible instance has no first move")


class Grammar:
    def __init__(self, m):
        self.rules = [()]
        self.names = {}
        self.letters = [self.add((a,)) for a in range(m)]

    def add(self, rule):
        if rule not in self.names:
            self.names[rule] = len(self.rules)
            self.rules.append(rule)
        return self.names[rule]

    def concat(self, nodes):
        answer = 0
        for node in nodes:
            if node:
                answer = self.add((answer, node)) if answer else node
        return answer

    def power(self, node, count):
        assert count >= 0
        factors = []
        while node and count:
            if count % 2:
                factors.append(node)
            count //= 2
            if count:
                node = self.add((node, node))
        return self.concat(factors)

    def finish(self, blocks):
        """Discard unused subtrees without changing the topological rule order."""
        root = self.concat(blocks)
        live = {root}
        for i in reversed(range(len(self.rules))):
            if i in live and len(self.rules[i]) == 2:
                live.update(self.rules[i])
        names, rows = {}, []
        for i, rule in enumerate(self.rules):
            if i in live:
                names[i] = len(rows)
                rows.append(tuple(names[j] for j in rule) if len(rule) == 2 else rule)
        return tuple(rows), names[root]


class Policy:
    """A common acyclic policy for all side branches. Costs use one denominator."""

    def __init__(self, moves, r, s, t, b, grammar):
        self.moves, self.b, self.grammar = moves, b, grammar
        slack = [max(1, cap-y) for cap, y in zip(b, s)]
        unit = lcm(*slack, *(v for v in r if v))
        cost = [unit//k for k in slack]
        rule = [None]*len(b)
        for _ in range(len(b)):
            prev, cost = cost, cost.copy()
            for a, (p, out) in enumerate(moves):
                if r[a]:
                    price = unit//r[a]+sum(d*z for d, z in zip(out, prev))
                    if price < cost[p]:
                        rule[p], cost[p] = a, price
            if cost == prev:
                break
        self.rule, self.cost, self.unit = rule, cost, unit
        self.order = sorted((v for v, a in enumerate(rule) if a is not None),
                            key=lambda v: cost[v])  # children before parents
        self.uses, self.exits = {}, {}
        for p in self.order:
            a = rule[p]
            out = moves[a][1]
            assert all(not z or c < cost[p] for z, c in zip(out, cost))
            assert cost[p] == unit//r[a]+sum(d*z for d, z in zip(out, cost))
            self.uses[p], self.exits[p] = self.profile(a)
        excess = sum(max(0, y-z)*c for y, z, c in zip(s, t, cost))
        for (p, out), k in zip(moves, r):
            if k:
                gap = unit//k+sum(d*z for d, z in zip(out, cost))-cost[p]
                assert gap >= 0
                excess += k*gap
        assert excess <= (len(b)+len(moves))*unit

    def profile(self, a, omit=None):
        """Count the selected root move and all side branches, excluding a passed token."""
        uses, exits = [0]*len(self.moves), [0]*len(self.b)
        uses[a] = 1
        for v, k in enumerate(self.moves[a][1]):
            copies = k-int(v == omit)
            assert copies >= 0
            if not copies:
                continue
            if self.rule[v] is None:
                exits[v] += copies
            else:
                for i, z in enumerate(self.uses[v]):
                    uses[i] += copies*z
                for i, z in enumerate(self.exits[v]):
                    exits[i] += copies*z
        return uses, exits

    def word(self, a, omit, s):
        """Build a root edge using at most two common sets of subtree words."""
        g = self.grammar

        def assemble(i, state, skip, pre, post):
            before, after = [], []
            for v in self.order:
                k = self.moves[i][1][v]
                copies = k-int(v == skip)
                if copies:
                    early = max(0, state[v]+k-self.b[v])
                    assert 0 <= early <= copies
                    before.append(g.power(pre[v], early))
                    after.append(g.power(post[v], copies-early))
            return g.concat([*reversed(before), g.letters[i], *after])

        def trees(state):
            result = {}
            for v in self.order:
                result[v] = assemble(self.rule[v], state, None, result, result)
            return result

        # The second pass uses the changed input and designated output. Terminal
        # changes never affect subtree words. All other strict descendants have
        # their original values when a child is called, by the reversed order.
        post = list(s)
        post[self.moves[a][0]] -= 1
        if omit is not None:
            post[omit] += 1
        return assemble(a, s, omit, trees(s), trees(post))


def components(moves, r, s, b, high):
    """Return an ordered list of cycle edges, or all singleton SCCs in DAG order."""
    graph = [[] for _ in b]
    for a, (p, out) in enumerate(moves):
        if r[a] >= high:
            graph[p].extend((a, v) for v, z in enumerate(out) if z)
    reach = [explore(graph, [p]) for p in range(len(b))]
    single = []
    for p in sorted(range(len(b)), key=lambda v: -len(reach[v])):
        internal = [(a, w) for a, w in graph[p] if p in reach[w]]
        if not internal:
            single.append(p)
            continue
        if not s[p]:
            continue
        for a, w in internal:
            if s[w] >= b[w]:
                continue
            # Start with a positive-to-vacant edge. Take a simple path back.
            path = []
            v = p
            while v != w:
                i, q = reach[w][v]
                path.append((i, v))
                v = q
            cycle = [(a, w), *reversed(path)]
            # The first edge leaves a path of precedence constraints.
            before = [set() for _ in cycle]
            for j in range(2, len(cycle)):
                u = moves[cycle[j][0]][0]
                if s[u]:
                    before[j-1].add(j)
                else:
                    before[j].add(j-1)
            todo = set(range(1, len(cycle)))
            order = [cycle[0]]
            while todo:
                j = min(i for i in todo if not todo.intersection(before[i]))
                todo.remove(j)
                order.append(cycle[j])
            return order, None
    return None, single


def candidate(moves, r, s, minima, single, large):
    for p in single:
        if not s[p]:
            continue
        protected = next((group for group in minima if p in group
                          and not any(s[v] for v in group if v != p)), None)
        for a, (q, out) in enumerate(moves):
            if q != p or r[a] < large:
                continue
            if protected and s[p] == 1:
                w = next((v for v in sorted(protected) if out[v]), None)
                if w is not None:
                    return a, w, 1
            else:
                return a, None, s[p]-int(protected is not None)
    return None


def batch(moves, r, s, t, b, edges, first_limit, guaranteed, grammar):
    """Take as many copies as possible subject to simple sufficient inequalities."""
    policy = Policy(moves, r, s, t, b, grammar)
    one, h = [0]*len(r), [0]*len(s)
    pieces = []
    incoming = set()
    for a, w in edges:
        uses, exits = policy.profile(a, w)
        if w is not None:
            incoming.add(w)
        for i, k in enumerate(uses):
            one[i] += k
        for i, k in enumerate(exits):
            h[i] += k
        pieces.append((a, w, exits))
    # Reserve two copies of every used type, and one slot for a passed token
    # at each initially non-full destination. The proof guarantees this many.
    bounds = [(r[i]-2)//k for i, k in enumerate(one) if k]
    for v, k in enumerate(h):
        if k:
            slack = b[v]-s[v]
            bounds.append((slack-int(slack > 0 and v in incoming))//k)
    if first_limit is not None:
        bounds.append(first_limit)
    copies = min(bounds)
    assert copies >= guaranteed >= 1

    state, body = list(s), []
    for a, w, exits in pieces:
        p = moves[a][0]
        assert state[p] > 0
        assert all(y+z+int(v == w) <= b[v]
                   for v, (y, z) in enumerate(zip(state, exits)))
        body.append(policy.word(a, w, state))
        state[p] -= 1
        if w is not None:
            state[w] += 1
        for v, k in enumerate(exits):
            state[v] += k
    return grammar.power(grammar.concat(body), copies), [k*copies for k in one]


def schedule(moves, counts, x, t, b, stats=None):
    """Return (rules, start). Malformed or impossible inputs raise ValueError."""
    check_instance(moves, counts, x, t, b)
    if stats is None:
        stats = set()
    n, m = len(x), len(moves)
    total = m+n
    high = 8*total
    bound = 1+m*high+total
    large = 8*high*bound
    s, r = list(x), list(counts)
    grammar = Grammar(m)
    blocks = []
    while any(r):
        minima = marks(moves, r, s, t, b)
        if minima is None:
            if blocks:
                raise AssertionError("A batch lost suffix feasibility")
            raise ValueError("Two-entry condition fails")
        cycle, single = components(moves, r, s, b, high)
        if cycle:
            stats.add("cycle")
            guaranteed = min(r[a] for a, _ in cycle)//(4*total)
            node, used = batch(moves, r, s, t, b, cycle, None, guaranteed, grammar)
        elif (choice := candidate(moves, r, s, minima, single, large)) is not None:
            a, w, limit = choice
            stats.add("transfer" if w is not None else "root")
            guaranteed = min(limit, r[a]//(4*bound))
            node, used = batch(moves, r, s, t, b, [(a, w)], limit, guaranteed, grammar)
            assert all(not k or r[i] >= high for i, k in enumerate(used))
        else:
            a = choose(moves, r, s, t, b)
            stats.add("activate" if r[a] >= large else "small")
            copies = 1
            # Consecutive small steps of one type can also be grouped if
            # the input remains positive and two copies of the type remain.
            if 3 <= r[a] < large:
                p, out = moves[a]
                caps = [(b[v]-s[v])//z for v, z in enumerate(out) if z]
                copies = max(1, min([s[p]-1, r[a]-2]+caps))
            node = grammar.power(grammar.letters[a], copies)
            used = [0]*m
            used[a] = copies

        blocks.append(node)
        for a, (p, out) in enumerate(moves):
            if used[a]:
                r[a] -= used[a]
                s[p] -= used[a]
                for v, k in enumerate(out):
                    s[v] += used[a]*k
        assert all(0 <= y <= k for y, k in zip(s, b))
        assert all(z >= 0 for z in r)
    assert s == list(t)
    return grammar.finish(blocks)
