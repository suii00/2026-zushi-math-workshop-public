"""Problem 13. Verify two lower bounds on a nine-vertex piece and replay sharp constructions."""
from collections import deque
from functools import cache
from itertools import product

EDGES = ((0, 1), (1, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 5))
I = {1, 3, 4, 6, 8}
DUAL = dict(zip("DCUL", "LUCD"))


def potential(w, second):
    if not w:
        return 0
    p = w[0]
    loss = w.startswith(("DUC", "CUC"))
    if second:
        first = dict(D=2, C=-3, U=3, L=-2)[p]
        return first + (len(w) >= 2) * (1 + (p in "DC")) - loss - (w == "UC")
    extra = len(w) >= 3 and w[:2] in ("UC", "LC")
    return (3 if p in "DU" else -3) + (len(w) >= 2) - loss + extra


def machine(second):
    # Each entry gives (next state, increment). Merge equal continuation functions.
    states = {}

    def build(w):
        if len(w) == 3:
            residual = ((0, 0),) * 4
        else:
            residual = tuple((build(w+c), potential(w+c, second)-potential(w, second))
                             for c in "DCUL")
        key = (second and w == "L", residual)
        return states.setdefault(key, len(states))

    start = build("")
    transit = []
    for special, residual in states:
        transit.append((special, dict(zip("DCUL", residual))))
    assert start == len(transit) - 1 and len(transit) == (7 if second else 6)
    for length in range(5):
        for word in product("DCUL", repeat=length):
            i, total = start, 0
            for c in word:
                i, delta = transit[i][1][c]
                total += delta
            w = "".join(word)
            assert total == potential(w, second)
            assert transit[i][0] == (second and w == "L")
    return start, transit


@cache
def moves(mask):
    """All ordinary jumps and all projections at every vertex, starting from mask."""
    adj = [[] for _ in range(9)]
    for a, b in EDGES:
        adj[a].append(b)
        adj[b].append(a)
    internal, actions = [], [[] for _ in range(9)]
    for b in range(9):
        toggle = mask ^ (1 << b)
        if not mask & (1 << b):
            actions[b].append((toggle, "C"))
            continue
        actions[b].append((toggle, "D"))
        for a in adj[b]:
            v = toggle ^ (1 << a)
            if not mask & (1 << a):
                actions[b].append((v, "L"))
                continue
            actions[b].append((v, "U"))
            for z in adj[b]:
                if not mask & (1 << z):
                    internal.append(v | (1 << z))
    return internal, actions


def lower(root, second):
    initial, table = machine(second)
    # The last two fields encode left and right boundary letters.
    rules = []
    for mask in range(512):
        internal, actions = moves(mask)
        arcs = [(v, 2, "", "") for v in internal]
        arcs += [(v, 1, c, "") for v, c in actions[0]]
        arcs += [(v, 1, "", DUAL[c]) for v, c in actions[3]]
        if root is not None:
            arcs += [(v, 2 * (c != "C"), "", "") for v, c in actions[root]]
            if root in (0, 3) and mask & (1 << root):
                for c in "LU":
                    # U or L at the root using the edge to the next piece.
                    arcs.append((mask ^ (1 << root), 1, c if root == 0 else "",
                                 DUAL[c] if root == 3 else ""))
        rules.append(arcs)

    def steps(state):
        mask, l, r = state
        for v, w, a, b in rules[mask]:
            i, p = table[l][1][a] if a else (l, 0)
            j, q = table[r][1][b] if b else (r, 0)
            yield (v, i, j), w+p-q

    start = 511, initial, initial
    dist = {start: 0}
    queue = deque([start])
    while queue:
        state = queue.popleft()
        for nxt, w in steps(state):
            d = dist[state]+w
            if nxt not in dist or d < dist[nxt]:
                dist[nxt] = d
                queue.append(nxt)
    # Check the certificate on every transition, including those with negative weight.
    assert dist[start] == 0
    best = None
    for state, d in dist.items():
        for nxt, w in steps(state):
            assert dist[nxt] <= d+w
        mask, l, r = state
        if any(mask & (1 << x) and mask & (1 << y) for x, y in EDGES):
            continue
        if second:
            d += int(table[l][0] and bool(mask & 1))
            d -= int(table[r][0] and not mask & 8)
        else:
            d += 2 * ((mask >> 2) & 1)
        best = d if best is None else min(best, d)
    return best


# Each token a or b refers to the left or right boundary of this piece.
ROWS = {
    "A": "aD 210 401 654 876",
    "B": "bD 123 401 654 876",
    "C": "aU4 210 654 401 876",
    "D": "bD 123 401 854 765 540 aL4",
    "E": "aD 210 401 bL2 123 654 876",
    "F": "aU4 210 bL2 654 401 123 876",
    "G": "bU2 012 540 aL4 765 456",
    "H": "bD 123 401 aC 854 045 654",
    "J": "aD 540 104 321 bC 765 456",
    "K": "aU4 210 bL2 854 045 654",
    "M": "aD 210 aU4 bL2 654 876",
    "P": "U04 210 aL1 654 876",
    "Q": "U12 aL1 bL2 210 401 654 876",
    "R": "U45 aL4 765 540 104 321 bC",
    "S": "U67 456 104 321 bC",
    "T": "U78 458 104 321 bC",
    "V": "U04 210 bL2 654 876 aX",
    "W": "U58 045 210 aL4 bL2 U56",
    "Y": "U12 aL1 bL2 210 401 bC 654 876",
}


def pattern(k, root, t):
    if root == 4 or (root == 0 and not t):
        prefix = "PB"
    elif root in (1, 2):
        prefix = "YMAB" if t else "QAB"
    elif root in (0, 5):
        prefix = ("VAB" if root == 0 else "WAB") if t else "RCB"
    else:
        lead = "S" if root == 6 else "T"
        pairs = max(0, t-1)
        return lead + ("K" if t else "F") + "JK"*pairs + "E"*(k-3-2*pairs) + "A"
    pairs = t - int(prefix[0] in "VWY")
    return prefix + "GH"*pairs + "D"*(k-len(prefix)-2*pairs)


def replay(k, root, t):
    rows = pattern(k, root, t)
    assert len(rows) == k and root != 3
    edges = set()
    for i in range(k):
        edges.add(frozenset(((i, 3), ((i+1) % k, 0))))
        edges.update(frozenset(((i, a), (i, b))) for a, b in EDGES)
    occupied = set(product(range(k), range(9)))
    pending = [deque(ROWS[c].split()) for c in rows]
    cost = 0
    while any(pending):
        for i, word in enumerate(pending):
            if not word or word[0][0] == "b":
                continue
            token = word[0]
            if token[0] == "a":
                j = (i-1) % k
                if not pending[j] or pending[j][0][0] != "b":
                    continue
                other = pending[j].popleft()
                p, q = (i, 0), (j, 3)
                assert other[1] == DUAL["L" if token == "aX" else token[1]]
                if token == "aX":
                    jump = (p, q)
                elif token[1] in "UL":
                    jump = (q, p, (i, int(token[2])))
                    if token[1] == "U":
                        jump = jump[::-1]
                else:
                    jump = (p, q, (j, int(other[2])))
                    if token[1] == "C":
                        jump = jump[::-1]
            elif token[0] == "U":
                jump = tuple((i, int(x)) for x in token[1:])
            else:
                jump = tuple((i, int(x)) for x in token)
            word.popleft()
            assert len(set(jump)) == len(jump)
            assert all(frozenset(e) in edges for e in zip(jump, jump[1:]))
            a, b, *z = jump
            occupied.remove(a)
            occupied.remove(b)
            if z:
                assert z[0] not in occupied
                occupied.add(z[0])
            else:
                assert (0, root) in jump
            cost += 1
            break
        else:
            raise AssertionError(rows)
    assert all(not edge <= occupied for edge in edges)
    assert sum(v == 2 for i, v in occupied) == t
    if t == 0:
        assert all(v in I for i, v in occupied)
    assert cost == 6*k-3-t


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    for second in (False, True):
        result = [lower(x, second) for x in [None, *range(9)]]
        print("Q" if second else "P", result)
        if second:
            assert result == [11, 6, 7, 7, 5, 7, 6, 6, 6, 6]
        else:
            assert result[0] == 12 and min(result[1:]) >= 5
    count = 0
    for k in range(3, 20):
        for x in (0, 1, 2, 4, 5, 6, 7, 8):
            for t in range((k-(2 if x in (1, 2, 4) else 1))//2 + 1):
                replay(k, x, t)
                count += 1
    print("replays", count)
