"""One new edge in a binary block tree. Standard Python 3.12."""

from collections import deque
from functools import cache
from itertools import product

from check_square_extensions import edges, transitions


def label(state, letter):
    """Weak necessary condition on an optimal exterior word."""
    if not letter:
        return state
    if state == "":
        return letter if letter in "DU" else "!"
    if state == "D":
        return "DU" if letter == "U" else "!"
    if state == "U":
        return "!" if letter == "L" else "*"
    return "*" if state == "*" else "!"


def lower(square, twin, relax):
    """Forget all child information except the two labels."""
    moves = list(transitions(square, False))
    if twin:
        assert not square
        # Extra port 2 and the two possible jumps through the common parent.
        moves += [(4, 0, 1, "D", "", ""), (0, 4, 0, "C", "", ""),
                  (6, 0, 1, "U", "", ""), (4, 2, 1, "L", "", ""),
                  (4, 1, 1, "L", "", ""), (1, 4, 1, "L", "", "")]

    def child(state, letter):
        if relax and state:
            return "*"
        return label(state, letter)

    limit = 2 if relax else 3
    todo = [(31, "", "", "", 0)]
    states = set(todo)
    results = set()
    while todo:
        mask, w, left, right, cost = todo.pop()
        if left and right and all(not (mask >> i & mask >> j & 1)
                                  for i, j in edges(square)):
            if relax or not (mask & 16 and "D" in (left, right)):
                occupied = bool(mask & (5 if twin else 1))
                results.add((cost, w, occupied))
        for a, b, c, ext, l, r in moves:
            if mask & a != a or mask & b or cost + c > limit:
                continue
            p, q = child(left, l), child(right, r)
            if "!" in (p, q):
                continue
            new = mask ^ a ^ b, label(w, ext), p, q, cost + c
            if new not in states:
                states.add(new)
                todo.append(new)
    assert results
    for t, w, occupied in results:
        assert t == limit and w in ("D", "DU", "U", "*")
        assert w != "D" or occupied
    return len(states)


# Upper bounds on the excess over three paid moves per block.
NORMAL = {"D", "U", "UC", "UCC", "UCU", "UCUC"}
WORDS = NORMAL | {"", "C", "L"}
GOOD = {"D", "U", "UC"}
MARKS = "cudl"
DUAL = {"c": "u", "u": "c", "d": "l", "l": "d"}
TARGET = {0, 2, 3}
MASK = sum(1 << i for i in TARGET)


def update(table, key, value):
    if key in table and table[key] <= value:
        return False
    table[key] = value
    return True


def uniform(*tables):
    keys = set.intersection(*(set(t) for t in tables))
    return {k: max(t[k] for t in tables) for k in keys}


def adj(square, extra):
    graph = edges(square) + ([extra] if extra else [])
    return graph + [(v, u) for u, v in graph]


def local_moves(square, leaf, endpoint, extra):
    for step in transitions(square, leaf):
        yield (*step, None)
    if extra:
        graph = adj(square, extra)
        for i, j in graph:
            for v, k in graph:
                if j == v and i != k:
                    yield (1 << i) | (1 << j), 1 << k, 1, "", "", "", None
    if endpoint is None:
        # Just record a slot in the order of the letters.
        yield 0, 0, 0, "", "", "", "?"
        return
    a = 1 << endpoint
    yield 0, a, 0, "", "", "", "c"
    yield a, 0, 1, "", "", "", "d"
    for p, q in adj(square, extra):
        if p == endpoint:
            b = 1 << q
            yield a | b, 0, 1, "", "", "", "u"
            yield a, b, 1, "", "", "", "l"


@cache
def local(square=False, leaf=False, endpoint=None, extra=None):
    """Search one block with an optional extra jump or one marked slot."""
    moves = list(local_moves(square, leaf, endpoint, extra))
    start = (31, "", "", "", None)
    costs = {start: 0}
    todo = deque([start])
    result = {}
    while todo:
        state = todo.popleft()
        mask, w, left, right, slot = state
        if mask & MASK == mask and slot is not None:
            key = (w, left, right, *slot)
            update(result, key, costs[state] - 3)
        for a, b, c, e, f, g, mark in moves:
            if mask & a != a or mask & b or (mark and slot):
                continue
            new_words = w+e, left+f, right+g
            if any(t not in WORDS for t in new_words):
                continue
            record = (mark, len(w), len(left), len(right)) if mark else slot
            new = (mask ^ a ^ b, *new_words, record)
            if update(costs, new, costs[state] + c):
                todo.append(new)
    return result


def seed(square, leaf, endpoint=None, extra=None):
    """No marked child. Use only the normal minimum words below."""
    out = {}
    entries = local(square, leaf, endpoint, extra)
    for (w, l, r, m, i, _, _), value in entries.items():
        if leaf or (l in NORMAL and r in NORMAL):
            update(out, (w, i, m), value)
    return out


def lift(active):
    """Move one unpaired mark up by one level."""
    out = {}
    for (w, l, r, _, i, j, _), v in local().items():
        if r in NORMAL:
            for mark in MARKS:
                if (l, j, mark) in active:
                    update(out, (w, i, mark), v + active[l, j, mark])
    return out


def siblings(a, b):
    """Match the two marked child schedules at one common slot."""
    for (w, l, r, _, _, i, j), v in local().items():
        if w not in GOOD:
            continue
        for mark in MARKS:
            if (l, i, mark) in a and (r, j, DUAL[mark]) in b:
                cost = v + a[l, i, mark] + b[r, j, DUAL[mark]]
                if cost - int(mark in "dl") < 0:
                    return True
    return False


def ancestor(endpoint, below):
    """One end in the top block and one in its left subtree."""
    for (w, l, r, mark, _, i, _), v in local(endpoint=endpoint).items():
        if w in GOOD and r in NORMAL and (l, i, DUAL[mark]) in below:
            if v + below[l, i, DUAL[mark]] - int(mark in "dl") < 0:
                return True
    return False


def check_extra():
    # Each of these three words with a saving propagates up a level.
    for word in GOOD:
        assert any(l == word and r in NORMAL and w in GOOD and v <= 0
                   for (w, l, r, *_), v in local().items())
    # Remaining chords in a single block, after including all available 24.
    for chord, leaf in product(((0, 4), (1, 4)), (False, True)):
        options = seed(leaf, leaf, extra=chord)
        assert any(w in GOOD and v < 0 for (w, _, _), v in options.items())

    active = {}
    for i in range(5):
        table = uniform(seed(False, False, i), seed(True, True, i))
        for depth in range(3):
            active[i, depth] = table
            table = lift(table)
        assert active[i, 2] == table
    a = b = 0
    for (i, e), (j, d) in product(active, repeat=2):
        if i not in TARGET or j not in TARGET:
            assert siblings(active[i, e], active[j, d])
            a += 1
    for i, (j, d) in product(range(5), active):
        if i in TARGET and j in TARGET:
            continue
        if i == 4 and d == 0 and j in (0, 2):
            continue
        assert ancestor(i, active[j, d])
        b += 1
    # Parent 4 to child 2 is a strict saving when that child's 24 exists.
    for leaf in (False, True):
        assert ancestor(4, seed(True, leaf, 2))
    print("profiles", len(active), "siblings", a, "ancestor", b,
          "special", 2, "inside", 4)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for ring, pair in [(False, False), (True, False), (False, True)]:
        print("square", ring, "twins", pair, "states",
              lower(ring, pair, False), lower(ring, pair, True))
    check_extra()
