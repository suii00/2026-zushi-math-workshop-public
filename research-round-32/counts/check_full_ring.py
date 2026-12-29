"""Problem 13. Build and replay ten plays when any edges outside I x I may be added."""

from collections import defaultdict
from itertools import combinations, product
from random import Random

# Vertices are 9 * block + local label.
I = (1, 3, 4, 6, 8)
B = (0, 2, 5, 7)
EDGES = ((0, 1), (1, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8), (5, 8))

# left boundary a, right boundary b. A left L uses bD of the very last block.
HEAD = {
    0: "U01 321 540 765 856 aL4 bC",
    1: "U01 321 540 765 856 aL4 bC",
    2: "U12 401 654 876 bL2 210 aL1",
    3: "U32 012 540 765 856 aL4 bC 321",
    4: "U45 104 321 765 856 bC",
    5: "U58 765 456 104 321 bC",
    6: "U65 785 456 104 321 bC",
    7: "U78 658 045 210 854 aL1 bL2 123",
    8: "U58 765 456 104 321 bC",
}
PLAIN = {
    "DD": "aD 210 401 854 bL2 123 678",
    "UD": "aU4 210 854 401 bL2 123 678",
    "DU": "aD 540 104 321 765 856 bC",
    "UU": "aU4 854 765 540 104 321 bC",
}
END = {
    ("D", False): "aD 210 401 654 876",
    ("U", False): "aU4 210 654 401 876",
    ("D", True): "aD 540 104 321 765 856",
    ("U", True): "aU4 854 765 540 104 321",
}
FIRST_JUMP = ("210", "321", "012", "123", "104", "785", "456", "567", "458")
HOLE_ROOT = (2, 3, 0, 2, 0, 7, 4, 6, 4)


def points(i, labels):
    return tuple(9*i + int(t) for t in labels)


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def reflect(v, k, at):
    i, t = divmod(v, 9)
    shift = int(at in (1, 2, 3))
    if t in (1, 2, 3):
        return 9*((shift-i-1) % k) + (4-t)
    return 9*((shift-i) % k) + t


def ends(k, root):
    start = 2 if root in (2, 7) else 1
    stop = k-2 if root in (0, 1, 2, 3, 7) else k-1
    discount = 3 if root in (0, 1, 2) else 2
    return range(start, stop), discount


def base(k):
    result = {edge(9*i+u, 9*i+v) for i in range(k) for u, v in EDGES}
    result.update(edge(9*i+3, 9*((i+1) % k)) for i in range(k))
    return result


def color_h(types, witness, rng):
    """Choose plays for H rows. Each component has a sink or one directed cycle."""
    parent, options = {}, {}
    for i in types:
        if types[i] != "H":
            continue
        j = witness[9*i+7] // 9
        parity = 1 if i % 2 else 2
        options[i] = [parity, parity+2]
        if j != i and types.get(j) == "H":
            parent[i] = j
            options[i].append(5-parity if types.get(i-1) == "G" else 0)
        rng.shuffle(options[i])

    mark = {}
    for source in options:
        if source in mark:
            continue
        path, indices = [], {}
        i = source
        while i is not None and i not in mark and i not in indices:
            indices[i] = len(path)
            path.append(i)
            i = parent.get(i)
        if i in indices:
            cycle = path[indices[i]:]
            path = path[:indices[i]]
            blocked = set()
            for j in cycle:
                if j == cycle[-1]:
                    blocked.add(mark[cycle[0]])
                mark[j] = next(c for c in options[j] if c not in blocked)
                blocked = {mark[j]}
        for j in reversed(path):
            mark[j] = next(c for c in options[j] if c != mark.get(parent.get(j)))
    assert all(mark[i] != mark[j] for i, j in parent.items())
    return mark


def plan(k, root, witness, rng):
    middle, discount = ends(k, root)
    types, chosen = {}, [set() for _ in range(5)]
    for i in middle:
        j = 1 if i % 2 else 2
        a, h = points(i, "27")
        if a in witness:
            types[i] = "A"
            if witness[a] // 9 <= i:
                chosen[j].add(i)
                chosen[j+2].add(i)
        elif h in witness:
            types[i] = "H"
        else:
            types[i] = "G"
            chosen[j].add(i)
    for i, color in color_h(types, witness, rng).items():
        chosen[color].add(i)
    for s, active in enumerate(chosen):
        for i in active:
            assert i-1 not in active or types[i-1] == "H"
            assert s or (types[i] == "H" and types.get(i-1) != "G")
    return middle, discount, types, chosen


def play(k, root, witness, middle, kinds, active, short, features):
    rows = {0: HEAD[root]}
    if middle.start == 2:
        rows[1] = PLAIN["DU"]
    boundary = middle.stop
    if boundary == k-2:
        rows[k-1] = "bD 123 401 654 876"

    # Pairs of A and H rows. A borrows only an earlier or local hole.
    users = defaultdict(list)
    for i in sorted(active):
        if kinds[i] == "A":
            j, t = divmod(witness[9*i+2], 9)
            if j in active and kinds[j] == "H" and t in (4, 6, 8):
                users[j].append((i, t))
    coupons = {}
    scripts = {}
    hooks = defaultdict(list)
    for j in sorted(active):
        if kinds[j] != "H":
            continue
        y = witness[9*j+7]
        if users[j]:
            i, t = min(users[j], key=lambda it: (it[1] != 4, it[0]))
            assert j < i and i not in coupons
            coupons[i] = (j, t)
            features.add("pair" + str(t))
            if t == 4:
                rows[j] = "aU4 854 678 pay4 104 321 bC"
                scripts[j, "pay4"] = [(9*i+2, 9*j+4, 9*j)]
                rows[i] = "aU4 654 876 bL2 123"
            else:
                rows[j] = "aU1 321 bC"
                rows[i] = "aU1 pay6 bL2 210 401 854 678"
                other = 14-t
                scripts[i, "pay6"] = [
                    (9*j+t, 9*i+2, 9*i+1),
                    points(j, (other, 5, t)), points(j, (t, 7, other)),
                ]
        elif y == 9*j+4:
            features.add("own4")
            rows[j] = "aU4 854 740 104 321 bC"
        else:
            features.add("branch")
            rows[j] = "aU1 321 bC"
            hooks[y].append([(9*j+8, 9*j+7, y), points(j, "567"), (y, 9*j+7, 9*j+6)])
    # The last caller at 3 of the final A or C fills the hole permanently.
    end_hole = 9*boundary+3
    longer = end_hole in hooks
    if longer:
        features.add("longer")
        last = hooks[end_hole][-1]
        last[1:] = [points(last[0][0]//9, "458")]

    left = "U"
    pending = {}
    for i in middle:
        if i in active:
            assert left == "U"
            right = "U" if kinds[i] == "H" else "D"
            if kinds[i] == "G":
                rows[i] = "aU4 210 bL2 854 045 654"
            elif kinds[i] == "A" and i not in coupons:
                rows[i] = "aU4 654 876"
                y = witness[9*i+2]
                features.add("localA" if y//9 == i else "earlierA")
                hooks[y].append([
                    (9*i+1, 9*i+2, y), (9*(i+1), 9*i+3, 9*i+2), (y, 9*i+2, 9*i+1)
                ])
        else:
            right = "U" if i+1 in active else "D"
            rows[i] = PLAIN[left+right]
            if short and kinds[i] == "G":
                assert right == "D"
                rows[i] = rows[i].removesuffix(" 123 678")
                for t in ("123", "678"):
                    pending[9*i+int(t[1])] = points(i, t)
        left = right
    rows[boundary] = END[left, longer]
    assert set(rows) == set(range(k))

    # Spell out a single sequence of real jumps. An inserted routine may activate
    # further routines, processed before its own next jump.
    game = []
    for i in range(k):
        for token in rows[i].split():
            if token.startswith(("aD", "aU", "bD")):
                continue
            if token.startswith("aL"):
                moves = [(9*(k-1)+3, 0, int(token[2]))]
            elif token == "bC":
                head = rows[i+1].split()[0]
                assert head in ("aU1", "aU4")
                moves = [(9*(i+1)+int(head[2]), 9*(i+1), 9*i+3)]
            elif token == "bL2":
                assert rows[i+1].startswith("aD")
                moves = [(9*(i+1), 9*i+3, 9*i+2)]
            elif token.startswith("pay"):
                moves = scripts[i, token]
            else:
                moves = [points(i, token.removeprefix("U"))]
            stack = list(reversed(moves))
            while stack:
                step = stack.pop()
                game.append(step)
                for y in step[:2]:
                    if y in hooks:
                        if stack:
                            features.add("nested")
                        routines = hooks.pop(y)
                        for block in reversed(routines):
                            stack.extend(reversed(block))
    assert not hooks
    return game, pending


def replay(k, x, edges, moves, hole):
    occupied = set(range(9*k))
    if hole:
        occupied.remove(x)
    for index, move in enumerate(moves):
        if not index and not hole:
            assert len(move) == 2 and x in move
        else:
            assert len(move) == 3
        assert len(set(move)) == len(move) and all(0 <= v < 9*k for v in move)
        assert all(edge(u, v) in edges for u, v in zip(move, move[1:]))
        a, b, *last = move
        occupied.remove(a)
        occupied.remove(b)
        if last:
            assert last[0] not in occupied
            occupied.add(last[0])
    return occupied


def direction(k, center, hole, witness, chords, rng, features):
    root = HOLE_ROOT[center] if hole else center
    middle, discount, kinds, chosen = plan(k, root, witness, rng)
    games = []
    for s, active in enumerate(chosen):
        moves, postponed = play(k, root, witness, middle, kinds, active, s == 0, features)
        assert len(moves) + len(postponed) == 6*k - discount - len(active)
        if hole:
            first = points(0, FIRST_JUMP[center])
            assert first[2] == center and set(moves[0]) == set(first[:2])
            moves[0] = first
        games.append(moves)
        if not s:
            pending = postponed
        else:
            assert not postponed

    used = set()
    for s in (1, 2):
        live = {9*i+v for i in chosen[s] if kinds[i] == "G" for v in (2, 7)}
        assert live <= set(pending) and live.isdisjoint(used)
        for u, v in chords:
            if u in live and v in live and u not in used and v not in used:
                games[s].append((u, v, v-1))
                games[0].append((u, v, v+1))
                used.update((u, v))
    games[0].extend(move for v, move in pending.items() if v not in used)
    opportunities = sum(t == "A" and witness[9*i+2]//9 <= i for i, t in kinds.items())
    bound = 5*(6*k-discount)-len(middle)+sum(t == "A" for t in kinds.values())-2*opportunities
    assert sum(map(len, games)) == bound
    return games


def test(k, at, hole, witness, chords, rng, features):
    all_edges = base(k) | {edge(u, v) for u, v in witness.items()} | set(chords)
    assert all(u % 9 in B or v % 9 in B for u, v in all_edges)
    both = []
    for reverse in (False, True):
        def relabel(v):
            return reflect(v, k, at) if reverse else v

        local = {relabel(u): relabel(v) for u, v in witness.items()}
        inside = [(relabel(u), relabel(v)) for u, v in chords]
        games = direction(k, relabel(at), hole, local, inside, rng, features)
        for seq in games:
            seq = [tuple(map(relabel, move)) for move in seq]
            occupied = replay(k, at, all_edges, seq, hole)
            assert len(occupied) == 9*k - 1 - len(seq)
            assert all(a not in occupied or b not in occupied for a, b in all_edges)
            both.append(len(seq))
    assert sum(both) <= 58*k-12 and 5*min(both) <= 29*k-6


def scenarios(k, rng):
    available = [9*i+t for i in range(k) for t in I]
    yield {}
    for t in I:
        # Root-independent targets, including a repeated request at one vertex.
        yield {9*i+7: 9*(k-2)+t for i in range(k) if t not in (6, 8) or i != k-2}
    for t in I:
        yield {9*i+2: 9*((i-1) % k)+t for i in range(k)}
    for t in (4, 6, 8):
        yield {9*i+7: 9*((i+1) % k)+t for i in range(k)}
        mixed = {}
        for j in range(1, k, 2):
            mixed[9*j+7] = 9*j+4
            if j+2 < k:
                mixed[9*(j+2)+2] = 9*j+t
        yield mixed
        star = {9*2+7: 9*2+4}
        star.update({9*i+2: 9*2+rng.choice([6, 8, t]) for i in range(3, k)})
        yield star
    # Alternate directions, force a 3-cycle among H rows and include earlier A hooks.
    if k >= 8:
        yield {9*2+7: 9*3+4, 9*3+7: 9*4+6, 9*4+7: 9*2+8,
               9*5+2: 9*3+4, 9*6+2: 9*4+8}
    for _ in range(9):
        extra = {}
        for i in range(k):
            for t in rng.choice([(), (2,), (7,), (2, 7)]):
                invalid = {9*i+s for s in ((1, 3) if t == 2 else (6, 8))}
                extra[9*i+t] = rng.choice([x for x in available if x not in invalid])
        yield extra


def main():
    rng = Random(3201302)
    features = set()
    cases = 0
    for k in (5, 6, 7, 8, 9, 12, 16, 23, 40):
        for i, witness in enumerate(scenarios(k, rng)):
            possible = [9*j+t for j, t in product(range(k), (2, 7))]
            chords = [e for e in combinations(possible, 2) if not i or rng.randrange(k) < 2]
            rng.shuffle(chords)
            for at, hole in product(range(9), (False, True)):
                test(k, at, hole, witness, chords, rng, features)
                cases += 1
    print(cases, "cases", 10*cases, "plays")
    print(" ".join(sorted(features)))
    assert features == {"branch", "earlierA", "localA", "longer", "nested",
                        "own4", "pair4", "pair6", "pair8"}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    main()
