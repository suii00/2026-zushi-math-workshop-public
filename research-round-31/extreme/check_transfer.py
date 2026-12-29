"""二色への分割で得た実行順を、元の占有条件で再生する。"""

from itertools import combinations, product


def parts(items):
    seq = tuple(items)
    for k in range(len(seq) + 1):
        for p in combinations(seq, k):
            yield frozenset(p)


def fire(board, step):
    p, q = step
    assert p.isdisjoint(q) and p <= board and q.isdisjoint(board)
    return (board - p) | q


def trajectories(v, s, depth):
    yield (), s
    if depth:
        for p in parts(s):
            for q in [frozenset()] + [frozenset({c}) for c in v - s]:
                event = p, q
                for tail, t in trajectories(v, fire(s, event), depth - 1):
                    yield (event,) + tail, t


def test(v, s, events, t):
    # 負の番号が印である。各区間の左右をつなぐ。
    vacant = v - (s | t)
    common = s & t
    markers = {i: -1 - i for i in vacant | common}
    tag = dict(markers)
    adj = {i: set() for i in range(-len(v), len(events))}
    for k, (p, q) in enumerate(events):
        for i in p | q:
            if i in tag:
                j = tag.pop(i)
                adj[k].add(j)
                adj[j].add(k)
            else:
                tag[i] = k
    assert set(tag) == v
    used = set()
    components = []
    for label in markers.values():
        if label in used:
            continue
        pieces = {label}
        stack = [label]
        while stack:
            for n in adj[stack.pop()]:
                if n not in pieces:
                    pieces.add(n)
                    stack.append(n)
        assert sum(markers[i] in pieces for i in vacant) <= 1
        used |= pieces
        components.append(pieces)
    # 印を持たない成分は赤のままにする。
    done = set()
    count = 0
    for choice in product((False, True), repeat=len(components)):
        blue = set().union(*(piece for flag, piece in zip(choice, components) if flag))
        shifted = {i for i, lab in markers.items() if lab in blue}
        order = [i for i in range(len(events)) if i not in blue]
        order += [i for i in reversed(range(len(events))) if i in blue]
        assert sorted(order) == list(range(len(events)))
        state = s ^ shifted
        for i in order:
            state = fire(state, events[i])
        assert state == t ^ shifted
        done.add(vacant & shifted)
        count += 1
    assert len(done) == 2 ** len(vacant)
    return count


def run():
    for n, limit in [(1, 5), (2, 5), (3, 4), (4, 3), (5, 2)]:
        v = frozenset(range(n))
        words = checks = disjoint = 0
        for s in parts(v):
            for events, t in trajectories(v, s, limit):
                checks += test(v, s, events, t)
                words += 1
                disjoint += not (s & t)
        print(n, limit, words, disjoint, checks)
    for s, t, pair in [
        (set("abc"), {"a"}, [(set("ab"), {"d"}), (set("dc"), {"a"})]),
        ({"a"}, {"b"}, [({"a"}, set("cd")), (set("cd"), {"b"})]),
    ]:
        assert fire(fire(s, pair[0]), pair[1]) == t
        extra = {"d"}
        assert all(not (p <= s | extra and q.isdisjoint(s | extra)) for p, q in pair)
    print("obstructions", 2)


if __name__ == "__main__":
    run()
