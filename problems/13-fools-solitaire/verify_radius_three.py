"""Construct and independently check half-independence witnesses on radius-three trees."""

from functools import lru_cache


def star_root_moves(root, stars):
    """Each star is (center, child leaves). Start with a hole at root."""
    positive = [(w, leaves) for w, leaves in stars if leaves]
    direct = [w for w, leaves in stars if not leaves]
    parked = []
    moves = []

    def pair(donor, receiver):
        w, leaves = donor
        u = receiver[0]
        moves.extend([(leaves[0], w, root), (u, root, w)])
        if len(leaves) > 1:
            moves.append((leaves[1], w, leaves[0]))
        else:
            parked.append((w, leaves[0]))

    for left, right in zip(positive[::2], positive[1::2]):
        if len(right[1]) == 1:
            left, right = right, left
        pair(left, right)
    if len(positive) % 2:
        last = positive[-1]
        if direct:
            pair(last, (direct[0], ()))
        else:
            w, leaves = last
            moves.append((leaves[0], w, root))
            if parked:
                w, leaf = parked[0]
                moves.append((root, w, leaf))
    return moves


def local_options(root, stars):
    """Return explicit plays for holes at root and at one adjacent vertex."""
    a = (root, star_root_moves(root, stars))
    positive = [(w, leaves) for w, leaves in stars if leaves]
    if not positive:
        hole = stars[0][0]
        b = (hole, [(stars[1][0], root, hole)] if len(stars) > 1 else [])
    elif len(stars) == 1:
        b = (stars[0][0], [])
    else:
        w = max(positive, key=lambda star: len(star[1]))[0]
        rest = [star for star in stars if star[0] != w]
        hole = rest[0][0]
        b = (hole, [(w, root, hole)] + star_root_moves(root, rest))

    leaves = sum(len(children) for _, children in stars)
    alpha = leaves + max(1, len(stars) - len(positive))
    initial_pegs = len(stars) + leaves
    a_score, b_score = initial_pegs - len(a[1]), initial_pegs - len(b[1])
    assert 2 * a_score >= alpha - 1 and a_score + b_score >= alpha + 1
    return a, b


def radius_three_witness(graph, root):
    """root has eccentricity at most three. Return (initial hole, moves)."""
    if len(graph) == 2:
        return root, []
    options = []
    for z in graph[root]:
        stars = [(w, tuple(x for x in graph[w] if x != z)) for w in graph[z] if w != root]
        if stars:
            options.append(local_options(z, stars))

    hole, moves = root, []
    if len(options) % 2:
        (first, internal), _ = options.pop()
        hole = next(h for h in graph[root] if h != first)
        moves.append((first, root, hole))
        moves.extend(internal)
    for (ai, bi), (aj, bj) in zip(options[::2], options[1::2]):
        if len(bj[1]) + len(ai[1]) < len(bi[1]) + len(aj[1]):
            ai, bi, aj, bj = aj, bj, ai, bi
        moves.extend([(bi[0], ai[0], root), (aj[0], root, ai[0])])
        moves.extend(bi[1])
        moves.extend(aj[1])
    return hole, moves


def all_distances(graph, start):
    dist = {start: 0}
    queue = [start]
    for u in queue:
        for v in graph[u]:
            if v not in dist:
                dist[v] = dist[u] + 1
                queue.append(v)
    return dist


def independence(graph):
    def visit(v, parent):
        with_v, without_v = 1, 0
        for u in graph[v]:
            if u != parent:
                with_u, without_u = visit(u, v)
                with_v += without_u
                without_v += max(with_u, without_u)
        return with_v, without_v
    return max(visit(0, -1))


def replay(graph, hole, moves):
    occupied = set(range(len(graph))) - {hole}
    for x, y, z in moves:
        assert x != z and y in graph[x] and z in graph[y]
        assert x in occupied and y in occupied and z not in occupied
        occupied.remove(x)
        occupied.remove(y)
        occupied.add(z)
    assert all(u not in occupied for v in occupied for u in graph[v])
    return len(occupied)


def exact_by_hole(graph):
    masks = [(1 << x | 1 << y, 1 << z) for y, neighbors in enumerate(graph)
             for x in neighbors for z in neighbors if x != z]
    @lru_cache(None)
    def best(s):
        children = [s ^ take ^ land for take, land in masks
                    if s & take == take and not s & land]
        return max((best(child) for child in children), default=bin(s).count("1"))
    full = (1 << len(graph)) - 1
    return [best(full ^ (1 << h)) for h in range(len(graph))]


def tree_shape(graph):
    def rooted(v, parent):
        return "(" + "".join(sorted(rooted(w, v) for w in graph[v] if w != parent)) + ")"
    return min(rooted(r, -1) for r in range(len(graph)))


def grow(trees):
    new = {}
    for graph in trees:
        n = len(graph)
        for v in range(n):
            larger = [neighbors[:] for neighbors in graph] + [[v]]
            larger[v].append(n)
            key = tree_shape(larger)
            if key not in new:
                new[key] = larger
    return list(new.values())


def main():
    trees = [[[1], [0]]]
    total_trees = total_roots = exact_trees = 0
    for n in range(2, 13):
        for graph in trees:
            roots = [v for v in range(n) if (n == 2 or len(graph[v]) >= 2)
                     and max(all_distances(graph, v).values()) <= 3]
            if not roots:
                continue
            total_trees += 1
            alpha = independence(graph)
            exact = exact_by_hole(graph) if n <= 10 else None
            if exact is not None:
                assert 2 * max(exact) >= alpha
                exact_trees += 1
            for r in roots:
                hole, moves = radius_three_witness(graph, r)
                final_pegs = replay(graph, hole, moves)
                assert 2 * final_pegs >= alpha
                if exact is not None:
                    assert final_pegs <= exact[hole]
                total_roots += 1
        if n < 12:
            trees = grow(trees)
    print(f"Verified {total_trees} trees (2..12 vertices), {total_roots} roots.")
    print(f"Independent exhaustive play search on {exact_trees} trees (2..10 vertices).")


if __name__ == "__main__":
    main()
