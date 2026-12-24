"""Check a planar pentagon patch by face-order constraints and all increasing paths."""
from itertools import product
from collections import deque


def edge(x, y):
    return tuple(sorted((x, y)))


def cycles_edges(face):
    return [edge(x, face[(i+1) % len(face)]) for i, x in enumerate(face)]


def graph_of(faces):
    edges = sorted({e for face in faces for e in cycles_edges(face)})
    neighbors = [[] for _ in range(1 + max(max(e) for e in edges))]
    for i, (x, y) in enumerate(edges):
        neighbors[x].append((y, i))
        neighbors[y].append((x, i))
    return edges, neighbors


def distances(adj, start):
    queue = deque([start])
    seen = {start: 0}
    while queue:
        u = queue.popleft()
        for v, _ in adj[u]:
            if v not in seen:
                seen[v] = seen[u] + 1
                queue.append(v)
    return seen


def girth(adj):
    shortest = len(adj) + 1
    for u in range(len(adj)):
        dist = {u: 0}
        parent = {u: None}
        queue = deque([u])
        while queue:
            v = queue.popleft()
            for w, _ in adj[v]:
                if w not in dist:
                    dist[w], parent[w] = dist[v]+1, v
                    queue.append(w)
                elif w != parent[v]:
                    shortest = min(shortest, dist[v]+dist[w]+1)
    return shortest


def add_less(closure, a, b):
    # Bit i in closure[j] means j is strictly smaller than i.
    if closure[b] & (1 << a):
        return False
    if not closure[a] & (1 << b):
        higher = closure[b] | (1 << b)
        for i, upper in enumerate(closure):
            if i == a or upper & (1 << a):
                closure[i] |= higher
    return True


def face_feasible(faces, bottoms):
    edges, adj = graph_of(faces)
    initial = [0] * len(edges)
    for s in bottoms:
        for v, i in adj[s]:
            for w, j in adj[v]:
                if w != s and not add_less(initial, i, j):
                    return False
    choices = []
    for face in faces:
        border = [edges.index(e) for e in cycles_edges(face)]
        options = []
        for signs in product([False, True], repeat=5):
            # With distinct labels a good 5-cycle needs two minima and two maxima.
            if sum(a != b for a, b in zip(signs, signs[1:]+signs[:1])) != 4:
                continue
            pairs = [(border[i], border[(i+1)%5]) for i in range(5)]
            inequalities = [(a,b) if pos else (b,a) for (a,b),pos in zip(pairs,signs)]
            state = initial.copy()
            if all(add_less(state, a, b) for a,b in inequalities):
                options.append(inequalities)
        choices.append(options)
    choices.sort(key=len)

    def visit(k, state):
        if k == len(choices):
            return True
        for pattern in choices[k]:
            new = state.copy()
            if all(add_less(new, a, b) for a,b in pattern) and visit(k+1,new):
                return True
        return False
    return visit(0, initial)


def good(adj, ranks):
    for s in range(len(adj)):
        seen = set()
        def explore(u, used, last):
            for v, i in adj[u]:
                if v in used or ranks[i] <= last:
                    continue
                if v in seen:
                    return False
                seen.add(v)
                if not explore(v, used | {v}, ranks[i]):
                    return False
            return True
        if not explore(s, {s}, -1):
            return False
    return True


FACES = [(0,1,2,3,4), (4,0,1,5,6), (4,6,7,8,9), (8,7,6,10,11),
         (10,6,5,1,2), (9,8,11,10,12)]
OBSTRUCTION = [(0,1,2,3,4), (1,2,10,6,5), (2,3,4,6,10),
               (4,6,7,8,9), (4,6,10,12,9), (8,9,12,10,11)]
RANKS = [2,14,17,8,0,13,9,11,4,16,10,3,7,12,1,6,5,15]


def disk_boundary(faces):
    # Attach disks successively along a single arc of the old boundary.
    ring = list(faces[0])
    known = set(ring)
    for face in faces[1:]:
        offset = ring.index(face[0])
        ring = ring[offset:]+ring[:offset]
        old = sum(v in known for v in face)
        assert list(face[:old]) == ring[:old] and 2 <= old < len(ring)+1
        assert all(v not in known for v in face[old:])
        ring = [ring[0]] + list(reversed(face[old:])) + ring[old-1:]
        assert len(ring) == len(set(ring))
        known.update(face)
    return ring


if __name__ == "__main__":
    outer = disk_boundary(FACES)
    edges, adj = graph_of(FACES)
    assert set(graph_of(OBSTRUCTION)[0]) <= set(edges)
    assert distances(adj, 1)[8] == 4 and girth(adj) == 5
    assert sorted(RANKS) == list(range(len(edges)))
    assert good(adj, RANKS) and not face_feasible(OBSTRUCTION, [1,8])
    print("13 vertices, 18 edges, girth 5; 6 pentagons rule out bottoms (1,8);"
          " unrestricted ranks verified. Outer boundary:", outer)
    # Two embedded copies can share these outer terminals on opposite sides.
    assert 3 in outer and 12 in outer
    mapping = {3:12, 12:3}
    others = [v for v in range(13) if v not in mapping]
    mapping.update({v:i for i,v in enumerate(others,13)})
    doubled = FACES+[tuple(mapping[v] for v in face) for face in FACES]
    double_edges, double_adj = graph_of(doubled)
    labels = [None]*len(double_edges)
    for i, (x,y) in enumerate(edges):
        labels[double_edges.index((x,y))] = 2*RANKS[i]
        labels[double_edges.index(edge(mapping[x],mapping[y]))] = 2*RANKS[i]+1
    assert sorted(labels) == list(range(36)) and girth(double_adj) == 5
    assert good(double_adj, labels)
    print("24 vertices, 36 edges, girth 5; planar two-terminal join (3,12),"
          " unrestricted ranks verified.")
