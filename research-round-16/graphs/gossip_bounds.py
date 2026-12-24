"""MMP greedy upper bounds and a 12-person complete duplicate-free gossip schedule."""
from collections import Counter
from heapq import heappop, heappush


def greedy_counts(n, calls):
    heap = [1] * n
    for _ in range(calls):
        both = heappop(heap) + heappop(heap)
        heappush(heap, both)
        heappush(heap, both)
    return sorted(heap)


def west12():
    calls = []
    for i in (0, 4, 8):
        calls.extend([(i,i+1), (i+2,i+3), (i,i+2), (i+1,i+3)])
    mixed = [(0,4,8), (1,8,4), (5,9,0)]
    calls.extend((u,v) for u,v,_ in mixed)
    for u,v,other_group in mixed:
        calls.extend([(u,other_group+2), (v,other_group+3)])
    return calls


def check_schedule(vertices, calls):
    assert len(calls) == len({tuple(sorted(e)) for e in calls})
    sources = {v: 1 << v for v in vertices}
    adj = {v: [] for v in vertices}
    for t, (u,v) in enumerate(calls):
        assert u != v and not sources[u] & sources[v]
        sources[u] = sources[v] = sources[u] | sources[v]
        adj[u].append((t, v))
        adj[v].append((t, u))
    # Enumerate increasing walks independently using the edge labels on the graph.
    def endpoints(vertex, after):
        yield vertex
        for t, v in adj[vertex]:
            if t > after:
                yield from endpoints(v, t)

    for origin in vertices:
        reached = Counter(endpoints(origin, -1))
        assert all(count == 1 for count in reached.values())
        assert set(reached) == {v for v in vertices if sources[v] & (1 << origin)}
    return sum(bin(mask).count("1") for mask in sources.values())


def cube_product(k):
    copies = 1 << (k-2)
    calls = [(12*i+u,12*i+v) for i in range(copies) for u,v in west12()]
    for bit in range(k-2):
        for i in range(copies):
            target = i ^ (1 << bit)
            if i < target:
                calls.extend((12*i+v,12*target+v) for v in range(12))
    return calls


def main():
    calls = west12()
    for excluded in ((), (2,), (2,3)):
        vertices = set(range(12)) - set(excluded)
        kept = [(u,v) for u,v in calls if u in vertices and v in vertices]
        n, edges = len(vertices), len(kept)
        paths = check_schedule(vertices, kept)
        upper = greedy_counts(n, edges+1)
        print(f"n={n}: {edges} calls, {paths} ordered pairs reached. "
              f"MMP minimum at {edges+1} calls is {sum(upper)} > {n*n}.")
        assert sum(upper) > n*n
        if n == 12:
            assert paths == n*n
    for n, m in ((9,14),(15,29)):
        assert sum(greedy_counts(n,m)) == n*n
        # Initial segment of a Boolean cube; increasing labels grouped by dimensions.
        edges = [(v, v^(1<<i)) for i in range(n.bit_length()) for v in range(n)
                 if v < v^(1<<i) < n]
        assert len(edges) == m-1
        check_schedule(set(range(n)), edges)
        print(f"n={n}: {m-1} cube edges. At {m} calls MMP forces all {n*n} "
              "pairs, impossible for an odd number of vertices.")
    for k in range(2,7):
        n = 3 * (1 << k)
        optimum = n*k//2 + 3*n//4
        calls = cube_product(k)
        assert len(calls) == optimum
        assert check_schedule(range(n), calls) == n*n
        assert greedy_counts(n, optimum) == [2 << k]*(n//2) + [4 << k]*(n//2)
        assert sum(greedy_counts(n, optimum+1)) > n*n
        b = sum(bin(i).count("1") for i in range(n))
        assert optimum == b+n//12
        print(f"n={n}: {optimum} calls, all {n*n} ordered pairs, f(n)-b(n)={n//12}")


if __name__ == "__main__":
    main()
