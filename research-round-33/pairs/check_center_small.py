"""Direct check for graphs with a barrier and an entry inside a matched odd component."""
from check_barrier_small import check, main


def examine():
    if not __debug__:
        raise SystemExit("Enable assertions")
    # At order <= 6, |T|>|S| for nonempty S, so floor(s/4)=0.
    main()
    for k in (3, 5, 7):
        # Vertex 0 and three disjoint odd cycles of lengths k,3,3.
        edges = []
        n = 1
        for length in (k, 3, 3):
            edges.append((0, n))
            edges.extend((n+i, n+(i+1) % length) for i in range(length))
            n += length
        for i in range(5):
            s, u, r, gap, tight = check(n, edges)
            assert (s, u, r) == (i, i+2, 2)
            gap -= s//4
            assert gap >= 0
            print("cycles", k, n, s, u, r, gap)
            if i < 4:
                p = (2, k+2, k+5, 0)[i]
                edges.extend(((p, n), (n, n+1), (n, n+2)))
                n += 3


if __name__ == "__main__":
    examine()
