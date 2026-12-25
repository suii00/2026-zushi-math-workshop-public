"""Test actual exterior jumps against varying requests in Joint.md, section 4.

The environment is a clique with three exceptional, pairwise
nonadjacent vertices of disjoint neighbourhoods. Any two four-sets
meet by an edge if they contain distinct ordinary vertices. To get
the full cut assumption even for overlapping sets, use b = 5.
"""
from itertools import product


N = 1024
B = 5
R = set(range(N))
near = {v: R - {0, 1, 2, v} for v in R}
for i in range(3):
    near[i] = set(range(3+i, N, 3))
    for j in near[i]:
        near[j].add(i)

# One outside contact and child at each exceptional vertex.
for i in range(3):
    x, y = N+2*i, N+2*i+1
    near[x], near[y] = {i, y}, {x}
    near[i].add(x)


def exercise(word, start):
    pegs = R - {start}
    moves = 0

    def jump(a, b, c):
        nonlocal moves
        assert a in near[b] and b in near[c] and len({a, b, c}) == 3
        assert {a, b} <= pegs and c not in pegs
        pegs.difference_update((a, b))
        pegs.add(c)
        moves += 1

    def fill(p):
        if p not in pegs:
            nbr = near[p] & R & pegs
            for v in sorted(nbr):
                if ends := nbr & near[v]:
                    jump(min(ends), v, p)
                    return
            raise ValueError("missing internal edge")

    def clear(a, avoid=None):
        if a in pegs:
            for b in sorted((near[a] & R & pegs) - {avoid}):
                if targets := (R - pegs) & near[b]:
                    jump(a, b, min(targets))
                    return
            raise ValueError("missing cross edge")

    while len(R - pegs) < 2*B+2:
        fill(min(R - pegs))

    for i, letter in word:
        old = len(R - pegs)
        x, y = N+2*i, N+2*i+1
        # Local occupancies are inputs. The core must persist across requests.
        pegs.difference_update((x, y))
        if letter in "SER":
            pegs.add(x)
        if letter == "R":
            pegs.add(y)
        outside = pegs - R - {x, y}
        if letter == "R":
            clear(i)
            jump(y, x, i)
        else:
            fill(i)
            if letter == "F":
                jump(min(near[i] & R & pegs), i, x)
            elif letter == "E":
                g = min(near[i] & R)
                clear(g, i)
                jump(x, i, g)
            else:
                jump(i, x, y)
        assert pegs - R == outside | {"F": {x}, "S": {y}, "E": set(), "R": set()}[letter]
        assert old - 1 <= len(R - pegs) <= old + 6
    assert B <= len(R - pegs) <= 8*B+2
    return moves


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    assert min(len(near[i] & R) for i in R) >= N//5
    runs = jumps = 0
    for letters in product("FSER", repeat=B):
        for sites in ((0,0,0,0,0), (0,1,2,0,1), (0,0,2,1,1)):
            for hole in (0, 1, 3):
                jumps += exercise(zip(sites, letters, strict=True), hole)
                runs += 1
    print("runs, requests, jumps", runs, B*runs, jumps)
