"""Play certificates for the exact second budget for the two typical shapes.

The matching schedule is adapted from check_multiplicity.py.

The core contains a planted independent set I. Its complement is covered
by five cliques, and every point of the complement sees at least six
members of I. Thus I is the unique maximum independent set.
"""
from random import Random


def fib(j):
    a, b = 0, 1
    for _ in range(j):
        a, b = b, a+b
    return a


def data(tree):
    # Head vertices are 0,-1,... . In the tree use d=0, x=-1, e=-2.
    edges = set()
    def path(*vertices):
        for a,b in zip(vertices, vertices[1:]):
            edges.add(tuple(sorted((a,b))))
    if tree:
        path(0,-1,-2)
        path(-2,-3,-4,-5)
        path(-2,-6,-7,-8)
        path(0,-9,-10,-11)
    else:
        for a in (1,6):
            path(0,-a,-a-1,-a-2,-a-3,-a-4,-a-1)
    return edges, -11 if tree else -10


def requests(tree, length):
    _, least = data(tree)
    board = set(range(least, length+1))-{-2}
    out = []

    def move(i, j, k):
        assert i in board and j in board and k not in board and i != j
        board.remove(i)
        board.remove(j)
        board.add(k)
        out.append((i, j, k))

    def fill(i):
        if i in board:
            return
        if i == length:
            out.append("pair")
            board.add(i)
        else:
            fill(i+1)
            if i+1 == length:
                out.append("single")
                board.remove(i+1)
                board.add(i)
            else:
                fill(i+2)
                move(i+2, i+1, i)

    if tree:
        for jump in ((-4,-3,-2),(-1,-2,-3),(-7,-6,-2),(-3,-2,-6),
                     (1,0,-1),(-10,-9,0)):
            move(*jump)
        fill(1)
        move(1,0,-9)
    else:
        for jump in ((-4,-3,-2),(-1,-2,-3),(-6,0,-1),(-8,-7,-6),
                     (2,1,0),(0,-6,-7),(-10,-7,-6)):
            move(*jump)
    for i in range(1, length+1, 2):
        fill(i)
    assert {i for i in board if i>0} == set(range(1,length+1,2))
    assert sum(i<=0 for i in board) == (6 if tree else 5)
    return out, board


def verify(tree, j, c, a, excess):
    length = j - (3 if tree else 2)
    eps = int(a>0)
    assert eps == (length%2 == 0)
    alpha = 30
    d = fib(j-1)+2-eps
    w = fib(j)+3-eps
    n = w+alpha+a+excess-c
    q = length+1
    core = set(range(q, q+n))
    ports = list(range(q, q+c))
    chosen = set(ports[:a]) | set(range(q+c, q+c+alpha-a))
    nonports = core-set(ports)-chosen
    assert len(chosen) == alpha and 2 <= c <= .52*n
    rng = Random(1000000*length+100*c+excess)
    bits = rng.randbytes(n*(n-1)//2)
    arms, least = data(tree)
    chosen_list = sorted(chosen)
    reserved = set(chosen_list[:6])

    def edge(u, v):
        if u > v:
            u, v = v, u
        if u == v:
            return False
        if v < q:
            return (0 <= u and v == u+1) or (u, v) in arms
        if u < q:
            return u == length and v < q+c
        if u in chosen and v in chosen:
            return False
        if u in reserved or v in reserved:
            return True
        if u not in chosen and v not in chosen and u % 5 == v % 5:
            return True
        i, j = u-q, v-q
        return bits[j*(j-1)//2+i] < 128

    # Fix the schedule in advance, without inspecting any edges.
    raw, goal = requests(tree, length)
    x, y = raw.count("pair"), raw.count("single")
    r = x+y-c+a
    assert (2*x+y, 3*x+2*y) == (d, w)
    assert (x,y) == (fib(j-3)+1-eps, fib(j-4)+eps)
    assert r >= n/20 and len(nonports) == x+2*r+excess
    load = [0, 0]
    schedule = []
    used = 0
    for step in raw:
        if isinstance(step, tuple):
            schedule.append(("jump", step))
            continue
        if used < c:
            port = ports[used]
        else:
            k = (load[1] < load[0])
            port = ports[k]
            load[k] += 1+(step == "pair")
            schedule.append(("refill", port))
        schedule.append((step, port))
        used += 1
    for port in ports[:a]:
        schedule.append(("refill", port))
    assert abs(load[0]-load[1]) <= 2
    assert sum(load) <= min(2*r, x+r)

    live = set(range(least, q+n))-{-2}

    def jump(u, v, z):
        assert len({u, v, z}) == 3 and edge(u, v) and edge(v, z)
        assert u in live and v in live and z not in live
        live.remove(u)
        live.remove(v)
        live.add(z)

    def ordinary(kind, arg):
        if kind == "jump":
            jump(*arg)
        else:
            assert kind == "single"
            jump(arg, length, length-1)

    def pair_to_hole(z):
        cand = [v for v in sorted(live & nonports) if edge(v, z)]
        u, v = next((u, v) for u in cand for v in cand if edge(u, v))
        jump(u, v, z)

    for i, (kind, arg) in enumerate(schedule):
        if kind == "pair":
            source = next(u for u in sorted(nonports) if edge(u, arg))
            jump(source, arg, length)
            break
        if kind == "refill":
            pair_to_hole(arg)
            break
        ordinary(kind, arg)
    for _ in range(excess):
        pair_to_hole(min(nonports-live))
    todo = schedule[i+1:]
    available = live & nonports
    roles = {}
    for i, (kind, arg) in enumerate(todo):
        if kind in ("pair", "refill"):
            roles.setdefault(arg, []).append(i)
    assigned = {}

    def take(port, candidates):
        needs = roles.get(port, [])
        assert len(candidates) >= len(needs)
        for i, v in zip(needs, candidates):
            assigned[i] = v
            available.remove(v)

    a0, a1 = ports[:2]
    neighbors0 = [u for u in available if edge(a0, u)]
    take(a0, sorted(neighbors0, key=lambda u: (edge(a1, u), u)))
    for port in ports[1:]:
        take(port, [u for u in sorted(available) if edge(port, u)])

    refill = [i for i, (kind, _) in enumerate(todo) if kind == "refill"]
    assert len(available) == len(refill)
    # Greedily match the two sets. For a blocked pair try a single swap.
    source = {}
    for i in refill:
        v = next((u for u in available if edge(u, assigned[i])), None)
        if v is None:
            j, v = next((j, u) for j in source for u in available
                        if edge(u, assigned[j]) and edge(source[j], assigned[i]))
            available.remove(v)
            source[i], source[j] = source[j], v
        else:
            available.remove(v)
            source[i] = v
    for i, (kind, arg) in enumerate(todo):
        if kind == "pair":
            jump(assigned[i], arg, length)
        elif kind == "refill":
            jump(source[i], assigned[i], arg)
        else:
            ordinary(kind, arg)
    assert live == chosen | goal
    assert all(not edge(u, v) for u in live for v in live)
    assert len(live) == alpha+(6 if tree else 5)+(length+1)//2


def one_contact():
    # Q' is a split graph with a unique maximum J (size 3) and a
    # clique completely adjacent to J. Add z to make Q, attach at z.
    # Check contraction and both shifted budgets by enumerating MIS.
    def mis(g):
        masks = [s for s in range(1<<len(g))
                 if not any(s>>i&1 and s&adj for i,adj in enumerate(g))]
        w = max(s.bit_count() for s in masks)
        return w, [s for s in masks if s.bit_count()==w]

    tests=0
    for m in range(5,9):
        full=(1<<m)-1
        g=[(full^7) if i<3 else (full^(1<<i)) for i in range(m)]
        wp, jp=mis(g)
        for cp in range(1,1<<m):
            ap=min((s&cp).bit_count() for s in jp)
            h=[x|((cp>>i&1)<<m) for i,x in enumerate(g)]+[cp]
            w, js=mis(h)
            a=min(s>>m&1 for s in js)
            assert a == int(ap==0)
            assert w==wp+a
            for j in [8,9]:
                M=m+1
                assert (M+1-fib(j)-3-w
                        == m-fib(j)-2+int(ap>0)-wp)
                assert (M+2+cp.bit_count()-fib(j+1)-5-w-ap
                        == m+cp.bit_count()-fib(j+1)-3+int(ap>0)-wp-ap)
                tests+=1
    # A single port cannot generally be treated as two reusable ports.
    for j in range(10,30):
        M=fib(j)+4
        degree=M//3
        assert M+1 == fib(j)+2+2+1
        assert M-1+degree < fib(j+1)+3+1
    print("single-port checks:",tests,"counterexample sizes:",20)


def main():
    one_contact()
    for tree in (True,False):
        total=0
        for j in range(15,19):
            length = j-(3 if tree else 2)
            w=fib(j)+2+length%2
            for c in (2,w//7,w//3):
                for a in ([0] if length%2 else [1,min(c,4)]):
                    for excess in (0,3,7):
                        verify(tree,j,c,a,excess)
                        total+=1
        print("Six" if tree else "TwoSquares","plays:",total)


if __name__=="__main__":
    main()
