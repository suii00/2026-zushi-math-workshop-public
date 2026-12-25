"""Replay maximum targets after a shortcut with two original contacts.

In Q, deleting q leaves a clique joined to three independent points.
Vertex q sees those three points and a specified subset of the clique.
"""
from check_relative_two import data, fib


def prices(i):
    return tuple(fib(i+h+4)+fib(i+h+2)+k-(h//2+1)*(i % 2 == 0)
                 for h, k in enumerate((2, 3, 5)))


def requests(tree, i):
    seq = []
    filled = set(range(1, i+1))

    def fill(v):
        if v in filled:
            return
        if v == i:
            seq.append("pair")
        else:
            fill(v+1)
            filled.remove(v+1)
            if v+1 == i:
                seq.append("single")
            else:
                fill(v+2)
                filled.remove(v+2)
                seq.append((v+2, v+1, v))
        filled.add(v)

    def inward(v):
        fill(1)
        filled.remove(1)
        seq.append((1, 0, -v))

    def into_root():
        fill(1)
        fill(2)
        filled.difference_update({1, 2})
        seq.append((2, 1, 0))

    seq.extend([(-4, -3, -2), (-1, -2, -3)])
    if tree:
        seq.append((-7, -6, -2))
        inward(1)
        seq.extend([(-10, -9, 0), (-1, -2, -6)])
        inward(1)
        into_root()
        inward(9)
    else:
        inward(1)
        seq.extend([(-7, -6, 0), (-9, -8, -7)])
        inward(6)
        seq.append((-6, -7, -8))
        into_root()
        inward(6)
    for v in range(1, i+1, 2):
        fill(v)
    assert filled == set(range(1, i+1, 2))
    x, y = seq.count("pair"), seq.count("single")
    assert prices(i) == (2*x+y, 3*x+2*y, 5*x+3*y)
    return seq


def replay(tree, j, shift):
    length = j - (3 if tree else 2)
    i = j - 6 - shift
    seq = requests(tree, i)
    d1, d2, d3 = prices(i)
    # At shift zero the critical degree is near M/2.
    m = (2*(fib(j)+fib(j-2))+2)//3
    q = length+1
    independent = set(range(q+1, q+4))
    degree = m//2+96
    assert m >= d2 + 80 and m+degree >= d3 + 90
    assert m+2 < fib(j)
    z = q+m-1
    contacts = {z, z-1 if length % 2 else q+1}
    clique = set(range(q+4, q+m))
    near = set(range(q+4, q+1+degree))
    assert len(near)+len(independent) == degree and z-1 not in near
    edges, first = data(tree)
    live = set(range(first, q+m))-{-2}
    count = 0

    def edge(a, b):
        a, b = sorted((a, b))
        if b < q:
            return (a, b) in edges or (0 <= a and b == a+1)
        if a < q:
            return (a == length and b in contacts) or (a == i and b == q)
        if a == q:
            return b in independent or b in near
        return a not in independent or b not in independent

    def jump(a, b, c):
        nonlocal count
        assert len({a, b, c}) == 3 and edge(a, b) and edge(b, c)
        assert a in live and b in live and c not in live
        live.remove(a)
        live.remove(b)
        live.add(c)
        count += 1

    active = sorted(near)
    others = sorted(clique - near - {z, z-1})
    reusable = []
    made = 0

    def take_near():
        nonlocal made
        if active:
            v = active.pop()
        else:
            v = reusable.pop()
            jump(others.pop(), others.pop(), v)
            made += 1
        reusable.append(v)
        return v

    for step in seq:
        if isinstance(step, tuple):
            jump(*step)
            continue
        if q not in live:
            v = take_near()
            jump(others.pop() if others else active.pop(), v, q)
        if step == "pair":
            jump(take_near(), q, i)
        else:
            assert step == "single"
            jump(q, i, i-1)
    assert q not in live and z in live
    if not shift:
        assert made > 0

    # Change the tail from left to right, without touching the prefix.
    def take(peg):
        return next(v for v in clique if v != z and (v in live) == peg)

    def set_contact(peg):
        if (z in live) == peg:
            return
        if peg:
            a = take(True)
            b = next(v for v in clique if v not in {z, a} and v in live)
            jump(a, b, z)
        else:
            jump(z, take(True), take(False))

    def set_tail(v, peg):
        if (v in live) == peg:
            return
        if v == length:
            set_contact(True)
            if peg:
                jump(take(True), z, v)
            else:
                jump(v, z, take(False))
        else:
            set_tail(v+1, True)
            if v+1 == length:
                set_contact(peg)
                w = z
            else:
                set_tail(v+2, peg)
                w = v+2
            if peg:
                jump(w, v+1, v)
            else:
                jump(v, v+1, w)

    for v in range(i+1, length+1):
        set_tail(v, v % 2 == 1)

    # Preserve the three independent points, eliminating the clique.
    stock = sorted(live & clique)
    hole = min(clique-live)
    assert len(stock) >= 2
    while len(stock) > 2:
        a, b = stock.pop(), stock.pop()
        jump(a, b, hole)
        stock.append(hole)
        hole = a
    jump(stock[0], q+1, hole)
    jump(stock[1], hole, q+1)
    assert independent <= live
    assert live & set(range(1, length+1)) == set(range(1, length+1, 2))
    assert len(live) == (7 if tree else 6)+(length+1)//2+3
    assert all(not edge(a, b) for a in live for b in live if a < b)
    return count, made


def main():
    for tree in (True, False):
        for i in range(3, 24):
            requests(tree, i)
        results = [replay(tree, j, shift)
                   for j in range(19, 25) for shift in range(4)]
        print("T" if tree else "C", "plays", len(results), "jumps",
              sum(n for n, _ in results), "near refills", sum(k for _, k in results))


if __name__ == "__main__":
    main()
