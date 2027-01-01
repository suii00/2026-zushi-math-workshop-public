"""例外を両側から処理する補題の有限検査。普通の点を白二点間の辺で表す。"""

from itertools import product


def jumps(outward, colors, side, root):
    # 色 0,1 はその回の終端、2 は未被覆の普通の点。
    active = {b for (_, b), c in zip(outward, colors, strict=True) if c == side}
    live = {i for i, c in enumerate(colors) if c == 2}
    used = set()
    for phase in (0, 1):
        if phase:
            assert root not in active
            active.add(root)
        while True:
            can = [i for i in live if set(outward[i]) & active]
            if not can:
                break
            i = max(can) if side else min(can)
            a, b = outward[i]
            assert a in active and b not in active
            active.remove(a)
            active.add(b)
            live.remove(i)
            used.add(i)
    return used


def check(n):
    trees = marked = cases = removed = 0
    for parents in product(*(range(j) for j in range(1, n))):
        edges = list(enumerate(parents, 1))
        trees += 1
        for k, (x, y) in enumerate(edges):
            marked += 1
            seen = {x, y}
            outward = []
            todo = edges[:k] + edges[k+1:]
            while todo:
                a, b = next(e for e in todo if set(e) & seen)
                todo.remove((a, b))
                if b in seen:
                    a, b = b, a
                assert a in seen and b not in seen
                seen.add(b)
                outward.append((a, b))
            assert len(seen) == n
            for colors in product(range(3), repeat=n-2):
                left = jumps(outward, colors, 0, x)
                right = jumps(outward, colors, 1, y)
                assert not left & right
                assert len(left) + len(right) <= colors.count(2)
                cases += 1
                removed += len(left) + len(right)
    assert cases == marked * 3**(n-2) == trees * (n-1) * 3**(n-2)
    print(n, trees, marked, cases, removed)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    for size in range(2, 7):
        check(size)
