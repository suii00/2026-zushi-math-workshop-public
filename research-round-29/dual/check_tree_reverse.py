"""四例の各穴での F_h を全独立集合からの逆探索で照合する。"""
from functools import cache


def verify(code, target):
    n = len(code) // 2 + 1
    adj = {i: set() for i in range(n)}
    for a, b in zip(code[::2], code[1::2]):
        i, j = ord(a) - ord("a"), ord(b) - ord("a")
        adj[i].add(j)
        adj[j].add(i)
    vertices = frozenset(range(n))

    @cache
    def reachable(s):
        if len(s) == n - 1:
            return vertices - s
        holes = set()
        for x in s:
            for y in adj[x] - s:
                for z in adj[y] - s:
                    holes.update(reachable((s - {x}) | {y, z}))
        return frozenset(holes)

    best = [0] * n
    alpha = 0
    for m in range(1 << n):
        s = frozenset(i for i in vertices if (m >> i) & 1)
        if any(adj[i] & s for i in s):
            continue
        alpha = max(alpha, len(s))
        for h in reachable(s):
            best[h] = max(best[h], len(s))
    assert best == [target] * n and 5 * (alpha - target) == n
    print(n, alpha, min(best), max(best))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("アサートを有効にしてください。")
    verify("abbcadde", 2)
    verify("abbcbdaeefegahhihj", 5)
    verify("abbccdaeeffgahhiij", 4)
    verify("abbccddebffgghaiijjkklimmnno", 6)
