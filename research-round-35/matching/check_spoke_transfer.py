"""問題13。旧盤に付けた九点枝二本に根を渡す56条件を調べる。"""

from collections import deque
from itertools import permutations

from check_spokes import EDGES, jump

Z = 18
PORT = 1 << Z
FULL = 2*PORT-1
WHITE = sum(1 << (k+i) for k in (0, 9) for i in (0, 2, 4, 6, 8))
GRAPH = EDGES + [(a+9, b+9) for a, b in EDGES] + [(0, Z), (9, Z)]
EDGES2 = set(GRAPH) | {(b, a) for a, b in GRAPH}
PATHS = [((1 << a) | (1 << b) | (1 << c), (1 << a) | (1 << b), (a, b, c))
         for a, b, c in permutations(range(19), 3) if (a, b) in EDGES2 and (b, c) in EDGES2]


def search(word, q, root):
    # 通常手と新根の初手。旧手順全体を一ブロックとして途中に挿入する。
    queue = deque()
    seen = set()

    def add(m, done, moves):
        if (m, done) not in seen:
            seen.add((m, done))
            queue.append((m, done, moves))

    add(FULL ^ (1 << root), False, ("D",))
    for a, b in sorted(EDGES2):
        if a == root:
            add(FULL ^ (1 << root) ^ (1 << b), False, ("U"+str(b),))

    def block(m, i, tokens, moves):
        if i == len(word):
            add((m & ~PORT) | (q << Z), True, moves + (tokens,))
            return
        c = word[i]
        if not i and bool(m & PORT) != (c != "D"):
            return
        if c == "D":
            block(m, i+1, tokens + ("d",), moves)
            return
        for x in (0, 9):
            bit = 1 << x
            if (c == "U" and not m & bit) or (c == "L" and m & bit):
                block(m ^ bit, i+1, tokens + (c.lower()+str(x),), moves)
            if c == "C" and m & bit and m & (bit << 1):
                block(m ^ (3*bit), i+1, tokens + ("c"+str(x),), moves)

    while queue:
        m, done, moves = queue.popleft()
        if done and not m & ~WHITE:
            return moves
        if not done:
            block(m, 0, (), moves)
        for mask, source, path in PATHS:
            if m & mask == source:
                add(m ^ mask, done, moves + (path,))
    raise AssertionError((word, q, root))


def replay(word, q, root, moves):
    """集合で再生し、旧隣点を一操作ごとに仮に置いて通常手の形を確認。"""
    s = set(range(19))
    s.remove(root)
    if moves[0] != "D":
        assert moves[0].startswith("U")
        b = int(moves[0][1:])
        assert (root, b) in GRAPH or (b, root) in GRAPH
        s.remove(b)
    extra = 1
    done = False
    for item in moves[1:]:
        if isinstance(item[0], int):
            jump(s, GRAPH, *item)
            extra += 1
            continue
        assert not done and "".join(x[0].upper() for x in item) == word
        done = True
        for i, token in enumerate(item):
            op = token[0]
            # 旧手順の通常手が挟まる。次の文字に必要な旧盤側は旧手順が保証。
            if i:
                s.discard(Z)
                if op != "c":
                    s.add(Z)
            if op == "d":
                assert Z not in s
                extra -= 1
                continue
            x = int(token[1:])
            assert x in (0, 9)
            if op == "c":
                jump(s, GRAPH, x+1, x, Z)
                extra += 1
            elif op == "u":
                s.add(19)
                jump(s, GRAPH + [(19, Z)], 19, Z, x)
            else:
                assert op == "l"
                jump(s, GRAPH + [(19, Z)], x, Z, 19)
                s.remove(19)
        s.discard(Z)
        if q:
            s.add(Z)
    assert done and all(v < Z and v % 9 in (0, 2, 4, 6, 8) for v in s)
    return extra


def main():
    for word, limits in [("D", (12, 12)), ("U", (12, 13)),
                         ("UL", (12, 12)), ("UCU", (13, 13))]:
        for q in range(2):
            row = [replay(word, q, root, search(word, q, root)) for root in range(7)]
            assert max(row) == limits[q]
            print(word, q, *row)


if __name__ == "__main__":
    main()
