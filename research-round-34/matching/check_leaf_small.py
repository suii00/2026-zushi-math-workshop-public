"""白黒間が非連結で黒い葉を含む八点以下の対象を駒配置で検査。"""

from itertools import combinations, combinations_with_replacement, permutations

from check_forest_small import bits, exact, operations


def component(graph, start):
    seen, todo = 0, start
    while todo:
        v = todo & -todo
        seen |= v
        todo = (todo | graph[v]) & ~seen
    return seen


def cases(n):
    for k in range((n + 2) // 3, n // 2 + 1):
        black = [1 << i for i in range(k)]
        white = [1 << i for i in range(k, n)]
        choices = white + [x | y for x, y in combinations(white, 2)]
        for rows in combinations_with_replacement(sorted(choices), k):
            if not any(mask.bit_count() == 1 for mask in rows):
                continue
            # 白の番号を替えた後、黒の番号を付け直したときの最小形。
            def reordered(order):
                rename = dict(zip(white, order))
                return tuple(sorted(sum(rename[v] for v in bits(row)) for row in rows))
            if any(reordered(order) < rows for order in permutations(white)):
                continue
            base = {v: 0 for v in black + white}
            for b, neighbors in zip(black, rows):
                base[b] = neighbors
                for w in bits(neighbors):
                    base[w] |= b
            if not all(base.values()):
                continue
            classes = {}
            rest = sum(base)
            while rest:
                part = component(base, rest & -rest)
                if part.bit_count() == n:
                    break
                points = list(bits(part & sum(black)))
                degrees = [base[v].bit_count() for v in points]
                if sum(degrees) != part.bit_count() - 1 or degrees.count(1) > 1:
                    break
                for v in bits(part):
                    if v in black:
                        classes[v] = 2 if base[v].bit_count() == 2 else 3
                    else:
                        classes[v] = degrees.count(1)
                rest ^= part
            if rest:
                continue
            extra = list(combinations(black, 2))
            for mask in range(1 << len(extra)):
                graph = base.copy()
                for i, (u, v) in enumerate(extra):
                    if mask >> i & 1:
                        graph[u] |= v
                        graph[v] |= u
                if component(graph, 1).bit_count() == n:
                    yield graph, classes, k


def restricted(graph, root, moves):
    jump, independent = moves
    done = {"": {sum(graph)}}
    best = len(graph) + 1
    for word in ("U", "UL", "UC", "UCU"):
        previous = done[word[:-1]]
        if word[-1] == "C":
            possible = {p | root for p in previous if not p & root}
        else:
            possible = {p ^ root ^ v for p in previous if p & root
                        for v in bits(graph[root]) if bool(p & v) == (word[-1] == "U")}
        todo = list(possible)
        for p in todo:
            if word[-1] != "C" and not p & root and independent[p]:
                cost = len(graph) - p.bit_count() + word.count("C") + word.count("L")
                best = min(best, cost - word.count("U"))
            for q in jump[p]:
                if q not in possible:
                    possible.add(q)
                    todo.append(q)
        done[word] = possible
    return best


def check():
    least = (1, 3, 4), (2, 3, 5), (2, 5, 8), (2, 4, 7)
    observed = [[100] * 3 for _ in least]
    empty = 100
    for n in range(4, 9):
        boards = roots = 0
        for graph, classes, k in cases(n):
            boards += 1
            moves = operations(graph)
            for root, cls in classes.items():
                roots += 1
                if cls >= 2:
                    h = restricted(graph, root, moves)
                    empty = min(empty, n - 5 * (h - k))
                    assert empty >= 2
                for i, s in enumerate((0, 1, -1)):
                    cost = exact(graph, root, moves, direction=s)
                    assert cost % 2 == 0
                    bound = n - 5 * (cost // 2 - k)
                    observed[cls][i] = min(observed[cls][i], bound)
                    assert bound >= least[cls][i]
        print(n, boards, roots)
    print("min", *observed, "black empty", empty)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    check()
