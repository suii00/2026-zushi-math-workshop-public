"""三点集合の完全被覆から、二入力二出力の手順への帰着を直接検査する。"""

from collections import Counter
from itertools import combinations


def families(n):
    points = range(n)
    for sets in combinations(combinations(points, 3), n):
        if all(sum(i in row for row in sets) == 3 for i in points):
            yield sets


def cover(sets):
    n = len(sets)
    for indices in combinations(range(n), n // 3):
        if len(set().union(*(sets[j] for j in indices))) == n:
            return set(indices)
    return None


def instance(sets):
    n = len(sets)
    # 点名のかわりに各点に相異なる一ビットを割り当てる。
    bits = (1 << i for i in range(100 * n))
    f, permit, cursor = (next(bits) for _ in range(3))
    points = [next(bits) for _ in sets]
    tickets = [next(bits) for _ in range(n + 1)]
    vouchers = [[next(bits), next(bits)] for _ in sets]
    start = cursor | sum(points) | sum(tickets)
    end = 0
    moves = []

    def append(source, dest):
        nonlocal start, end
        while source.bit_count() < 2:
            bit = next(bits)
            start |= bit
            source |= bit
        while dest.bit_count() < 2:
            bit = next(bits)
            end |= bit
            dest |= bit
        assert source.bit_count() == dest.bit_count() == 2 and not source & dest
        moves.append((source, dest))
        return len(moves) - 1

    key = append(0, f | permit)
    blocks = []
    for j, ticket in enumerate(tickets):
        pos = ticket
        block = []
        row = sets[j] if j < n else range(n)
        if j == n:
            nxt = next(bits)
            block.append(append(pos | permit, nxt))
            pos = nxt
        for i in row:
            nxt = next(bits)
            block.append(append(pos | points[i], nxt))
            pos = nxt
        block.append(append(pos, ticket))
        blocks.append(block)

    discard = [append(t, 0) for t in tickets]
    control = []

    def step(source, dest):
        nonlocal cursor
        nxt = next(bits)
        control.append(append(cursor | source, nxt | dest))
        cursor = nxt

    for t in tickets:
        step(t, 0)
    for e in points:
        step(0, e)
    step(f, 0)
    for t in tickets:
        step(0, t)
    for first, second in vouchers:
        step(0, first)
        step(0, second)
    end |= cursor
    supplies = [[append(v, e) for v in pair] for pair, e in zip(vouchers, points)]
    assert not (start & end or (start | end) & f)
    assert start.bit_count() == end.bit_count()
    assert len(set(moves)) == len(moves)
    # 各手には、ほかの手に全く現れない入出力点が一つ以上ある。
    for k, (src, dst) in enumerate(moves):
        unique = (start & src) | (end & dst)
        for h, (u, v) in enumerate(moves):
            if h != k:
                unique &= ~(u | v)
        assert unique

    def order(chosen):
        # 通常はダミーを先に、追加した場合は被覆を先に使う。
        if chosen is None:
            early = {n}
            seq = [key]
        else:
            early = chosen
            seq = []
        for j in sorted(early):
            seq.extend(blocks[j])
        seq.extend(control)
        if chosen is not None:
            seq.append(key)
        counts = Counter()
        for j in range(n + 1):
            if j in early:
                continue
            for i in sets[j] if j < n else range(n):
                if counts[i]:
                    seq.append(supplies[i][counts[i] - 1])
                counts[i] += 1
            seq.extend(blocks[j])
        seq.extend(discard)
        assert sorted(seq) == list(range(len(moves)))
        return seq

    return start, end, f, moves, order


def replay(start, end, moves, order):
    board = start
    for k in order:
        source, dest = moves[k]
        assert board & source == source and not board & dest
        board ^= source | dest
    assert board == end


def unreachable(start, end, moves):
    # 被覆がない例は、使用済みの手や制御段階を追わず配置だけで全遷移を試す。
    pending = [start]
    seen = {start}
    while pending:
        pos = pending.pop()
        assert pos != end
        for a, b in moves:
            if pos & a == a and not pos & b:
                z = pos ^ (a | b)
                if z not in seen:
                    pending.append(z)
                    seen.add(z)
    return len(seen)


def run():
    for n in (4, 5, 6):
        yes = no = visited = 0
        for sets in families(n):
            choice = cover(sets)
            start, end, f, moves, order = instance(sets)
            replay(start, end, moves, order(None))
            if choice is None:
                visited += unreachable(start | f, end | f, moves)
                no += 1
            else:
                replay(start | f, end | f, moves, order(choice))
                yes += 1
        print(n, yes + no, yes, no, visited)


if __name__ == "__main__":
    run()
