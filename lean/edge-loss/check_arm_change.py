"""Local test for LeafRoot.md. Phase change represents the old play at a."""
from collections import Counter, deque
from check_root_arm import check


def trial(n, r, occupied, opening):
    # Vertices 1..n belong to the path. After replay the attachment is 0.
    root = 1 << r
    actions = [(root, 0)]
    for y in (r-1, r+1):
        if y <= n:
            actions.append((root | (1 << y), 0))  # U
            if y > 0:
                actions.append((root, 1 << y))    # L, never land at 0
    for b in range(1, n):
        for step in (1, -1):
            if b + step > 0:
                actions.append(((1 << b) | (1 << (b-step)), 1 << (b+step)))
    seen = set()
    todo = deque([(0, (2 << n)-2, False)])
    while todo:
        cost, pegs, done = todo.popleft()
        if (pegs, done) in seen:
            continue
        seen.add((pegs, done))
        if done and not pegs & (pegs >> 1):
            return cost - n//2
        if not done:
            if opening == 'U' and not pegs & 2:
                todo.appendleft((cost, pegs | 2 | occupied, True))
            if opening == 'D':
                if r == 1 and pegs & 2:
                    todo.appendleft((cost, (pegs ^ 2) | occupied, True))
                if n >= 2 and pegs & 6 == 2:
                    todo.appendleft((cost, (pegs ^ 6) | occupied, True))
        if not pegs & root:
            todo.appendleft((cost, pegs | root, done))
        for take, give in actions:
            if pegs & (take | give) == take:
                todo.append((cost + 1, pegs ^ take ^ give, done))
    raise AssertionError("no local play")


if __name__ == "__main__":
    counts = Counter()
    for n in range(1, 16):
        for r in range(1, n+1):
            for occupied in (0, 1):
                u = trial(n, r, occupied, 'U')
                d = trial(n, r, occupied, 'D')
                counts[check(r, n-r, occupied), u] += 1
                assert u < 3 or occupied
                assert 5*d <= n
    print(sorted(counts.items()))
    assert sum(k for (a, b), k in counts.items() if b < a) == 75
    assert counts[3, 3] == 37
