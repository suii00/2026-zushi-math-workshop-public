"""Problem 13. Search projected moves and replay the actual jumps on pendant paths."""
from functools import cache
from itertools import product


def replay(k, marks, path, gate, root, mode, moves):
    n = 2*k + int(path)
    edges = {frozenset((i, i+1)) for i in range(n-1)}
    if not path:
        edges.add(frozenset((n-1, 0)))
    occupied = set(range(n))
    if path:
        occupied.remove(0)
    special = frozenset((n-2, n-1))
    used = 0
    contact, words = {}, {}
    for i, mark in enumerate(marks):
        if mark:
            b, w, c = 2*i+1, n+2*i, n+2*i+1
            edges.update([frozenset((b, w)), frozenset((w, c))])
            occupied.update([w, c])
            words[b] = ""
            contact[w] = b
    if not path:
        deletion, *moves = moves
        assert deletion[0] == root and len(set(deletion)) == len(deletion)
        assert len(deletion) == (1 if mode == "D" else 2)
        if mode == "U":
            assert frozenset(deletion) in edges
            assert not gate or frozenset(deletion) != special
            if deletion[1] >= n:
                words[contact[deletion[1]]] += "D"
        for v in deletion:
            occupied.remove(v)
    for a, b, z in moves:
        assert len({a, b, z}) == 3
        for e in (frozenset((a, b)), frozenset((b, z))):
            assert e in edges
            if gate and e == special:
                used += 1
                assert b == n-1 and used == 1
        assert a in occupied and b in occupied and z not in occupied
        occupied.difference_update([a, b])
        occupied.add(z)
        if b in contact:
            assert a == b+1 and z == contact[b]
            words[z] += "U"
        elif a in contact or z in contact:
            assert b == contact.get(a, contact.get(z))
            assert min(a, z) < n
            words[b] += "D" if a in contact else "C"
        else:
            assert max(a, b, z) < n
    assert all(w in ("D", "U", "UC") for w in words.values())
    assert not any(v < n and v % 2 for v in occupied)
    if gate and not used:
        assert n-2 not in occupied
    holes = k - sum(v < n for v in occupied)
    score = 2*k - 5*(holes + list(words.values()).count("U"))
    if path:
        assert 0 in occupied and n-1 not in occupied and score >= 1
    else:
        assert score >= -1


def check(k, path=False, gate=False, shift=0):
    n = 2*k + int(path)
    full = (1 << n)-1
    odd = sum(1 << j for j in range(1, n, 2))
    # Masks of taken and filled sites, fresh branch, pending C, use of
    # the specified edge, and the corresponding physical triple.
    rules = []
    for j in range(n):
        for d in (-1, 1):
            if path and not 0 <= j+d < n:
                continue
            q, l = (j+d) % n, (j-d) % n
            b, v, u = 1 << j, 1 << q, 1 << l
            if gate and (j, q) == (n-2, n-1):
                continue
            effect = int(gate and (j, q) == (n-1, n-2))
            if j % 2:
                w = n+j-1
                rules.append((b, v, b, 0, effect, (w, j, q)))
                rules.append((b | v, 0, 0, b, effect, (q, j, w)))
            if path and not 0 <= j-d < n:
                continue
            if gate and (j, l) == (n-2, n-1):
                continue
            rules.append((b | v, u, 0, 0, int(gate and j == n-1), (q, j, l)))

    @cache
    def search(mask, new, pending, used):
        if not new and not mask & odd:
            loss = k - mask.bit_count() + pending.bit_count()
            if (2*k - 5*loss >= (1 if path else -1)
                    and (not path or mask & 1 and not mask >> (n-1))
                    and (not gate or used or not mask & (1 << (n-2)))):
                return ()
        for take, fill, fresh, back, effect, move in rules:
            if (mask & take == take and not mask & fill
                    and new & fresh == fresh and pending & back == back
                    and used+effect <= 1):
                tail = search(mask ^ take ^ fill, new ^ fresh, pending ^ back, used+effect)
                if tail is not None:
                    return (move,) + tail
        available = new & ~mask
        while available:
            bit = available & -available
            available -= bit
            j = bit.bit_length()-1
            tail = search(mask | bit, new ^ bit, pending | bit, used)
            if tail is not None:
                return ((n+j, n+j-1, j),) + tail
        return None

    count = 0
    for marks in product(range(2), repeat=k):
        if path and marks == (1, 0, 1):
            continue
        if shift == 2 and sum(marks) > 1:
            continue
        new = sum(t << (2*i+1) for i, t in enumerate(marks))
        if path:
            moves = search(full-1, new, 0, 0)
            assert moves is not None, marks
            replay(k, marks, True, False, None, None, moves)
            count += 1
            continue
        for r in (2*shift, 2*shift+1):
            start = full ^ (1 << r)
            for mode in ("D", "U"):
                if mode == "D":
                    first = [((r,), start, new)]
                else:
                    first = [((r, q), start ^ (1 << q), new)
                             for q in ((r+1) % n, (r-1) % n)]
                    if new & (1 << r):
                        first.append(((r, n+r-1), start, new ^ (1 << r)))
                for deletion, mask, left in first:
                    moves = search(mask, left, 0, 0)
                    if moves is not None:
                        replay(k, marks, False, gate, r, mode, (deletion,) + moves)
                        count += 1
                        break
                else:
                    raise AssertionError((k, marks, r, mode))
    search.cache_clear()
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    print("paths", check(3, path=True))
    for size in range(2, 5):
        print("cycle", 2*size, check(size))
    for size in range(5, 8):
        print("gate", 2*size, *(check(size, gate=True, shift=i) for i in range(3)))
