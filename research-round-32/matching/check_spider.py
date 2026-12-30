"""Compare every labelled terminal on each tree with the pairs in Spider.md."""


def direct(r):
    n = 2*r + 4
    # a=0, b=1, v_i=2+2i, u_i=3+2i
    neighbor = [0] * n
    for i in range(0, n, 2):
        neighbor[i] |= 2
        neighbor[1] |= 1 << i
        if i:
            neighbor[i] |= 1 << (i+1)
            neighbor[i+1] |= 1 << i
    side = sum(1 << i for i in range(0, n, 2))
    full = (1 << n) - 1
    initial = full ^ 7
    seen = {initial}
    todo = [initial]
    terminal = 0
    pairs = set()
    while todo:
        pegs = todo.pop()
        moves = 0
        independent = True
        middle = pegs
        while middle:
            m = middle & -middle
            middle ^= m
            adj = neighbor[m.bit_length()-1]
            start = adj & pegs
            if start:
                independent = False
            while start:
                u = start & -start
                start ^= u
                landing = adj & ~pegs
                while landing:
                    w = landing & -landing
                    landing ^= w
                    moves += 1
                    after = pegs ^ u ^ m ^ w
                    if after not in seen:
                        seen.add(after)
                        todo.append(after)
        assert (moves == 0) == independent
        if independent:
            terminal += 1
            pairs.add(((pegs & side).bit_count(), (pegs & ~side).bit_count()))
    return len(seen), terminal, pairs


def main():
    for r in range(1, 10):
        visited, terminal, pairs = direct(r)
        odd = {(p-t, p+1+t) for p in range(1, r+1)
               for t in range(p+1) if 2*p+t <= r}
        even = {(0, 2*t+2) for t in range(r+1) if 3*t+1 <= r}
        assert pairs == odd | even
        h = r + 2
        needed = min(y for x, y in pairs if 2*(x+y) >= h)
        assert needed == (h+1)//4 + 1
        print(r, visited, terminal, len(pairs), max(x+y for x, y in pairs), needed)


if __name__ == "__main__":
    main()
