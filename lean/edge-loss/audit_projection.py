"""Cross-check word projection on legal jumps without using the packet proof."""

from itertools import permutations


def records(size, branch):
    used = set()
    nodes = set(range(size)) | {-2, -1}
    edges = [(i, i+1) for i in range(size-1)] + [(-1, 0), (-2, 0)]
    if branch:
        nodes.add(-3)
        edges += [(-2, -3), (-3, -1)]
    neighbors = {x: set() for x in nodes}
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    jumps = [(a, b, c) for b in nodes for a, c in permutations(neighbors[b], 2)]

    def project(cut, a, b, c):
        if a > cut >= c:
            return "S" if b == cut else "F"
        if a <= cut < c:
            return "E" if b > cut else "R"
        return ""

    def visit(occupied, word, initial):
        if all(not (occupied & neighbors[x]) for x in occupied):
            used.add((initial, word, tuple(i in occupied for i in range(size))))
        for a, b, c in jumps:
            if a in occupied and b in occupied and c not in occupied:
                symbols = tuple(project(k, a, b, c) for k in range(1, size-2))
                visit(occupied ^ {a, b, c},
                      tuple(x+y for x,y in zip(word, symbols)), initial)

    for hole in nodes:
        visit(nodes - {hole}, ("",)*(size-3), tuple(i != hole for i in range(size)))
    return used


def greedy(state, goal, word):
    out = []
    for letter in word:
        if letter == 'R':
            if state:
                out.append('E')
            state = True
        else:
            if not state:
                out.append('F')
            state = False
            if letter == 'F':
                out.append('S')
            if letter == 'E':
                out.append('R')
    if state != goal:
        out.append('E' if state else 'F')
    return ''.join(out)


def reduction(word, out):
    if not word:
        return not out
    if out and word[0] == out[0] and reduction(word[1:], out[1:]):
        return True
    return any(reduction(word[:i] + word[i+2:], out)
               for i in range(len(word)-1) if word[i:i+2] in ("FE", "EF"))


def no_larger(u, v):
    # 2 * (J(v) - J(u)) = a + b sqrt(5).
    f, s, e, r = [v.count(c) - u.count(c) for c in "FSER"]
    a = f + 2*s + 3*e - 2*r
    b = f-e
    if a >= 0:
        return b >= 0 or a*a >= 5*b*b
    return b > 0 and a*a <= 5*b*b


def main():
    samples = checks = 0
    for size in range(5, 12):
        for branch in (False, True):
            for initial, physical, target in records(size, branch):
                samples += 1
                for i in range(len(physical)-1):
                    early = physical[i]
                    for t in range(i+1, len(physical)):
                        cut = t+1
                        v = greedy(initial[cut], target[cut], physical[t-1])
                        assert reduction(physical[t], v)
                        early = greedy(initial[cut], target[cut], early)
                        assert no_larger(early, physical[t])
                        checks += 1
    print("terminal projections", samples, "comparisons", checks)


if __name__ == '__main__':
    main()
