"""ThreeShortArms.md, section 4. All labelled graphs on five vertices."""
from itertools import combinations


def check_all():
    vertices = range(5)
    pairs = list(combinations(vertices, 2))
    subsets = [set(s) for k in range(6) for s in combinations(vertices, k)]
    graphs = matchings = tests = 0
    for mask in range(1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if mask >> i & 1]

        def independent(s):
            return all(i not in s or j not in s for i, j in edges)

        stable = [s for s in subsets if independent(s)]
        alpha = len(stable[-1])
        largest = [s for s in stable if len(s) == alpha]
        # A matching of size n-alpha is necessarily maximum.
        witnesses = []
        for choice in combinations(edges, 5-alpha):
            mate = {u: v for i, j in choice for u, v in ((i, j), (j, i))}
            if len(mate) == 2*len(choice):
                witnesses.append(mate)
        if not witnesses:
            continue
        graphs += 1
        for mate in witnesses:
            matchings += 1
            for q in subsets:
                forced = q.union(set(vertices)-set(mate))
                while True:
                    size = len(forced)
                    for i, j in edges:
                        if i in forced and j in mate:
                            forced.add(mate[j])
                        if j in forced and i in mate:
                            forced.add(mate[i])
                    if size == len(forced):
                        break
                answers = [s for s in largest if q <= s]
                assert independent(forced) == bool(answers)
                if answers:
                    # Check the restricted exchange property as well.
                    fixed = answers[0]
                    best = min(len(s & fixed) for s in answers)
                    for s in answers:
                        if len(s & fixed) != best:
                            continue
                        w = set()
                        for i in set(vertices)-s:
                            near = {j for j in s if (min(i, j), max(i, j)) in edges}
                            if len(near) == 1 and not (near & q):
                                w.add(i)
                        assert w <= fixed and independent(w)
                tests += 1
    return graphs, matchings, tests


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    print(check_all())
