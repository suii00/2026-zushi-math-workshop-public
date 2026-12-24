"""Three labelled stars on four vertices. Python 3.12, standard library."""
from itertools import combinations, product
from check_leaf_tree import UnionViolation, choose_forest

vertices = tuple(range(4))
stars = [(center, neighbors)
         for center in vertices
         for k in range(4)
         for neighbors in combinations([x for x in vertices if x != center], k)]


def surplus(stars):
    for k in range(1, len(stars) + 1):
        for family in combinations(stars, k):
            union = {x for center, neighbors in family for x in (center, *neighbors)}
            if len(union) <= k:
                return False
    return True


def forest(stars, choice):
    labels = list(vertices)
    for (x, neighbors), y in zip(stars, choice, strict=True):
        if y not in neighbors or labels[x] == labels[y]:
            return False
        labels = [labels[x] if z == labels[y] else z for z in labels]
    return True


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    success = failure = 0
    for family in product(stars, repeat=3):
        possible = any(forest(family, choice)
                       for choice in product(*(neighbors for _, neighbors in family)))
        assert surplus(family) == possible
        try:
            result = choose_forest(family)
        except UnionViolation as exc:
            failure += 1
            assert not possible
            indices = exc.indices
            assert indices and indices <= set(range(len(family)))
            vertices_used = set()
            for i in indices:
                center, neighbors = family[i]
                vertices_used.update((center, *neighbors))
            assert len(vertices_used) <= len(indices)
        else:
            success += 1
            assert possible and forest(family, result)
    print(f"possible={success} impossible={failure}")
