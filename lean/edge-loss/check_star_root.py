"""Adjacent rooted costs in trees of radius two, from original moves."""
from collections import Counter
from check_move_to_leaf import numbers


def instances(total, least=2):
    # Length includes the centre of the star but not the common vertex.
    yield ()
    for k in range(least, total+1):
        for rest in instances(total-k, k):
            yield (k-1,) + rest


def verify(arms, z):
    edges = [(0, i) for i in range(1, z+1)]
    n = z+1
    for a in arms:
        edges.append((0, n))
        edges.extend((n, n+j) for j in range(1, a+1))
        n += a+1
    s, k = len(arms), arms.count(1)
    mc = numbers(n, edges, 0)
    ml = numbers(n, edges, 1)
    extra = max(0, (s-2*k)//3)
    alpha = z+sum(arms)
    assert mc == (alpha, s if s else 1, -int(s > 0)), (arms, z, mc)
    assert ml == (alpha, s+1+extra, extra), (arms, z, ml)
    return ml[1]-mc[1]


def run():
    counter = Counter()
    for z in range(1, 15):
        for arms in instances(14-z):
            counter[verify(arms, z)] += 1
    print("trees", counter.total(), "cost difference", sorted(counter.items()))
    for arms, z in [((2,)*5, 1), ((2,)*6, 1),
                    ((1, 2, 2, 2, 2), 2), ((1, 1, 1, 2, 2, 2, 2), 1)]:
        print(arms, z, verify(arms, z))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run()
