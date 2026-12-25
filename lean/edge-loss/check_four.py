"""Small tree rules and numerical inequalities for the one-step saving."""

from itertools import product

from short_price import ONE, add, less
from supply13_exact_words import child_lists, counts, root_type, stable_variants


def power(n):
    a,b = ONE
    for _ in range(n):
        a,b = b,a+b
    return a,b


def verified(w, z, n, extra):
    a,b = counts(w)
    # Pessimistically allow one extra E when we have no third F.
    cost = b, a + (extra and w.count('F') < 3)
    return not less(add(power(n), power(z)), cost)


def tree_rules():
    types = {}
    for n in range(1,14):
        roots, split = set(), set()
        for children in child_lists(n-1,types):
            for z in (0,1):
                if not children and not z:
                    continue
                if z and any(types[k][j][0] for k,j in children):
                    continue
                root = root_type(children,z,types)
                roots.add(root)
                if len(children) >= 2:
                    split.add(root)
        types[n] = sorted(roots, key=lambda t: (t[0], sorted(t[1]), sorted(t[2])))
        if n >= 12:
            for z,packed,hole in roots:
                assert any(verified(w,z,n-6,True)
                           for w in packed | set(stable_variants(hole)))
            print("child", n, len(roots))
        if n == 13:
            for z,packed,hole in split:
                assert any(verified(w,z,n-7,False)
                           for w in packed | set(stable_variants(hole)))
            print("branch", n, len(split))


def branches():
    # The first two rows of the path table in Rigidity.md.
    full = [0,2,3,4,6,6,9,13,20,31,49,78,125]
    one = [0,2,3,4,4,5,5,6,6,9,13,20,31]

    def check(w, n):
        # w is an upper bound on W_A+W_B, multiplied by 1000.
        c,d = power(n-8)
        assert not less((1000*(1+c),1000*d), (w,0)), (w,n)

    tall = balanced = tail = 0
    for a,b in product(range(1,13),repeat=2):
        n = 1+a+b
        if a >= 2 and 3 <= b <= 11 and n >= 14:
            w = 1000*(one[a] if b <= 7 else full[a])+1371*b
            check(w,n)
            tall += 1
        if a <= b <= a+1 and n >= 14:
            check(1000*(full[a]+one[b]),n)
            balanced += 1
        # A final leaf attached to the vertex at the end of the chord.
        # b is the length of the other path below this vertex.
        n = 3+a+b
        if b <= a <= b+1 and n >= 14:
            w = min(1000*full[a]+1619*(one[b]+1),
                    1000*one[a]+1619*(full[b]+1))
            check(w,n)
            tail += 1
    print("branch sums", tall, balanced, tail)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    branches()
    tree_rules()
