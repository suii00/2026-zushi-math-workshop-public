"""Bridge forks with a mandatory leaf, by direct game distances."""
from collections import Counter
from itertools import product
from check_cactus_apex_small import direct


def families():
    for stem, left, right, extra in product(range(1, 4), (0, 1, 3),
                                             (-1, 0, 1, 3), range(3)):
        if right > left:
            continue
        # Vertex 0 is the root. At the junction add nothing, a leaf
        # or a triangle. A right arm of length -1 means the junction
        # is itself a contact.
        y = stem
        h = [(i, i+1) for i in range(y)]
        if extra:
            h.append((y, y+1))
        if extra == 2:
            h.extend([(y, y+2), (y+1, y+2)])
        last = y+extra
        contacts = set()
        for size in (left, right):
            if size == -1:
                contacts.add(y)
                continue
            h.append((y, last+1))
            h.extend((v, v+1) for v in range(last+1, last+size+1))
            last += size+1
            contacts.add(last)
            if size:
                h.append((last, last+1))
                last += 1
        p = last+1
        alpha, _, forced = direct(p, h)
        if not forced:
            continue
        for attached in (0, 1):
            if p+1+attached > 15:
                continue
            # A separate singleton component can also be attached to p.
            edges = h+([(p, p+1)] if attached else [])
            optional = sorted(set(range(1, p))-contacts)
            for subset in range(1 << len(optional)):
                chosen = contacts | {v for i, v in enumerate(optional) if subset >> i & 1}
                a, m, _ = direct(p+1+attached, edges+[(v, p) for v in sorted(chosen)])
                if a != alpha+attached:
                    continue
                assert 5*(m+a-p-1-attached) <= p+1+attached
                yield 'ancestor' if right == -1 else 'twins' if not left else 'arms'


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    print(dict(Counter(families())))
