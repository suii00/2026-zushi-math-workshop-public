"""Construct optimal signed two-position groups for proper divisors of 225."""

from math import gcd

from audit_repeated_packing225 import MODULUS, PERIOD, physical_packing


def cyclic_runs(cycle):
    size = len(cycle)
    allowed = tuple(gcd(a, MODULUS) == 1 for a in cycle)
    for k in range(size):
        if allowed[k] and not allowed[k - 1]:
            run = []
            for offset in range(size):
                j = (k + offset) % size
                if not allowed[j]:
                    break
                run.append(cycle[j])
            yield run


def signed_magnitude(residue):
    residue %= MODULUS
    return residue if residue <= MODULUS // 2 else residue - MODULUS


def make_family(target):
    step = MODULUS // target
    cycles = gcd(step, 15) == 15
    family = []
    for a in range(1, (step + 1) // 2):
        if gcd(a, step) != 1:
            continue
        points = tuple(a + j * step for j in range(target))
        if cycles:
            assert all(gcd(p, MODULUS) == 1 for p in points)
            edges = tuple(zip(points, points[1:] + points[:1]))
        else:
            runs = tuple(cyclic_runs(points))
            assert all(len(run) in (2, 4) for run in runs)
            edges = tuple((p, q) for run in runs for p, q in zip(run[::2], run[1::2]))
        family.extend((1, (signed_magnitude(-p), signed_magnitude(q))) for p, q in edges)
    return (2 if cycles else 1), family


def main():
    print("modulus, slope, periods, columns, independent inputs")
    for target in (3, 5, 9, 15, 25, 45, 75):
        repeats, family = make_family(target)
        coefficient = MODULUS // target
        packing = physical_packing(repeats, family, coefficient)
        assert len(packing) == PERIOD * repeats // 2
        print(target, coefficient, repeats, PERIOD * repeats, len(packing))


if __name__ == "__main__":
    main()
