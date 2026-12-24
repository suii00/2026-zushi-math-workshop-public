"""Check the ten published continued-fraction coefficients using rational enclosures."""
from fractions import Fraction as F
from math import isqrt
from decimal import Decimal, localcontext


A = [4, 6, -42, -116, 4010, -4958, -7820, 2668, 4564, 560]
B = [6, -34, -14, -2146, -3316, 8684, 7082, -3684, 1662, -158]
SCALE = 10**100


def phi(terms):
    tail = F(0)
    for term in reversed(terms):
        tail = F(1 if term > 0 else -1) / (abs(term) + tail)
    return tail


def root_bounds(x):
    lo = isqrt(x.numerator * SCALE**2 // x.denominator)
    return F(lo, SCALE), F(lo + 1, SCALE)


def error_interval(horizontal):
    low, high = root_bounds((1 + horizontal)**2 + F(9, 4))
    sqrt3_low, sqrt3_high = root_bounds(F(3))
    target_low, _ = root_bounds(2 * sqrt3_low)
    _, target_high = root_bounds(2 * sqrt3_high)
    return low - target_high, high - target_low


def display(q):
    with localcontext() as context:
        context.prec = 21
        return f"{Decimal(q.numerator) / Decimal(q.denominator):.19E}"


if __name__ == "__main__":
    assert phi([4, 5]) == F(5, 21)  # Figure 4
    p, q = phi(A), phi(B)
    for terms in [A, B]:
        assert all(x % 2 == 0 for x in terms)
        assert all((x % 4 == 0) == (y > 0) for x, y in zip(terms, terms[1:]))
    ell_sum = (2 - p - q) / 4
    alt = (p + q) / 4
    e = F("4.63451e-56")
    literal = error_interval(ell_sum)
    alternative = error_interval(alt)
    assert literal[0] > F("0.18")
    assert -e < alternative[0] < alternative[1] < 0
    print("stage=10, phi1,phi2 =", p, q)
    for label, pair in [("printed shifts", literal), ("phi sum / 4", alternative)]:
        print(label, "signed edge error:", *(display(x) for x in pair))
