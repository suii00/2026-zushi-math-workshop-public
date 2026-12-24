"""Problem 08 (Round 12): Exact non-Pisot spectral analysis and 1-step lifting drift law
for Dekking's abelian-cube-free morphism (0->0012, 1->112, 2->022):
  M = [[2,0,1],[1,2,0],[1,1,2]], char poly (lambda-2)^3 - (lambda-2) - 1 = 0,
  eigenvalues lambda_1 = 2 + rho (~3.324718), |lambda_{2,3}| = sqrt(4 - 2*rho + 1/rho) (~1.451014 > 1, NON-PISOT).
  Exact 1-step lifting law for equal-length equal-projection blocks with dP = alpha*(e, -d, d-e):
    dL' = alpha * e,   dpi' = alpha * (d^2 - d*e + e^2).
Verified directly on Round 10's gen 9 -> gen 10 words for (8,3) and (1,-7)."""
import math


def expand(t):
    return "".join("0012" if c == "0" else ("112" if c == "1" else "022") for c in t)


def parikh(s):
    return (s.count("0"), s.count("1"), s.count("2"))


def main():
    # 1. Exact spectral verification via plastic constant rho (real root of x^3 - x - 1 = 0)
    rho = ((9 + math.sqrt(69)) / 18) ** (1 / 3) + ((9 - math.sqrt(69)) / 18) ** (1 / 3)
    assert abs(rho ** 3 - rho - 1) < 1e-14
    lam1 = 2 + rho
    # Secondary eigenvalues are 2 + omega where omega^2 + rho*omega + 1/rho = 0,
    # so |2 + omega|^2 = 4 + 2*(omega+bar_omega) + |omega|^2 = 4 - 2*rho + 1/rho.
    mod2_sq = 4 - 2 * rho + 1 / rho
    mod2 = math.sqrt(mod2_sq)
    assert mod2 > 1.451
    print(f"Dekking matrix M spectrum: rho={rho:.12f}, lam1={lam1:.12f}, |lam_2,3|={mod2:.12f} (> 1, NON-PISOT)")

    # 2. Algebraic identity check for M * (e, -d, d-e)^T = (d+e, e-2d, 2d-e)^T
    #    => sum of entries (dL') = (d+e)+(e-2d)+(2d-e) = d + e?? WAIT: CHECK!
    #    M = [[2,0,1],[1,2,0],[1,1,2]] applied to u = (e, -d, d-e):
    #      row 0: 2*e + 0 + (d-e) = d + e
    #      row 1: e - 2*d + 0     = e - 2*d
    #      row 2: e - d + 2*(d-e) = d - e
    #    Sum = (d+e) + (e-2d) + (d-e) = e !!
    #    Projection (d, e, 0) . (M u) = d*(d+e) + e*(e-2d) = d^2 - d*e + e^2 !!
    for d in range(-10, 11):
        for e in range(-10, 11):
            u = (e, -d, d - e)
            Mu = (2 * u[0] + u[2], u[0] + 2 * u[1], u[0] + u[1] + 2 * u[2])
            assert sum(Mu) == e
            assert d * Mu[0] + e * Mu[1] == d * d - d * e + e * e
            if (d, e) != (0, 0):
                assert d * d - d * e + e * e > 0
    print("Algebraic 1-step drift law verified for all (d,e) in [-10..10]^2: dL'=alpha*e, dpi'=alpha*(d^2-de+e^2) > 0.")

    # 3. Direct check on actual Dekking gen 9 -> gen 10 words for Round 10 surviving cuts (8,3) and (1,-7)
    w = "0"
    for _ in range(9):
        w = expand(w)
    for name, d, e, s9, h9 in [("(8,3)", 8, 3, 31250, 4098), ("(1,-7)", 1, -7, 18228, 4097)]:
        b1 = w[s9:s9 + h9]
        b2 = w[s9 + h9:s9 + 2 * h9]
        b3 = w[s9 + 2 * h9:s9 + 3 * h9]
        p1, p2, p3 = parikh(b1), parikh(b2), parikh(b3)
        d12 = tuple(p2[i] - p1[i] for i in range(3))
        d23 = tuple(p3[i] - p2[i] for i in range(3))
        a12 = d12[0] // e
        a23 = d23[0] // e
        assert d12 == (a12 * e, -a12 * d, a12 * (d - e))
        assert d23 == (a23 * e, -a23 * d, a23 * (d - e))
        ib1, ib2, ib3 = expand(b1), expand(b2), expand(b3)
        proj = lambda s: d * s.count("0") + e * s.count("1")
        assert len(ib2) - len(ib1) == a12 * e and len(ib3) - len(ib2) == a23 * e
        assert proj(ib2) - proj(ib1) == a12 * (d * d - d * e + e * e)
        assert proj(ib3) - proj(ib2) == a23 * (d * d - d * e + e * e)
        print(
            f"  Actual Dekking gen 9->10 {name}: alpha=({a12},{a23}), "
            f"dL'=({len(ib2)-len(ib1)},{len(ib3)-len(ib2)}), "
            f"dpi'=({proj(ib2)-proj(ib1)},{proj(ib3)-proj(ib2)}) [EXACT MATCH]"
        )


if __name__ == "__main__":
    main()
