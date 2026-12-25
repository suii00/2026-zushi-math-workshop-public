"""Independent arithmetic checks for Spikes.md. Python 3.12, no packages."""
from fractions import Fraction as Q
from math import comb, exp, fsum, lgamma, log, log2


def term(B, h, eps, i):
    w = h-1+eps+i
    return Q(comb(B, w)*comb(B-w, i) << (eps*w), 1 << comb(w, 2))


def exact():
    shifts = 0
    ratios = 0
    for B in (5, 8, 13, 21, 34, 55, 89, 144):
        for eps in (0, 1):
            for h in range(3, B):
                H = h-1+eps
                items = [term(B, h, eps, i) for i in range((B-H)//2+1)]
                before = [term(B, h-1, eps, i) for i in range((B-H+1)//2+1)]
                assert sum(before) == before[0]+sum(
                    t*(B-H-2*i)/(i+1) for i, t in enumerate(items))
                shifts += 1
                for i, t in enumerate(items[:-1]):
                    w = H+i
                    assert items[i+1]/t == Q((B-w-i)*(B-w-i-1) << eps,
                                             (w+1)*(i+1) << w)
                    ratios += 1
    pairs = 0
    for M in range(5, 27):
        for c in range(3, M//2+1):
            for w in range(1, M):
                for a in range(min(c-1, w)+1):
                    r = c-a
                    old = comb(c, a)*comb(M-1-c, w-a)
                    new = comb(c-1, a)*comb(M+1-c, w-a)
                    assert new*c >= r*old
                    assert comb(M-1, c)*M*c == comb(M, c-1)*(M-c)*(M-c+1)
                    assert comb(M-1, c)*old == (
                        comb(M-1, w)*comb(w, a)*comb(M-1-w, r))
                    pairs += 1
    print("shifts", shifts, "ratios", ratios, "contacts", pairs)


def fib(j):
    a, b = 0, 1
    for _ in range(j):
        a, b = b, a+b
    return a


def add_logs(a, b):
    return max(a, b)+log2(1+2**(-abs(b-a)))


def illustration(j):
    # Approximate values from the finite sums, not measurements of A_k.
    B = fib(j)
    X = log2(B)
    Y = log2(X)
    u = 2*X-2*Y+2*log2(exp(1))-1

    def lam(w):
        # log_2 lambda_w(B)
        return fsum(log2(B-i) for i in range(w))-lgamma(w+1)/log(2)-comb(w, 2)

    v = int(u)
    while lam(v+1) >= -X/2:
        v += 1
    while lam(v) < -X/2:
        v -= 1
    # Bound the numerical exponent when the second term is negligible.
    lp0 = -v+add_logs(lam(v), 1+lam(v-1)-2**min(100, lam(v))/log(2))
    values = []
    for eps, m in ((1, 1), (1, 3) if j % 2 else (0, 0)):
        H = v+m-1+eps
        weights = [1.]
        for i in range(200):
            w = H+i
            gap = B-w-i
            if gap <= 1:
                break
            exponent = eps-w+log2(gap)+log2(gap-1)-log2(w+1)-log2(i+1)
            weights.append(weights[-1]*2**exponent)
            if exponent < -1 and weights[-1] < 1e-28:
                break
        s = fsum(weights)
        V = s/fsum(t/(i+1) for i, t in enumerate(weights))
        U = eps*H+lam(H)+log2(s)
        log_Q = U-X-(lp0 if m == 3 else 0)
        values.append(f"{V:.4f}/{log_Q/X:.4f}")
    print(j, v, *values)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    exact()
    print("j v double single")
    for j in (63, 80, 125, 192, 511, 1024, 2047, 4095, 4096):
        illustration(j)
