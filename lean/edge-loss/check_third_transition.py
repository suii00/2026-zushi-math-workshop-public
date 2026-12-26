"""Independent numerical check of ThirdRelative (1), (12), (13), even p."""
from math import ceil, comb, erfc, exp, expm1, fsum, isqrt, log, sqrt


def profile(M, top):
    # exp(-lambda[w+1]) * E_C mu_0, with E_C mu_0 = lambda[w] / 2**w.
    for w in range(1, (top**9).bit_length()):
        den = 1 << (w * (w + 1) // 2)
        a = comb(M, w + 1)
        if a < 800 * den:
            decay = exp(-a / den)
            yield w, decay, decay * (comb(M, w) / den)


def phase(n, p, F):
    d = isqrt(isqrt(n**3 - 1))
    M = n - p - 4
    N = M - d + 1
    rho = N / d * fsum(row[2] for row in profile(M, M))
    lo, hi = 0., 32.
    assert 0 < rho < 0.5
    for _ in range(60):
        t = (lo + hi) / 2
        if erfc(t / sqrt(2)) / 2 > rho:
            lo = t
        else:
            hi = t
    k = F - M - d + 1
    z = (2*k - N) / sqrt(N)
    return t * (z + t), z, rho, M, d, N, k


def locate(p, F, target):
    lo, hi = 2*F//3 - isqrt(isqrt(F**3)), 2*F//3
    assert phase(lo, p, F)[0] > target > phase(hi, p, F)[0]
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if phase(mid, p, F)[0] > target:
            lo = mid
        else:
            hi = mid
    assert phase(lo, p, F)[0] >= target >= phase(hi, p, F)[0]
    return min((lo, hi), key=lambda n: abs(phase(n, p, F)[0] - target))


def weights(N, end, w=0):
    # Relative to the first coefficient. Hoeffding bounds omitted mass by 2 exp(-128).
    L, R = N//2 - isqrt(64*N), (N+1)//2 + isqrt(64*N)
    u = 1.
    if w:
        mu = comb(N-L, w) / (1 << (w*(w-1)//2))
    for c in range(L, min(end, R) + 1):
        if w:
            yield u * -expm1(-mu)
            mu *= (N-c-w) / (N-c)
        else:
            yield u
        u *= (N-c) / (c+1)


def check(p, F, prev, target):
    n = locate(p, F, target)
    assert ceil(log(n * sqrt(5), (1+sqrt(5))/2)) == p
    s, z, rho, M, d, N, k = phase(n, p, F)
    assert 0 < k < N//2 and M//2 - isqrt(64*M) >= 2
    assert prev + 2 + 2*(n**9).bit_length() < M+3  # q = p-1 impossible
    tail = fsum(weights(N, k)) / fsum(weights(N, N))
    normal = erfc(-z / sqrt(2)) / 2
    chi = d / N * rho
    T = fsum(decay * fsum(weights(M, min(52*M//100, F+2+w-M), w))
             for w, decay, bound in profile(M, n)
             if bound > 1e-18 * chi) / fsum(weights(M, M))
    ratio = d / N * tail / T
    print(f'{p} {n:11d} {target:2d} {s:9.5f} {tail/normal:10.7f}'
          f' {T/chi:10.7f} {ratio:10.7f} {ratio/(1+ratio):10.7f}')
    assert abs(s-target) < .05 and abs(tail/normal - 1) < .03
    assert abs(T/chi - 1) < .01 and abs(log(ratio)-target) < .1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    for N in (500, 501):
        assert abs(fsum(weights(N, 193)) / fsum(weights(N, N))
                   - sum(comb(N, i) for i in range(194)) / 2**N) < 1e-19
        exact = fsum(comb(N, i) * -expm1(-comb(N-i, 12) / 2**66)
                     for i in range(2, 254)) / 2**N
        assert abs(fsum(weights(N, 253, 12)) / fsum(weights(N, N)) / exact - 1) < 1e-13
    print('p           n  s       s_n   tail/Phi      T/chi      ratio      share')
    F, G = 0, 1
    for p in range(51):
        if p in (28, 36, 44, 50):
            for target in (-1, 0, 1):
                check(p, F, G-F, target)
        F, G = G, F+G
