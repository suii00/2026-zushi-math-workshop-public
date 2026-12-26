"""Numerical evaluation of Note 25.2. These are asymptotic estimates.

Use Python 3.12, for example python3.12 -B loss_law.py 512 1024.
With no arguments compare two implementations of the sum.
"""
from collections import defaultdict
from math import comb, expm1, fsum, log2
import sys


def pairs(k):
    return k*(k-1)//2


def parameters(n):
    # phi**j / sqrt(5) = Fibonacci(j) + (-1/phi)**j / sqrt(5).
    fib = [0, 1]
    while fib[-1] < n or (fib[-1] == n and (len(fib)-1) % 2):
        fib.append(fib[-1]+fib[-2])
    return fib, len(fib)-1


def cdf(m, d):
    if d < 0:
        return 0.0
    if d >= m:
        return 1.0
    k = min(d, m-d-1)
    value = total = 1
    for i in range(k):
        value = value*(m-i)//(i+1)
        total += value
    p = total/(1 << m)
    return p if k == d else 1-p


def positive_logs(n):
    """Yield log2(T) and the data for V, summing intersections from zero."""
    fib, p = parameters(n)
    max_w = (n**10).bit_length()-1
    for j in [p-1, p]:
        M = n-j-3
        eps = j % 2
        d = fib[j]-M
        cutoff = min(13*M//25, d+2+2*max_w)
        if cutoff < 2:
            continue
        prob = cdf(M, d) if eps else 0.0
        pref = pairs(M)-pairs(n) + fsum(log2(k) for k in range(M+1, n+1))
        log_c = [0.]
        for c in range(1, cutoff+1):
            log_c.append(log_c[-1]+log2(M-c+1)-log2(c))

        for w in range(1, min(max_w, M)+1):
            if d+2+2*w < 2:
                continue
            upper = comb(M, w+1)/(1 << pairs(w+1))
            threshold = int(M >= fib[j-1]+1-eps+w)
            scale = 1 << pairs(w)
            for c in range(2, min(cutoff, d+2-eps+(1+eps)*w)+1):
                low = max(0, w+c-M)
                high = min(c, w) if eps else 0
                if low > high:
                    continue
                count = comb(c, low)*comb(M-c, w-low)
                prev = 0
                for a in range(low, high+1):
                    gap = d+3-eps+w+a-c
                    if gap >= 1 and (a > 0) == bool(eps):
                        exponent = upper + prev/scale
                        # For tiny mu, avoid underflow by evaluating log2(mu).
                        lm = log2(count)-pairs(w)
                        term = lm if lm < -52 else log2(-expm1(-count/scale))
                        z = pref+log_c[c]-1.4426950408889634*exponent+term
                        yield z, j, threshold, prob, c+1-a if gap == 1 else 0
                    prev += count
                    if a < high:
                        count = count*(c-a)*(w-a)//((a+1)*(M-c-w+a+1))


def evaluate(n, labelled=False):
    """Return log2(A/i), ED_1/A, and the predicted conditional mass function."""
    if not 64 <= n <= 4096:
        raise ValueError("This demonstration covers orders 64 through 4096")
    shift = float("-inf")
    mass = defaultdict(float)
    total = 0.
    for z, j, theta, prob, m in positive_logs(n):
        if z > shift:
            rescale = 2**(shift-z)
            total *= rescale
            for k in mass:
                mass[k] *= rescale
            shift = z
        weight = 2**(z-shift)
        if not weight:
            continue
        total += weight
        mass[1] += weight*(j+2*labelled-1+theta*(1-prob))
        mass[2] += weight*theta*prob/2
        if m:
            mass[m] += weight/m
    norm = fsum(mass.values())
    return shift+log2(total)-labelled, n*norm/total, {k: v/norm for k, v in mass.items()}


def cross_check(n, labelled):
    """Independent direct sum with decimal exponentials for small orders."""
    from decimal import Decimal as D, localcontext
    from math import factorial
    with localcontext() as ctx:
        ctx.prec = 60
        phi = (1+D(5).sqrt())/2
        p = int((D(n)*D(5).sqrt()).ln()/phi.ln())+1
        fib = [(phi**j/D(5).sqrt()).to_integral_value() for j in range(p+1)]
        coeff = defaultdict(D)
        total = D(0)
        for j in [p-1, p]:
            M = n-j-3
            e = j % 2
            P = D(sum(comb(M, i) for i in range(M+1) if i <= fib[j]-M))/2**M
            K = D(factorial(n)//factorial(M))/2**(pairs(n)-pairs(M))
            for c in range(2, 13*M//25+1):
                for w in range(1, min(M, int(10*log2(n)))+1):
                    z = D(comb(M, w+1))/2**pairs(w+1)
                    theta = int(M >= fib[j-1]+1-e+w)
                    for a in range(min(c, w)+1):
                        u = D(comb(c, a)*comb(M-c, w-a))/2**pairs(w)
                        g = fib[j]+3-e+w+a-M-c
                        if u and g >= 1 and (a > 0) == bool(e):
                            value = K*comb(M, c)*(-z).exp()*(1-(-u).exp())
                            total += value
                            coeff[1] += value*(j+2*labelled-1+theta*(1-e*P))
                            coeff[2] += value*theta*e*P/2
                            if g == 1:
                                coeff[c+1-a] += value/(c+1-a)
                        z += u
        a, ratio, law = evaluate(n, labelled)
        s = sum(coeff.values())
        assert abs(a-float(total.ln()/D(2).ln())+labelled) < 1e-9
        assert abs(ratio-float(n*s/total)) < 1e-7
        assert sum(abs(law.get(k, 0)-float(coeff[k]/s))
                   for k in set(law) | set(coeff)) < 1e-10


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    if not sys.argv[1:]:
        for n in (64, 89, 90, 144):
            for labelled in (False, True):
                cross_check(n, labelled)
        print("decimal comparisons 8")
    for n in map(int, sys.argv[1:]):
        for lab in (False, True):
            a, ratio, dist = evaluate(n, lab)
            print(f"n={n} p={parameters(n)[1]} labelled={lab} log2(A/i)={a:.6f} "
                  f"ED_1/A={ratio:.5f} Pr(1)={dist[1]:.7f} Pr(2)={dist[2]:.7f} "
                  f"Pr(>=3)={fsum(v for k,v in dist.items() if k>=3):.7f}")
