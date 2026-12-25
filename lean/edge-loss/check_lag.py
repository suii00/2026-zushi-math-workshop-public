"""Exact shifts of the threshold sequence and a numerical sample of its oscillation."""
from math import log2, sqrt


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a+b
    return a


def mul(x, y):
    a, b = x
    c, d = y
    return (a*c+b*d, a*d+b*c+b*d)


def power(j):
    a = (1,0)
    for _ in range(abs(j)):
        a = mul(a, (0,1) if j >= 0 else (-1,1))
    return a


def exact():
    count = 0
    for arms in range(2,51):
        a, b = mul((arms-1,0), power(1-2*arms))
        assert abs(a*a+a*b-b*b) == (arms-1)**2
        for m in range(2*arms+5,2*arms+105):
            s, p = mul(power(m-3), (a,b))
            assert 3*p+2*s == (arms-1)*fib(m-2*arms+1)
            assert 2*p+s == (arms-1)*fib(m-2*arms)
            count += 1
    print("costs and norms", count)


PHI = (1+sqrt(5))/2


def f(t):
    t %= 1
    q = min(0.5, PHI**t-1)
    if q == 0:
        return -t
    return -t-q*log2(q)-(1-q)*log2(1-q)


def lag():
    print("arms, lower, upper, width")
    for arms in (3,4,5,7,10):
        d = 2*arms-4-log2(arms-1)/log2(PHI)
        lo, hi = -d-f(d), -d+f(-d)
        assert lo < hi < 0 and hi-lo < 2*f(0.5)
        print(arms,*(f"{v:.6f}" for v in (lo,hi,hi-lo)))
        for i in range(4097):
            t = i/4096
            value = -d+f(t-d)-f(t)
            assert lo-1e-10 <= value <= hi+1e-10
    print("width supremum", f"{2*f(0.5):.6f}")


if __name__ == "__main__":
    exact()
    lag()
