"""Integer price shifts and a numerical illustration of two growth curves."""
from math import log, log2, sqrt


def integer_prices():
    fib = [0, 1]
    for _ in range(250):
        fib.append(sum(fib[-2:]))
    count = 0
    for u in range(-6, 7):
        for v in range(-6, 7):
            s, p = u, v
            for j in range(3, 251):
                threshold = u*fib[j]+v*fib[j+1]
                for eps in (0, 1):
                    assert 3*(p+1-eps)+2*(s+eps) == threshold+3-eps
                    count += 1
                s, p = p, s+p
    print("integer thresholds", count)


PHI = (1+sqrt(5))/2


def growth(d, t):
    q = min(0.5, PHI**t-1)
    return 2**(d+1+log(sqrt(5), PHI)+t)*(1-q)**2/q


def compare():
    print("shift, min and max ratio on grid")
    for shift in (6, 11, 2-log(2, PHI), 4-log(3, PHI)):
        values = []
        for i in range(16384):
            t = (i+0.5)/16384
            ratio = growth(3+shift, (t-shift)%1)/growth(3, t)
            values.append(ratio)
        if shift in (6, 11):
            assert all(abs(log2(z)-shift) < 1e-12 for z in values)
        else:
            assert min(values) < 0.01 and max(values) > 100
        print(f"{shift:.7f} {min(values):.7f} {max(values):.7f}")


if __name__ == "__main__":
    integer_prices()
    compare()
