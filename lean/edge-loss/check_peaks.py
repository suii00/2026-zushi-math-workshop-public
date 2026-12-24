"""Compare consecutive contributions to Peaks.md using integer arithmetic."""
from math import comb, log2
from check_multiplicity import fib, verify


def test(m, c, w, a):
    def numerator(u, v):
        return comb(m, u)*comb(u, a)*comb(m-u, v-a)
    left = numerator(c+1, w+1)
    right = numerator(c, w)
    free = m-c-w+a
    assert left*(c+1-a)*(w+1-a) == right*free*(free-1)
    return left, right << w


def compare(j, r):
    size = fib(j)
    x = log2(size)
    y = log2(x)
    w = int(2*x-y)
    c = int((1+y**(-.5))*max(y, r))+1
    m = size + 2 + w - c
    assert m+c+1 == fib(j)+3+w
    assert m+c == fib(j)+2+w
    assert comb(m, c)*comb(m, w) > (m**3 << comb(w, 2))
    # Find the mode of the first-moment bound on the saturation line.
    def weight(v):
        k = c+v-w
        return comb(m, k)*comb(m, v) if k >= 2 else 0
    mode = w
    while weight(mode-1) << (mode-1) > weight(mode):
        mode -= 1
    while weight(mode+1) > weight(mode) << mode:
        mode += 1
    assert c+mode-w >= r
    return c+mode-w


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    count = 0
    for m in range(10, 26):
        for w in range(1, m//2):
            for c in range(2, m//2+1):
                for a in range(min(c, w)+1):
                    test(m, c, w, a)
                    count += 1
    print("consecutive weights:", count)
    for j, w in [(84, 105), (112, 143), (220, 291)]:
        m = fib(j)+w
        num, den = test(m, 2, w, 0)
        assert num > den
        print("rejected fixed size:", j, w, round(num/den, 5))
    for j in (84, 220, 512, 1024):
        print("peak attachment sizes:", j, [compare(j, r) for r in (3, 10, 32)])
    for r in (3, 4, 10, 32):
        assert verify(14, r, 0) == r
    print("jump certificates:", 4)
