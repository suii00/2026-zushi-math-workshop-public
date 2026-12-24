"""Trace Example 1.5 until the first repetition of an ordered prime triple."""
from math import isqrt, prod


def gpf(n):
    assert n >= 2
    # Removing factors in increasing order leaves at most one larger prime.
    largest = 1
    for d in range(2, isqrt(n) + 1):
        while n % d == 0:
            n //= d
            largest = d
        if n == 1:
            break
    return max(largest, n)


def trace(seed, cap=10000):
    a, q, seen = list(seed), [], {}
    assert len(seed) == 3 and all(gpf(p) == p for p in seed)
    for n in range(cap + 1):
        state = tuple(a[n:n + 3])
        if state in seen:
            start = seen[state]
            return a, q, start, n - start
        seen[state] = n
        total = sum(state)
        nxt = gpf(total)
        a.append(nxt)
        q.append(total // nxt)
    raise RuntimeError('No repeat within the step limit')


def main():
    a, q, start, period = trace((149, 4549, 883))
    end = start + period
    assert (start, period) == (76, 212)
    assert a[start:start + 3] == a[end:end + 3] == [7, 41, 11]
    assert a[:12] == [149, 4549, 883, 5581, 3671, 2027, 11279, 5659,
                      3793, 20731, 10061, 6917]
    assert q[:12] == [1, 3, 5] * 3 + [7, 315, 1125]
    assert (a.index(max(a)), max(a)) == (9, 20731)
    # Verify factorization independently using a largest-prime-factor sieve.
    limit = max(q[i] * a[i + 3] for i in range(end))
    sieve = [0] * (limit + 1)
    for p in range(2, limit + 1):
        if sieve[p] == 0:
            for n in range(p, limit + 1, p):
                sieve[n] = p
    for i in range(end):
        total = sum(a[i:i + 3])
        assert sieve[total] == a[i + 3] and total == a[i + 3] * q[i]
    for word in (a, q):
        cycle = word[start:end]
        assert all(cycle[d:] + cycle[:d] != cycle for d in range(1, period))
        assert word[start - 1] != word[end - 1]
    print('a[0:12] =', a[:12])
    print('q[0:12] =', q[:12])
    print('n   triple                   |a[n] - 3a[n+2]|')
    for n in range(0, 13, 3):
        print(f'{n:2}  {str(tuple(a[n:n + 3])):25}{abs(a[n] - 3*a[n + 2])}')
    print('Peak a[9] =', max(a))
    print(f'First repeated state X[{end}] = X[{start}] =', tuple(a[start:start + 3]))
    print(f'a and q both have least preperiod {start} and least period {period}.')
    print(f'Checked {end} steps by trial division and sieve.')
    cycle_q = q[start:end]
    counts = (cycle_q.count(1), cycle_q.count(3), sum(x >= 5 for x in cycle_q))
    assert counts == (76, 30, 106)
    print('Cycle counts for q = 1, q = 3 and q >= 5:', counts)
    print('Cycle increment of 8*#(q=1) - #(q>=5):', 8*counts[0] - counts[2])
    weight = [a[i] + 2*a[i+1] + 3*a[i+2] for i in range(end+1)]
    for i in range(end):
        assert weight[i+1] - weight[i] == (3-q[i])*a[i+3]
    assert weight[start] == weight[end]
    entry = a[start:start+3]
    primes = set(entry)
    bounds = (prod(entry)**3,
              (prod(p-1 for p in primes) + len(primes))**3,
              prod(p*p+p+2 for p in primes))
    print('Sufficient block counts at n = 76 (product, residues, projective):', bounds)


if __name__ == '__main__':
    main()
