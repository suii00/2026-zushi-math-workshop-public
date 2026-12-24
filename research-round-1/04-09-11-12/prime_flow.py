"""Verify stored cut/flow and Hamiltonian certificates using trial division."""
from collections import Counter
import gzip
from math import isqrt
from pathlib import Path
import sys


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % k for k in range(3, isqrt(n)+1, 2))


def check_cut(line):
    left, right = line.split('|')
    _, size, claimed, *vertices = left.split()
    n, flow = int(size), int(claimed)
    source_side = {int(v) for v in vertices}
    assert n == 13 and 0 in source_side and n+1 not in source_side
    endpoints = list(map(int, right.split()))
    edges = list(zip(endpoints[::2], endpoints[1::2]))
    assert len(endpoints) == 2*flow and len(set(edges)) == flow
    counts = Counter(v for edge in edges for v in edge)
    for o,e in edges:
        assert 1 <= o <= n and 1 <= e <= n and o%2 and not e%2 and is_prime(o*e-1)
    assert all(counts[v] <= (1 if v in (1,3) else 2) for v in range(1,n+1))
    cut_capacity = 0
    for o in range(1,n+1,2):
        if o not in source_side:
            cut_capacity += 1 if o in (1,3) else 2
        else:
            cut_capacity += sum(is_prime(o*e-1) for e in range(2,n,2) if e not in source_side)
    cut_capacity += sum(2 for e in range(2,n,2) if e in source_side)
    assert flow == cut_capacity == 11
    return flow


def main():
    file = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_suffix('.txt.gz')
    opener = gzip.open if file.suffix=='.gz' else open
    seen, num_edges, max_switches, switches_total = set(), 0, 0, 0
    with opener(file, 'rt') as f:
        assert check_cut(next(f)) == 11
        for line in f:
            kind, size, value, switch_count, *vertices = line.split()
            n, flow, switches = int(size), int(value), int(switch_count)
            circle = list(map(int, vertices))
            assert kind=='circle' and n%2 and n not in seen and switches>=0
            assert len(circle)==n and set(circle)==set(range(1,n+1))
            pairs = list(zip(circle,circle[1:]+circle[:1]))
            assert all(is_prime(a*b-1) for a,b in pairs)
            exceptional = [{a,b} for a,b in pairs if a%2==b%2]
            assert exceptional==[{1,3}] and flow==n-1
            seen.add(n)
            num_edges += n
            switches_total += switches
            max_switches = max(max_switches,switches)
    assert seen==set(range(503,1002,2))
    print(f'n=13: flow=min-cut=11, required 12')
    print(f'{len(seen)} Hamiltonian circles, n=503,505,...,1001; {num_edges} edges trial-divided')
    print(f'construction switches: total {switches_total}, maximum {max_switches}')


if __name__=='__main__':
    main()
