"""Lower bound on the number of distinct binary abelian squares in seven runs.

With ordinary integers these functions count explicit families. With symbolic
integers the same functions emit quantifier-free Presburger arithmetic.
"""
from itertools import product
from pathlib import Path
import argparse
import sys


def choose(condition, yes, no):
    if isinstance(condition, bool):
        return yes if condition else no
    import z3
    return z3.If(condition, yes, no)


def low(a, b):
    return choose(a <= b, a, b)


def high(a, b):
    return choose(a >= b, a, b)


def conj(*args):
    if all(isinstance(x, bool) for x in args):
        return all(args)
    import z3
    return z3.And(*args)


def half(n):
    return n//2 if isinstance(n, int) else n/2


def quarter(n):
    return n//4 if isinstance(n, int) else n/4


def largest(seq):
    v = seq[0]
    for x in seq[1:]:
        v = high(v, x)
    return v


def diagonal(a, e, k):
    """Number of positive endpoint lengths u<=a, v<=e with v-u=k."""
    return high(0, low(a,e-k)-high(0,-k))


def count_parity(lo, hi, value):
    residue = value % 2
    return high(0, half(hi-residue) - half(lo-1-residue))


def short_window(ns):
    a, e = ns[0], ns[-1]
    if len(ns) == 3:
        b = ns[1]
        return choose(b%2==0, low(a,e), 0)
    if len(ns) == 4:
        b, c = ns[1:-1]
        x = choose(b<=e, half(low(a,c)+c%2), 0)
        y = choose(c<=a, half(low(b,e)+b%2), 0)
        return x + y - choose(conj(b<=e,c<=a), 1, 0)
    b, c, d = ns[1:-1]
    balanced = sum(choose(conj(abs(k)<=c,(c+k)%2==0), diagonal(a,e,k), 0)
                   for k in range(-2,3))
    unbalanced = choose(b>d, high(0,low(e,a-c)), high(0,low(a,e-c)))
    return choose(b==d, balanced, choose((b+d)%2==0, unbalanced, 0))


def short_count(ns, sizes=(3,4,5)):
    total = sum(half(largest(ns[j::2])) for j in (0,1))
    for size in sizes:
        for start_color in (0,1):
            windows = [ns[j:j+size] for j in range(start_color,8-size,2)]
            counts = [short_window(w) for w in windows]
            for i, window in enumerate(windows):
                # Among identical interior length tuples take a single maximum.
                keep = []
                for j, other in enumerate(windows):
                    if i == j:
                        continue
                    eq = conj(*(x==y for x,y in zip(window[1:-1],other[1:-1])))
                    keep.append(choose(eq, counts[i]>counts[j] if j<i else counts[i]>=counts[j], True))
                total += choose(conj(*keep), counts[i], 0)
    return total


def middle_count(ns):
    """Six- and seven-run squares, partitioned by the run containing the cut."""
    a, e = ns[0], ns[-1]
    total = 0
    for m, c in enumerate(ns[1:-1], 1):
        p = m % 2
        def weight(indices, color):
            return sum(ns[i] for i in indices if i%2==color)
        left, right = range(1,m), range(m+1,len(ns)-1)
        d = weight(right,1-p) - weight(left,1-p)
        B = weight(right,p) - weight(left,p) + c
        if len(ns)%2 == 0:
            if p == 0:
                count = choose(conj(-d>=1,-d<=e),
                               count_parity(high(1,B-2*c+1),low(a,B),B), 0)
            else:
                count = choose(conj(d>=1,d<=a),
                               count_parity(high(1,-B),low(e,2*c-1-B),B), 0)
        elif p == 1:
            count = choose(conj(B>=0,B<2*c,B%2==0), diagonal(a,e,-d), 0)
        else:
            first, last = -B, 2*c-2-B
            near = low(last,high(first,B%2))
            count = choose(d==0, sum(choose(conj(first<=near+k,near+k<=last),
                                             diagonal(a,e,near+k),0)
                                     for k in (-4,-2,0,2,4)), 0)
        total += count
    return total


def bound(ns):
    return short_count(ns) + middle_count(ns[:6]) + middle_count(ns[1:]) + middle_count(ns)


def literal(ns):
    w = ''.join('ab'[i%2]*n for i,n in enumerate(ns))
    found = set()
    for i in range(len(w)):
        for h in range(1,(len(w)-i)//2+1):
            s = w[i:i+2*h]
            if s[:h].count('a') == s[h:].count('a'):
                found.add(s)
    return found


def check(values):
    squares = literal(values)
    # Also check each midpoint family's contribution separately.
    groups = {}
    for s in squares:
        nruns = 1+sum(a!=b for a,b in zip(s,s[1:]))
        key = (nruns,s[0])
        groups[key] = groups.get(key,0)+1
    for j, window in enumerate((values[:6],values[1:],values)):
        key = (len(window), 'aba'[j])
        assert middle_count(window)<=groups.get(key,0), (values,window,key)
    short = sum(count for (r,_),count in groups.items() if r<=5)
    assert short_count(values)<=short, values
    assert sum(values)//4 + 1 <= bound(values) <= len(squares), values
    return short, bound(values), len(squares)


def arithmetic(args):
    import z3
    ns = z3.Ints('a b c d e f g')
    solver = z3.SolverFor('QF_LIA')
    solver.set(timeout=args.timeout*1000)
    solver.add(*(n>=1 for n in ns), ns[0]<=ns[-1])
    val = bound(ns)
    solver.add(val<=quarter(sum(ns)))
    if args.smt2:
        Path(args.smt2).write_text("(set-logic QF_LIA)\n"+solver.to_smt2())
    print('Z3',z3.get_version_string(),flush=True)
    result = solver.check()
    print(result,flush=True)
    if result == z3.sat:
        print(solver.model())
    return 0 if result == z3.unsat else 1


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('mode',choices=['check','prove'])
    p.add_argument('--grid',type=int,default=4)
    p.add_argument('--timeout',type=int,default=1200)
    p.add_argument('--smt2')
    args = p.parse_args()
    if args.mode=='prove':
        sys.exit(arithmetic(args))
    for lengths in product(range(1,args.grid+1), repeat=7):
        check(lengths)
    print('literal words checked:',args.grid**7)
    lengths = (25,3,31,1,2,2,28)
    print(lengths,'original target',sum(lengths)//4,'strong target',sum(lengths)//4+1,
          'short / certified / actual',check(lengths))
