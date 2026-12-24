from fractions import Fraction
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2] / 'research-round-16/graphs'))
from audit_size_flow import audit
from size_flow import profiles
from gossip_bounds import check_schedule, greedy_counts


def main():
    for k in range(5,16):
        N = 2**k
        n = N-2
        U = Fraction(n*(k-2),2) + Fraction(n*n,N)
        bound = k*N//2-k-3
        assert int(U) == bound+1 and N*(U-int(U)) == 4
        assert min(Fraction(n,5),(2**(k//2)-2)*(2**(k-k//2)-2)) > 4
        assert 2**(2*(bound+1)) <= n**n
        if k in (5,6):
            assert n**n < 2**(2*(bound+2))
            print(n,'published integer upper',bound+1,'improved upper',bound)
    profiles30, stats = profiles(30,73,all_profiles=True)
    rows = {tuple((i,state[i-1]) for i in range(30,0,-1) if state[i-1]) for state in profiles30}
    assert rows == set(audit(30,73)) == {((30,28),(28,2)),((30,26),(29,4))}
    print('30 vertices at 73 calls: two independent scalar recurrences',sorted(rows),'counts',stats)
    for n, upper in ((30,73),(62,184)):
        reach = [sum(greedy_counts(n,e)) for e in (upper,upper+1)]
        assert reach[0] <= n*n < reach[1]
        print('MMP greedy minimum at', n, 'vertices and', upper, 'or', upper+1, 'calls:', reach, 'capacity', n*n)
    calls = [(v,v^(1<<j)) for j in range(5) for v in range(30) if v < (v^(1<<j)) < 30]
    assert len(calls) == 71
    print('30 vertices, 71 edges, all reachable ordered pairs unique:',check_schedule(range(30),calls))


if __name__=='__main__':
    main()
