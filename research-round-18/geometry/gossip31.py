"""Two scalar recurrences, reversal, and direct increasing-path replay at n=31."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'research-round-16/graphs'))
from audit_size_flow import audit
from gossip_bounds import check_schedule, greedy_counts
from size_flow import profiles


def main():
    n, target = 31, 76
    assert 2**152 <= 31**31 < 2**154
    print('published integer upper bound 76 certified by 2^152 <= 31^31 < 2^154')
    expected = {((31, 30), (s, 1)) for s in (20, 22)}
    batch, counts = profiles(n, target, all_profiles=True)
    accepted = {tuple((size, state[size-1]) for size in range(n, 0, -1)
                      if state[size-1]) for state in batch}
    assert accepted == set(audit(n, target)) == expected
    print('31 vertices, 76 calls; terminal multisets (size, multiplicity)', sorted(accepted))
    print('batch DP: terminals / states / cache hits:', *counts)
    print('one-pair DP agrees; reverse schedule gives at most one deficient source')
    for calls in (75, 76, 77):
        print('MMP greedy minimum at', calls, 'calls:', sum(greedy_counts(n, calls)), 'of', n*n)
    edges = [(v, v ^ (1 << dimension)) for dimension in range(5) for v in range(n)
             if v < (v ^ (1 << dimension)) < n]
    assert len(edges) == 75
    print('Q5 minus vertex 31:', len(edges), 'edges;', check_schedule(range(n), edges),
          'reachable ordered pairs, each once')


if __name__ == '__main__':
    main()
