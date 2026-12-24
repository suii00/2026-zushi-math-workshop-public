"""Rational checks for the short-history estimate and the construction at 60."""
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "research-round-16/graphs"))
from gossip_bounds import check_schedule, greedy_counts
from quarter_gossip import schedule


def histories(n, calls):
    # Record precisely the calls at which the current vertex has a choice.
    rows = [{v: ()} for v in range(n)]
    for index, (a, b) in enumerate(calls):
        assert not rows[a].keys() & rows[b].keys()
        both = {source: trace + (index,) for source, trace in (rows[a] | rows[b]).items()}
        rows[a] = rows[b] = both
    return {(s, t): trace for t, row in enumerate(rows) for s, trace in row.items()}


def verify(m):
    k = 2*m
    r = 2**(m-1)
    N = 4*r*r
    n = N-r
    dyadic = F(n*(k-2), 2) + F(n*n, N)
    upper = k*n//2-r-1
    assert dyadic == upper+1+F(1, 4)
    assert 2*r+2+F((r+1)**2, (r-1)**2) <= 2*r+5 < 4*r-1
    for h in range(2, k+1):
        assert 2**h-1 <= 3*(1+(h-2)*2**(h-1))
    for j in range(1, 101):
        deficit = 1-F(j+2, 2**(j+1))
        assert 1-F(1, 2**j) <= 2*deficit
        assert F(j, 2**(j+1)) <= deficit
    if m <= 5:
        floor = (n**n).bit_length()-1
        print("n", n, "MMP floor", floor//2, "dyadic", dyadic, "upper", upper)
    if n == 60:
        assert 2**354 <= n**n < 2**356
        assert [sum(greedy_counts(n, e)) for e in (176, 177)] == [3584, 3648]
        print("greedy totals at 176,177 calls: 3584,3648; capacity 3600")


def replay():
    n, k = 60, 6
    calls, missing = schedule(4, 7)
    traces = histories(n, calls)
    assert len(calls) == 174 and len(traces) == n*n-missing == check_schedule(range(n), calls)
    reverse = histories(n, list(reversed(calls)))
    assert all(reverse[t, s] == tuple(len(calls)-1-i for i in reversed(path))
               for (s, t), path in traces.items())
    for v in range(n):
        assert sum(F(1, 2**len(path)) for (s, _), path in traces.items() if s == v) == 1
    D = sum(1+(k-2-len(path))*F(2**(k-1), 2**len(path)) for path in traces.values())
    assert D+missing == 64*(F(705, 4)-len(calls))
    print("60 vertices, 174 edges verified in both orders, reachable pairs", len(traces),
          "missing", missing, "deficit", D)


if __name__ == "__main__":
    for m in range(3, 31):
        verify(m)
    replay()
