"""Independent threshold check for the density formula of problem 03."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "research-round-17/03-global-fibonacci"))
from verify_tiling import construct

def inverse_power(n):
    """Return a,b such that phi**(-n) = a + b*phi."""
    a, b = 1, 0
    for _ in range(n):
        a, b = b-a, a
    return a, b

def combine(parts):
    pairs = [(multiplicity, inverse_power(index)) for multiplicity, index in parts]
    return tuple(sum(count * pair[i] for count, pair in pairs) for i in range(2))

tiles, _ = construct()
fib = [0, 1]
while fib[-1] <= 235:
    fib.append(sum(fib[-2:]))
maxima = [max(v for row in tiles[t].values() for v in row if v is not None) for t in "SOE"]
assert maxima == [144, 233, 234]
failures = {}
for d in range(1, 117):
    cutoff = next(j for j in range(2, len(fib)) if fib[j] > 2*d)
    for key in tiles["E"]:
        counts = [sum(v is not None and v > 2*d for v in tiles[t][key]) for t in "SOE"]
        active = int(key != (3, 4))
        observed = combine([(sum(counts[:2]), 14), (counts[2], 15), (active, 12)])
        parts = [(active, cutoff-2)]
        if key == (4, 6):
            parts.extend((1,j+2) for j in range(3,len(fib),2) if fib[j] == 2*d)
            parts.extend((-1,j+2) for j in range(2,len(fib),2) if fib[j] == 2*d+1)
        predicted = combine(parts)
        if observed != predicted:
            failures.setdefault(d, []).append((key, counts, observed, predicted))
assert list(failures) == [1,2,3,4,5,6,10]
assert failures[10] == [((6,6),[8,16,15],(68,-42),(13,-8))]
print("nonmarker maxima S,O,E",maxima)
print("d failing in at least one row",list(failures))
print("last failure",failures[10])
