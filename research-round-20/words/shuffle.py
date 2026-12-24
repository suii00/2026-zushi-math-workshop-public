"""Certify a shuffle-square threshold inside the ordinary-square restriction."""
from fractions import Fraction
from itertools import product
from pathlib import Path
from runpy import run_path

previous = Path(__file__).resolve().parents[2] / 'research-round-19/words/shuffle.py'
# Recheck all graph inequalities before using the same positive vertex weights.
certificate = run_path(str(previous))
growth = certificate['growth']
ratio = certificate['ratio']
print('Round 20')

# T = 1 + 3 z T^2 + 3 z^2 T^3, H = 1 + 4 (z T^2 + z^2 T^3 + z^3 T^4)
limit = 520
t, square, cube, fourth, h = [1], [1], [1], [1], [1]
for n in range(1, limit+1):
    t.append(3*square[n-1] + (3*cube[n-2] if n >= 2 else 0))
    square.append(sum(t[i]*t[n-i] for i in range(n+1)))
    cube.append(sum(t[i]*square[n-i] for i in range(n+1)))
    fourth.append(sum(square[i]*square[n-i] for i in range(n+1)))
    h.append(4*(square[n-1] + (cube[n-2] if n >= 2 else 0)
                + (fourth[n-3] if n >= 3 else 0)))
print('H coefficients', h[:9])

# Independently enumerate all runs up to length 8, then all Dyck paths.
def avoids_abab(word):
    return all(word[i:i+2] != word[i+2:i+4] for i in range(len(word)-3))


initial, following = [1], [1]
for n in range(1,9):
    runs = [w for w in product(range(4), repeat=n) if avoids_abab(w)]
    initial.append(len(runs))
    following.append(sum(w[0] != 0 and avoids_abab((0,)+w) for w in runs))


def paths(up, down, run, weight, first):
    if not down:
        return weight
    total = 0
    if up:
        total += paths(up-1, down, run+1, weight, first)
    if down > up:
        counts = initial if first else following
        total += paths(up, down-1, 0, weight*counts[run], False)
    return total


assert all(paths(n,n,0,1,True) == h[n] for n in range(9))
print('direct enumeration through semilength 8 matches')

for beta, cap, target in [(Fraction(3717,1000), Fraction(17419942,10**7), 437),
                          (Fraction(3719,1000), Fraction(17334715,10**7), 478)]:
    z = 1/beta**2
    assert 1 + 3*z*cap**2 + 3*z*z*cap**3 <= cap
    x = z*cap
    tail = 1 + 4*(x+x**2+x**3)*cap
    ordinary = ratio*beta*(4*z)**8/(1-4*z)
    power = Fraction(1)
    for n, count in enumerate(h):
        penalty = ratio*beta*tail
        if penalty + ordinary < growth-beta:
            print('beta', float(beta), 'N', n, 'ordinary', float(ordinary),
                  'shuffle', float(penalty), 'slack', float(growth-beta-penalty-ordinary))
            assert 0 < n <= target
            break
        tail -= count*power
        power *= z
    else:
        raise AssertionError('insufficient truncation')
