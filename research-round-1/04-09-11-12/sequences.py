"""Reproduce dyadic coverage minima for S(0,4) and first-hit certificates for Van Eck."""
from array import array
from decimal import Decimal, localcontext
from fractions import Fraction


def stanley(bound=8192):
    terms = [0, 4]
    multiplicities = array("I", [0]) * 9
    multiplicities[8] = 1
    # At the current threshold x count pairs whose image is strictly below x.
    x, covered = 5, 0
    windows = {}
    published = {512:(21621,48181,61529), 1024:(67500,233892,223411),
                 2048:(288460,560386,1249333), 4096:(893050,3148554,4349055)}
    with localcontext() as ctx:
        ctx.prec = 50
        for k in range(2, bound+1):
            while x < len(multiplicities) and multiplicities[x]:
                covered += multiplicities[x]
                x += 1
            blocked = x-k-3
            outside = k*(k-1)//2-covered
            duplicate = covered-blocked
            if k in published:
                assert (x, outside, duplicate) == published[k]
            if k >= 16 and blocked:
                mu = Fraction(covered, blocked)
                ratio = Decimal(mu.numerator) / mu.denominator / Decimal(k).ln()
                group = k.bit_length()-1
                if group not in windows or ratio < windows[group][0]:
                    windows[group] = ratio, k, x, mu, outside
            if k == bound:
                break
            if 2*x >= len(multiplicities):
                multiplicities.extend(array("I", [0]) * (2*x+1-len(multiplicities)))
            for a in terms:
                multiplicities[2*x-a] += 1
            terms.append(x)
            x += 1  # No pair maps to the newly accepted term.
    check = [0,4]
    accepted = set(check)
    while len(check) < 256:
        z = check[-1] + 1
        while any(2*y-z in accepted for y in check):
            z += 1
        check.append(z)
        accepted.add(z)
    assert check == terms[:256]
    print("11: k interval, minimizing k, next term, mu (exact), mu/log k, outside pairs")
    for power, (ratio, k, x, mu, outside) in sorted(windows.items()):
        print(f"[{2**power},{min(bound,2**(power+1)-1)}] {k} {x} {mu} {ratio:.10f} {outside}")
    print("Open: prove a positive uniform lower bound for mu/log k, or obtain the conjectured"
          " growth bound by another argument. The last one-point interval is a checkpoint.")


def van_eck(length=20_000_000):
    checkpoints = {10**i for i in range(3,8)}
    last = array("I", [0]) * (length+1)  # stored position i+1; 0 means unseen
    missing = value = zero_count = gap2 = 0
    last_zero = -1
    watched, witnesses = {}, {}
    prefix = []
    for i in range(length):
        if i < 1000:
            prefix.append(value)
        prior = last[value]
        last[value] = i+1
        if value == missing:
            while last[missing]:
                missing += 1
        if value == 0:
            if last_zero >= 0 and i-last_zero == 2:
                gap2 += 1
            zero_count += 1
            last_zero = i
        if i+1 in checkpoints:
            watched.setdefault(missing, i+1)
        if i+1 == 10_000_000:
            assert (missing, zero_count, gap2) == (53791, 1250523, 3)
        following = i+1-prior if prior else 0
        if i+1 < length and following in watched and following not in witnesses:
            assert last[following] == 0 and prior and following == i-(prior-1)
            witnesses[following] = (i+1, value, prior-1, i)
        value = following
    slow = [0]
    for i in range(len(prefix)-1):
        previous = next((j for j in range(i-1,-1,-1) if slow[j]==slow[i]), None)
        slow.append(0 if previous is None else i-previous)
    assert slow == prefix
    print("12: prefix length, smallest missing, first hit, predecessor value, consecutive positions (zero-based)")
    for k, n in watched.items():
        print(n, k, *(witnesses.get(k, ("unseen through final index", length-1))))
    print("final length, smallest missing, zeros, gap-2:", length, missing, zero_count, gap2)
    print("Open: force a pair of consecutive occurrences separated by each prescribed positive k."
          " Five first-hit witnesses give finite examples only; OEIS A181391 already reports 10^12 terms.")


if __name__ == "__main__":
    stanley()
    van_eck()
