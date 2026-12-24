"""Problem 09 (Round 12): Independent elementary 5-sum closed-form construction for Sun (arXiv:1309.1679v9)
Conjecture 3.9 for ALL even n >= 6: a circular permutation of {0, 1, ..., n} starting at 0 and ending at n
such that all adjacent sums are coprime to both n-1 and n+1.
NOTE (Gate 0 prior-art audit): ProofXiv (proofxiv.org) already lists 'Proof of Sun's conjecture on coprime
adjacent sums (OEIS A228886)' as verified; NO novelty is claimed here."""
import math


def build_conjecture_39_even(n):
    assert n >= 6 and n % 2 == 0
    if n == 6:
        return [0, 2, 4, 5, 1, 3, 6]
    if n == 8:
        return [0, 1, 4, 7, 3, 5, 6, 2, 8]

    def build_base(n):
        m = n // 2
        if m % 2 == 1:
            p = [0]
            x = 1
            while x <= m - 4:
                p.append(x)
                p.append(n - x)
                x += 2
            p += [m - 2, m - 1, m + 1, m + 2, m, m + 3]
            y = m - 3
            while y >= 2:
                p.append(y)
                if y > 2:
                    p.append(n + 2 - y)
                y -= 2
            p.append(n)
            return p
        else:
            p = [0]
            x = 1
            while x <= m - 3:
                p.append(x)
                p.append(n - x)
                x += 2
            p += [m, m + 2, m + 1, m - 1, m - 2]
            y = m - 4
            while y >= 2:
                p.append(n - y)
                p.append(y)
                y -= 2
            p.append(n)
            return p

    if n % 6 in (0, 2):
        return build_base(n)
    else:
        # Reflection x -> n - x and reversal maps sums {1, n-3, n, n+2, n+3} -> {2n-1, n+3, n, n-2, n-3}
        base = build_base(n)
        return [n - v for v in reversed(base)]


def main():
    checked = 0
    for n in range(6, 5002, 2):
        perm = build_conjecture_39_even(n)
        assert len(perm) == n + 1 and perm[0] == 0 and perm[-1] == n
        assert len(set(perm)) == n + 1 and min(perm) == 0 and max(perm) == n
        M = (n - 1) * (n + 1)
        sums = {perm[i] + perm[i + 1] for i in range(n)}
        assert all(math.gcd(s, M) == 1 for s in sums), f"Coprime fail at n={n}: {sums}"
        if n >= 10:
            allowed = {1, n - 3, n, n + 2, n + 3} if n % 6 in (0, 2) else {2 * n - 1, n + 3, n, n - 2, n - 3}
            assert sums <= allowed, f"Unexpected sums at n={n}: {sums} vs {allowed}"
        checked += 1
    print(f"Sun Conjecture 3.9 elementary 5-sum even-n construction verified for all {checked} even n in [6..5000]: 0 errors.")


if __name__ == "__main__":
    main()
