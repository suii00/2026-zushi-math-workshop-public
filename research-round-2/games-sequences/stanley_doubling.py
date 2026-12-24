"""Pointwise dyadic changes in collision multiplicity for S(0,4)."""

from array import array
from bisect import bisect_right
from fractions import Fraction


def sample(bound):
    terms = [0, 4]
    images = array("I", [0]) * 9
    images[8] = 1
    x, covered = 5, 0
    counts = {}
    for k in range(2, bound + 1):
        while x < len(images) and images[x]:
            covered += images[x]
            x += 1
        if k >= 16:
            counts[k] = (x - k - 3, covered, k * (k - 1) // 2)
        if k == bound:
            terms.append(x)
            break
        if 2 * x >= len(images):
            images.extend(array("I", [0]) * (2 * x + 1 - len(images)))
        for old in terms:
            images[2 * x - old] += 1
        terms.append(x)
        x += 1
    return terms, counts


def count_below(terms, k, cutoff):
    # For right endpoint a_j, eligible earlier terms satisfy a_i > 2a_j-cutoff.
    return sum(j - bisect_right(terms, 2 * terms[j] - cutoff, 0, j) for j in range(k))


def main():
    terms, counts = sample(8192)
    for k in (16, 32, 140, 280, 512, 1024, 2048, 2797, 4096, 5594, 8192):
        holes, covered, total = counts[k]
        assert covered == count_below(terms, k, terms[k])
        assert holes == terms[k] - k - 3 and total == k * (k - 1) // 2

    for slot, name in ((1, "covered/holes"), (2, "all pairs/holes")):
        differences = []
        for k in range(16, 4097):
            holes, extra = counts[k][0], counts[2 * k][0]
            diff = Fraction(counts[2 * k][slot], extra) - Fraction(counts[k][slot], holes)
            differences.append((diff, k))
        negative = [(k, d) for d, k in differences if d < 0]
        print(name, "min (delta,k)", min(differences), "declines", len(negative),
              "first", negative[:1])
        for k in (16, 140, 2797):
            print("k, counts H,P,T for k and 2k", k, counts[k], counts[2 * k])
        if slot == 1:
            assert min(differences) == (Fraction(607, 9990), 16)
        else:
            assert negative[0] == (140, Fraction(-190, 13507))
    for k in (16, 140, 2797):
        # How many past pairs below the new cutoff were previously outside?
        old_late = count_below(terms, k, terms[2 * k]) - counts[k][1]
        new_pairs = counts[2 * k][1] - counts[k][1] - old_late
        print("k, previously outside now covered, contributing pairs with a new endpoint",
              k, old_late, new_pairs)


if __name__ == "__main__":
    main()
