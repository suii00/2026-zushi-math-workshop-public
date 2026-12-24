"""At most one exterior rich crossing with no secondary three-new witness."""
from collections import Counter
from itertools import combinations, product

from audit_low_usefulness import population
from fifteen_general15 import deletions, retained_rows, roles
from fifteen_six_unselected_exteriors15 import no_hub, one_hub
from fifteen_seven_collinear15 import HardPivots


def shared_rich_line(counts):
    for dead in deletions():
        hard, rows, _ = retained_rows(dead)
        if population(hard) != 9:
            continue
        options = {i: {(mask, n) for r, mask, n in choices if r == 2 and population(mask) == 2}
                   for i, choices in roles(rows, hard)}
        for ids in combinations([i for i, row in options.items() if row], 3):
            for (a, x), (b, y), (c, z) in product(*(options[i] for i in ids)):
                if a & b or b & c or a & c:
                    continue
                counts['disjoint triples'] += 1
                assert x+y+z < 3


def main():
    counts = Counter()
    no_hub(counts)
    one_hub(HardPivots(), counts)
    shared_rich_line(counts)
    print(sorted(counts.items(), key=str))


if __name__ == '__main__':
    main()
