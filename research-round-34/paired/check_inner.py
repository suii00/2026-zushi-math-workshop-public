"""Seven vertices, four contacts, and an edge allowed inside the port tree."""

from collections import Counter
from itertools import combinations
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "root"))
from check_mark_seven import ALL, P, connected
from check_seven import bits, perfect, play_from, six, subsets
from check_two_contacts import minimal, source as two


def options(g, u, v, contacts):
    """Legal parent vertices of v, and whether v can be a leaf."""
    rest = u ^ v
    parents, leaf = 0, True
    while rest:
        component = rest & -rest
        while True:
            before = component
            for x in bits(before):
                component |= g[x] & rest
            if component == before:
                break
        if component & P:
            parents = component & g[v]
        else:
            leaf = False
            if not component & g[v] & contacts:
                return 0, False
        rest ^= component
    return parents, leaf


def classify(g):
    play = play_from(g)
    result = {}
    for u in range(P + 1, ALL):  # Include the entry, leave one peg untouched.
        if u.bit_count() < 4 or not connected(g, u):
            continue
        bad = [x for x in subsets(u) if play(ALL ^ x) < 2]
        for others in combinations(bits(u ^ P), 3):
            c = P | sum(others)
            if result.get(c) == "leaf":
                continue
            for v in bits(u ^ P):
                parents, leaf = options(g, u, v, c)
                if any(not any(x & w and not x & v for x in bad)
                       for w in bits(parents)):
                    result[c] = "leaf" if leaf else "inner"
                    if leaf:
                        break
    play.cache_clear()
    assert len(result) == 20
    return Counter(result.values())


def check_seven():
    boards = 0
    counts = Counter()
    for g in six():
        for links in range(P):
            h = {v: m | (P if links & v else 0) for v, m in g.items()}
            h[P] = links
            if not all(perfect(h, ALL ^ v) for v in h):
                continue
            if all(m.bit_count() == 6 for m in h.values()):
                continue
            boards += 1
            counts.update(classify(h))
    print("boards, leaf, inner", boards, counts["leaf"], counts["inner"], flush=True)
    assert (boards, counts["leaf"], counts["inner"]) == (4109, 82150, 30)


def source():
    code = two(minimal())

    def edit(old, new):
        nonlocal code
        if code.count(old) != 1:
            raise ValueError("Unexpected source near " + old)
        code = code.replace(old, new)

    # A child of the marked vertex may be an internal point if it has
    # an outgoing child E or D. An unconstrained prefix may precede the mark.
    edit("X,MARK,NA", "X,MARK,PORT,NA")
    edit("{O,MARK,O}", "{O,MARK,O},{O,MARK,MARK},{O,E,PORT},{O,D,PORT}")
    edit("{E,D}) attach(END", "{E,D,PORT}) attach(END")
    edit('O X MARK"', 'O X MARK PORT"')
    edit("O,X,MARK}) assert", "O,X,MARK,PORT}) assert")
    return code


def main():
    assert __debug__
    check_seven()
    with TemporaryDirectory() as name:
        driver = Path(name) / "inner.cpp"
        driver.write_text(source(), encoding="utf-8")
        exe = driver.with_suffix("")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, driver, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
