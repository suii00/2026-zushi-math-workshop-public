"""Two profiles suffice at the unique port of a noncomplete five-vertex component."""

from collections import Counter
from itertools import combinations
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_mark import source as marked
from check_seven import bits, perfect, play_from


def profiles():
    # Exhaust all labelled five-vertex boards. The first bit is the entry.
    edges = tuple(combinations(bits(31), 2))
    prices = Counter()
    for mask in range((1 << len(edges))-1):  # exclude only K5
        g = dict.fromkeys(bits(31), 0)
        for i, (v, w) in enumerate(edges):
            if mask >> i & 1:
                g[v] |= w
                g[w] |= v
        if not all(perfect(g, 31 ^ v) for v in g):
            continue
        play = play_from(g)
        d = play(30)
        u = max(play(30 ^ y) for y in bits(g[1]))
        uc = max(play(31 ^ y) for y in bits(g[1]))
        assert d == 2 or (u == 2 and uc == 2)
        assert min(d, u, uc) >= 1
        prices[d, u, uc] += 1
        play.cache_clear()
    for case, count in sorted(prices.items()):
        print("D U UC", *case, count, flush=True)


def source():
    text = marked()

    def edit(old, new):
        nonlocal text
        if text.count(old) != 1:
            raise ValueError("unexpected source near " + old)
        text = text.replace(old, new)

    edit("put(O,w);", """put(O,w);
        assert(words[1]=="D" && words[2]=="U" && words[7]=="UC");
        for (int value : {-2, 2}) {
            Table prof;
            prof.fill(missing);
            prof[1]=value;
            prof[2]=prof[7]=-value;
            clip(prof);
            put(P,prof);
        }""")
    # Once the only contact is fixed, any further children use that same contact.
    edit("{G,X,G},{D,X,D}", "{P,E,P},{P,D,P},{G,P,G},{D,P,D},{G,X,G},{D,X,D}")
    edit("C,Y,X,MARK}) attach(J", "C,Y,X,MARK,P}) attach(J")
    edit("assert(single[P].members.empty());", "assert(!single[P].members.empty());")
    return text


def main():
    assert __debug__
    profiles()
    with TemporaryDirectory() as name:
        driver = Path(name) / "five.cpp"
        driver.write_text(source(), encoding="utf-8")
        exe = driver.with_suffix("")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, driver, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
