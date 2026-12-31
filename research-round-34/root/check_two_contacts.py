"""Two contacts of an unmatched component on five vertices."""

from functools import cache
from itertools import combinations
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_five import source as five
from check_seven import bits, perfect, play_from

TOP = ("D", "U", "UC")
LOW = ("", "D", "U", "DC", "UC")
P, V = 1, 2
FREE = 31 ^ V


def boards():
    edges = tuple(combinations(bits(31), 2))
    for n in range((1 << len(edges))-1):
        g = dict.fromkeys(bits(31), 0)
        for i, (v, w) in enumerate(edges):
            if n >> i & 1:
                g[v] |= w
                g[w] |= v
        if all(perfect(g, 31 ^ w) for w in g):
            yield g


def profile(g):
    play = play_from(g)

    # V is handled by a separate two-condition table with its own children.
    # s records just the other four vertices, including P.
    def moves(s, p, a):
        if a == "C":
            if not s & p:
                yield s | p
        elif s & p:
            if a == "D":
                yield s ^ p
            else:
                assert a in "UL"
                for q in bits(g[p] & FREE & (s if a == "U" else ~s)):
                    yield s ^ p ^ q

    @cache
    def score(s, w, h, last):
        if not (w or h):
            end = s | last
            return play(end) if end != 31 else 0
        ans = 0
        for b in bits(s):
            for t in moves(s, b, "U"):
                for c in bits(g[b] & FREE & ~s):
                    ans = max(ans, score(t | c, w, h, last))
        if w:
            for t in moves(s, P, w[0]):
                ans = max(ans, score(t, w[1:], h, last))
        if h:
            # Crossing an edge to V, then jumps over V, then moves
            # at the global root P using V as its neighbour.
            dual = dict(D="L", U="C", L="D", C="U")
            for b in bits(g[V]):
                for t in moves(s, b, dual[h[0]]):
                    ans = max(ans, score(t, w, h[1:], last))
            if h[0] == "D":
                for b in bits(g[V] & s):
                    for c in bits(g[V] & ~s):
                        ans = max(ans, score(s ^ b ^ c, w, h[1:], last))
            if s & P and g[V] & P and w[:1]+h[:1] in ("UD", "LC"):
                ans = max(ans, score(s ^ P, w[1:], h[1:], last))
        return ans

    data = tuple(score(FREE, w, h, last) for w in TOP for last in (V, 0) for h in LOW)
    play.cache_clear()
    score.cache_clear()
    return data


def minimal():
    all_cases = [profile(g) for g in boards()]
    assert len(all_cases) == 232

    def weaker(a, b):
        return all(x <= y for x, y in zip(a, b, strict=True))

    return sorted(a for a in set(all_cases) if not any(
        b != a and weaker(b, a) for b in all_cases))


def source(profiles):
    text = five()
    head = """constexpr int lower_ports[10]={0,1,2,3,7,W,W+1,W+2,W+3,W+7};
constexpr int upper_ports[3]={1,2,7};
"""
    data = ",".join('"' + ''.join(map(str, a)) + '"' for a in profiles)
    head += "const vector<string> profiles={" + data + "};\n"
    block = """    for(auto &u:part[END].members)if(g<0||u.generation==g-1){
        const auto& p=u.t;
        for(const auto& costs:profiles){
            Table z;
            z.fill(missing);
            assert(costs.size()==30);
            for(int i=0;i<3;i++)for(int j=0;j<10;j++){
                int a=upper_ports[i],b=lower_ports[j],price=costs[10*i+j]-'0';
                if(price)z[a]=max(z[a],both(b<W?p.x[b]:p.y[b-W],4*price-6));
            }
            clip(z);
            put(P,z);
        }
    }
"""
    start = "bool step(int g)"
    at = "    attach(II,G,II);"
    if text.count(start) != 1 or text.count(at) != 1:
        raise ValueError("unexpected source for five vertices")
    return text.replace(start, head + start).replace(at, block + at)


def main():
    assert __debug__
    profiles = minimal()
    print("profiles", 232, len(profiles), flush=True)
    with TemporaryDirectory() as name:
        driver = Path(name) / "two.cpp"
        driver.write_text(source(profiles), encoding="utf-8")
        exe = driver.with_suffix("")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, driver, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
