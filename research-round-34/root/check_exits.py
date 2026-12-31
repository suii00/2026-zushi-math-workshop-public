"""Interleave the entry and two child words on the full five-vertex component."""

from functools import cache
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_seven import bits, play_from
from check_two_contacts import TOP, boards, minimal, source as two

LOWER = ("D", "U", "UC", "UD", "UL", "DC", "DD")
DUAL = dict(D="L", U="C", L="D", C="U")
ENTRY, LEFT, RIGHT, FULL = 1, 2, 4, 31


def profile(g):
    play = play_from(g)

    def moves(s, p, a):
        if a == "C":
            if not s & p:
                yield s | p
        elif s & p:
            if a == "D":
                yield s ^ p
            else:
                assert a in "UL"
                for q in bits(g[p] & (s if a == "U" else ~s)):
                    yield s ^ p ^ q

    @cache
    def best(s, top, left, right):
        if not (top or left or right):
            return play(s) if s != FULL else 0
        ans = 0
        for v in bits(s):
            for t in moves(s, v, "U"):
                for c in bits(g[v] & ~s):
                    ans = max(ans, best(t | c, top, left, right))
        if top:
            for t in moves(s, ENTRY, top[0]):
                ans = max(ans, best(t, top[1:], left, right))
        if left:
            for t in moves(s, LEFT, DUAL[left[0]]):
                ans = max(ans, best(t, top, left[1:], right))
        if right:
            for t in moves(s, RIGHT, DUAL[right[0]]):
                ans = max(ans, best(t, top, left, right[1:]))
        return ans

    data = tuple(best(FULL, top, left, right)
                 for top in TOP for left in LOWER for right in LOWER)
    best.cache_clear()
    play.cache_clear()
    return data


def profiles():
    cases = [profile(g) for g in boards()]
    assert len(cases) == 232

    def weaker(a, b):
        return all(x <= y for x, y in zip(a, b, strict=True))

    return sorted(a for a in set(cases) if not any(
        b != a and weaker(b, a) for b in cases))


def source(costs, base):
    data = ",".join('"' + ''.join(map(str, a)) + '"' for a in costs)
    head = "const vector<string> exit_profiles={" + data + "};\n"
    block = """    for(int t1:{E,D})for(int t2:{E,D})for(const auto& a:prev[t1].members)
    for(const auto& b:prev[t2].members)if(g<0||max(a.generation,b.generation)==g-1){
        constexpr int low[]={1,2,7,8,9,3,4};
        assert(words[1]=="D" && words[2]=="U" && words[7]=="UC" &&
               words[8]=="UD" && words[9]=="UL" && words[3]=="DC" && words[4]=="DD");
        constexpr int len=sizeof(low)/sizeof(int);
        int ts[len*len];
        for(int j=0;j<len;j++)for(int k=0;k<len;k++)
            ts[j*len+k]=both(a.t[low[j]],b.t[low[k]]);
        for(const auto& costs:exit_profiles){
            Table z;z.fill(missing);
            assert(costs.size()==3*len*len);
            for(int i=0;i<3;i++){
                int price=missing;
                for(int j=0;j<len*len;j++){
                    int v=costs[i*len*len+j]-'0';
                    if(v)price=max(price,both(ts[j],4*v-6));
                }
                z[upper_ports[i]]=price;
            }
            clip(z);
            put(P,z);
        }
    }
"""
    start = "bool step(int g)"
    at = "    attach(II,G,II);"
    if base.count(start) != 1 or base.count(at) != 1:
        raise ValueError("unexpected source for two contacts")
    return base.replace(start, head + start).replace(at, block + at)


def main():
    assert __debug__
    costs = profiles()
    print("profiles", len(costs), "entries", len(costs[0]), flush=True)
    with TemporaryDirectory() as name:
        file = Path(name) / "exits.cpp"
        file.write_text(source(costs, two(minimal())), encoding="utf-8")
        exe = file.with_suffix("")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, file, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
