"""Close the matched three- and five-vertex branches. Run with assertions."""

from functools import cache
from pathlib import Path
import re
from subprocess import run
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-34/root"))
from check_small_box import source as previous


WORDS = (
    "", "D", "U", "DC", "DD", "DL", "DU", "UC", "UD", "UL",
    "DLC", "UCC", "UCD", "UCL", "UCU", "UCUC", "DUC", "DDD", "DLL", "DLD",
)
DUAL = dict(D="L", U="C", C="U", L="D")


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask -= b


def profiles(graph):
    # Bit 32 represents v, bits 1, 2, 4, 8, 16 are in Q, with entrance 1.
    @cache
    def use(s, x, letter):
        if letter == "C":
            return () if s & x else (s | x,)
        if not s & x:
            return ()
        if letter == "D":
            return (s ^ x,)
        assert letter in "UL"
        neighbors = graph[x] & (s if letter == "U" else ~s)
        return tuple(s ^ x ^ y for y in bits(neighbors))

    @cache
    def jumps(s):
        return tuple(t | y for x in bits(s) for t in use(s, x, "U")
                     for y in bits(graph[x] & ~s))

    @cache
    def score(s, upper, lower, port):
        best = 0
        if not upper and not lower and 0 < (s & 31) < 31:
            best = 1 if s & 32 else 2
        if upper:
            for t in use(s, 32, upper[0]):
                best = max(best, score(t, upper[1:], lower, port))
        if lower:
            for t in use(s, port, DUAL[lower[0]]):
                best = max(best, score(t, upper, lower[1:], port))
        for t in jumps(s):
            best = max(best, score(t, upper, lower, port))
        return best

    for port in bits(31):
        yield tuple(score(63, a, b, port) for a in WORDS for b in WORDS)
    score.cache_clear()
    jumps.cache_clear()
    use.cache_clear()


def common_profile():
    data = []
    for edges in (
        ((1, 2), (2, 4), (4, 8), (8, 16), (16, 1)),
        ((1, 2), (1, 4), (2, 4), (1, 8), (1, 16), (8, 16)),
        ((2, 1), (2, 4), (1, 4), (2, 8), (2, 16), (8, 16)),
    ):
        graph = dict.fromkeys(bits(63), 0)
        for x, y in edges + ((32, 1),):
            graph[x] |= y
            graph[y] |= x
        data.extend(profiles(graph))
    assert len(data) == 15
    return "".join(str(min(column)) for column in zip(*data, strict=True))


def source():
    text = previous()

    def edit(old, new):
        nonlocal text
        if text.count(old) != 1:
            raise ValueError("Unexpected source near " + old)
        text = text.replace(old, new)

    # After reserving a mixed triple, put its matched vertex above the box.
    # Score of the vertex is 4 when empty and 0 when occupied.
    edit("if (g<0 || h==g-1) put(A,z);", """if (g<0 || h==g-1) {
            put(A,z);
            Table v;
            v.fill(missing);
            v[0]=v[3]=0;
            v[1]=4;
            clip(v);
            auto q=combine(v,z);
            put(OUT,q);
            put(OB,q);
        }""")
    # A five-point component with at most one child below it.
    begin = text.index("const array<string,20> words = {")
    stop = text.index("};", begin)
    if tuple(re.findall(r'"([DUCL]*)"', text[begin:stop])) != WORDS:
        raise ValueError("Unexpected order of the upper and lower words")
    profile = common_profile()
    if len(profile) != 400 or not set(profile) <= set("012"):
        raise ValueError("Malformed profile")
    local = r'''    for(int c:array<int,5>{-1,B,Z,E,OUT}) {
        auto append=[&](const Table& t) {
            static const string weights="__WORDS__";
            Table z;
            z.fill(missing);
            for(int k=0;k<W;k++) {
                int costs[W];
                for(int j=0;j<W;j++){
                    int n=weights[W*k+j]-'0';
                    costs[j]=n?4*n-6:missing;
                    z[k]=max(z[k],both(t[j],costs[j]));
                }
                for(int j=W;j<N;j++){
                    auto [i,h]=slots[j-W];
                    int value=both(t[j],both(costs[i],costs[h]));
                    if(value!=missing) z[k]=max(z[k],ceil_half(value));
                }
            }
            clip(z);
            put(OUT,z);
            put(OB,z);
        };
        if(c==-1 && g<=1) {
            Table t;t.fill(missing);t[0]=0;append(t);
        }
        else if(c!=-1) for(const auto& [z,h]:prev[c].members)
            if(g<0 || h==g-1) append(z);
    }
'''
    end = "    return changed;\n}"
    edit(end, local.replace("__WORDS__", profile) + end)
    return text


def main():
    with TemporaryDirectory() as name:
        path = Path(name) / "attached.cpp"
        path.write_text(source(), encoding="utf-8")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        exe = path.with_suffix("")
        run(["c++", *flags, path, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
