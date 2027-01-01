"""問題13。自由三角形から障壁点を経て対応三角形に入る七点を調べる。"""

from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_five_both import add_five
from check_nine_both import FLAGS
from check_seven_both import GROUP, PREV, TYPES, children, forward, groups

# 0,1,2 が自由三角形、3 が障壁点、4,5,6 が対応三角形。入口は 0。
DIGITS = (0, 1, 2, 3, 4, 7, 11)
AT_BARRIER = (0, 1, 2, 3, 4, 11)
SUFFIX = r"""
void targets() {
    goal=2;
    for (int k=0; k<=7; ++k) for (int s=0; s<=full; ++s) {
        if (popcount(unsigned(s))!=k) continue;
        win[s]=!(s&8) && popcount(unsigned(s&7))==1 && popcount(unsigned(s&112))==1;
        // After all words, ordinary jumps inside the seven vertices are still allowed.
        for (int z=s; z; z &= z-1) {
            int a=low(z);
            for (int b=g[a]&s; b; b &= b-1)
                for (int c=g[a]&~s; c; c &= c-1)
                    if (win[s^a^low(b)^low(c)]) win[s]=true;
        }
    }
}
} // namespace
int main() {
    n=7; full=127; p=1;
    for (int j=0; j<6; ++j) v[j]=2<<j;
    int digit[7];
    for (int& d : digit) assert(cin>>d && d>=0 && (d<=7 || d==11));
    for (int i=0; i<2; ++i) {
        for (int a=1; a<=full; a*=2)
            assert(cin>>g[a] && g[a]>0 && g[a]<=full && !(g[a]&a));
        for (int a=1; a<=full; a*=2)
            for (int b=g[a]; b; b &= b-1) assert(g[low(b)]&a);
        ++token;
        targets();
        for (int code=0; code<117649; ++code) {
            int w=0, rest=code;
            for (int j=0; j<6; ++j) {
                w |= digit[rest%7]<<(4*j);
                rest /= 7;
            }
            bool ok=top(w,0) && top(w,1) && top(w,2);
            cout << (ok ? '1' : '0');
        }
        cout << '\n';
    }
}
"""


def branches(directory):
    code = forward()
    assert code.count("{P,E,P}") == 1
    code = add_five(code.replace("{P,E,P}", "{P,A,P},{P,E,P}"))
    outside = groups(children(directory, "outside", code, "E,D"))
    middle = groups(children(directory, "middle", code, "E,D,P"))
    assert GROUP == ("D", "U", "UC", "UD", "UL", "DC", "DD", "UCU")
    assert len(outside) == 25 and len(middle) == 42
    assert len(TYPES) == 7 and TYPES[-1] == {11: 0}
    for row in outside:
        assert any(all(row[d] >= 2*s for d, s in role.items()) for role in TYPES[:-1])
    for row in middle:
        assert any(row[d] >= 0 for d in AT_BARRIER if d != 11)
    print("outside, barrier groups", len(outside), len(middle), flush=True)


def graph(x):
    result = [0]*7
    for a, b in ((0, 1), (1, 2), (2, 0), (x, 3), (3, 4), (4, 5), (5, 6), (6, 4)):
        result[a] |= 1 << b
        result[b] |= 1 << a
    return result


def local(directory):
    src = (PREV / "check_six.cpp").read_text(encoding="utf-8")
    assert src.count("void init(") == 1
    cpp, exe = directory / "two.cpp", directory / "two"
    cpp.write_text(src[:src.index("void init(")] + SUFFIX, encoding="utf-8")
    run(["c++", *FLAGS, str(cpp), "-o", str(exe)], check=True)
    lines = [" ".join(map(str, row)) for row in (DIGITS, graph(0), graph(1))]
    result = run([str(exe)], input="\n".join(lines)+"\n", text=True, check=True,
                 capture_output=True).stdout.splitlines()
    assert len(result) == 2 and all(len(t) == 7**6 and set(t) <= set("01") for t in result)
    return result


def verify(tables):
    positions = (0, 1, 3, 4, 5)  # 障壁点は残りの位置 2
    count = 0
    for roles in product(TYPES, repeat=5):
        codes = []
        for words in product(*roles):
            if sum(row[d] for row, d in zip(roles, words, strict=True)) < 0:
                continue
            codes.append(sum(DIGITS.index(d)*7**i
                             for i, d in zip(positions, words, strict=True)))
        for d in AT_BARRIER:
            offset = DIGITS.index(d)*7**2
            for lookup in tables:
                assert any(lookup[c+offset] == "1" for c in codes), (roles, d)
                count += 1
    assert count == 2*6*7**5
    print("word assignments, role tests, misses", 2*7**6, count, 0)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    with TemporaryDirectory() as folder:
        branches(Path(folder))
        verify(local(Path(folder)))
