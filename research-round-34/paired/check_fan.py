"""Group any number of E and D children at each of up to four exits."""

from functools import cache
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_sync import FLAGS, bits, boards, forward

GROUP = ("D", "U", "UC", "UD", "UL", "DC", "DD", "UCU")
CHILD = ("D", "U", "DC", "DD", "DL", "DU", "UC", "UD", "UL", "DLC",
         "UCC", "UCD", "UCL", "UCU", "UCUC", "DUC", "DDD", "DLL", "DLD")
MISSING = -1000000
TESTS = {
    2: "01 04 10 12 21 27 40 44 46".split(),
    3: ("271 241 412 124 001 106 000 121 712 411 444 247 012 277 044 011 200 "
        "160 614 036 640").split(),
    4: ("2211 1122 2100 1012 0201 1126 4041 1412 0111 4210 0040 1261 2001 "
        "0421 1164 1010 2411 6014 6100 2141 0001 4400 0210 2777 2213 6120 "
        "0120 3272 7271 1734 2717 4604 0023 0440 4644 7127 4102 1207 1406 "
        "1772 3164 4241 1006 4330 1301 1322 0344 2321 7042 7013 3307 2344 "
        "3447").split(),
}


def local(directory):
    lines = []
    for n in (2, 3, 4):
        tests = TESTS[n]
        assert all(len(w) == n and set(w) <= set("01234567") for w in tests)
        lines.append(" ".join([str(len(tests)), *tests]))
    for g in boards(7):
        lines.append(" ".join(str(g[v]) for v in bits(127)))
    assert len(lines) == 4109 + 3
    exe = directory / "local"
    run(["c++", *FLAGS, Path(__file__).with_suffix(".cpp"), "-o", exe], check=True)
    run([exe], input="\n".join(lines) + "\n", text=True, check=True)


def minimal(rows):
    def below(a, b):
        return all(x <= y for x, y in zip(a, b, strict=True))

    rows = set(rows)
    short = sorted(a for a in rows if not any(b != a and below(b, a) for b in rows))
    assert short and all(any(below(a, b) for a in short) for b in rows)
    return short


def children(directory, name, code, types):
    at = "while (step(g)) ++g;"
    assert code.count(at) == 1
    block = r"""
    assert(W==20 && words[0]=="" && missing==-1000000);
    cout<<"child";
    for(int j=1;j<W;++j)cout<<' '<<words[j];
    cout<<'\n';
    for(int c : {TYPES}) for(const auto& a:single[c].members) {
        cout<<"row";
        for(int j=1;j<W;++j)cout<<' '<<a.t[j];
        cout<<'\n';
    }
""".replace("TYPES", types)
    driver = directory / (name + ".cpp")
    driver.write_text(code.replace(at, at + block), encoding="utf-8")
    exe = driver.with_suffix("")
    run(["c++", *FLAGS, driver, "-o", exe], check=True)
    output = run([exe], text=True, check=True, capture_output=True).stdout
    rows = []
    assert output.count("child ") == 1
    for line in output.splitlines():
        if line.startswith("child "):
            assert tuple(line.split()[1:]) == CHILD
        elif line.startswith("row "):
            row = tuple(map(int, line.split()[1:]))
            assert len(row) == len(CHILD)
            assert all(x == MISSING or -8 <= x <= 4 for x in row)
            rows.append(row)
        else:
            print(line)
    small = minimal(rows)
    print(name, "rows, minimal", len(rows), len(small), flush=True)
    return small


def expand(w):
    # The root of this one child is initially occupied. The letter C
    # is the only one with an empty root before or a full root after.
    options = {w}
    for i in range(len(w) + 1):
        pair = "DC" if i == 0 or w[i - 1] == "C" else "CD"
        options.add(w[:i] + pair + w[i:])
        if i < len(w):
            pair = "CD" if w[i] == "C" else "DC"
            options.add(w[:i] + pair + w[i:])
    return options


@cache
def interleave(a, b):
    if not a or not b:
        return {a + b}
    out = {a[0] + w for w in interleave(a[1:], b)}
    out.update(b[0] + w for w in interleave(a, b[1:]))
    if a[0] + b[0] in ("DC", "CD"):
        out.update("L" + w for w in interleave(a[1:], b[1:]))
    return out


@cache
def simplify(w):
    # The group acts on the port by U -> C, L -> D, D -> L, C -> U.
    out = {w}
    for i in range(len(w) - 1):
        pair = w[i:i + 2]
        if pair not in ("UL", "LU"):
            continue
        after_left = i > 0 and (w[i - 1] == "U") == (pair == "LU")
        before_right = i + 2 < len(w) and (w[i + 2] == "U") == (pair == "UL")
        if after_left or before_right:
            out.update(simplify(w[:i] + w[i + 2:]))
    return out


def rules():
    choices = {word: set() for word in GROUP}
    for i, a in enumerate(GROUP):
        for j, b in enumerate(CHILD):
            for enlarged in expand(b):
                for merged in interleave(a, enlarged):
                    for word in simplify(merged):
                        if word in choices:
                            choices[word].add((i, j))
    return tuple(choices[w] for w in GROUP)


def groups(base):
    options = rules()
    print("rules", *(len(r) for r in options))

    def add(a, b):
        # A missing operand cannot survive truncation below -8.
        def best(pairs):
            z = max(a[i] + b[j] for i, j in pairs)
            return MISSING if z < -8 else min(4, z)

        return tuple(best(pairs) for pairs in options)

    rows = minimal(tuple(a[CHILD.index(w)] for w in GROUP) for a in base)
    while True:
        joined = {add(a, b) for a in rows for b in base}
        result = minimal(set(rows) | joined)
        print("groups, products, minimal", len(rows), len(rows) * len(base), len(result))
        if rows == result:
            return rows
        rows = result


def cover(rows):
    for k in (2, 3, 4):
        tests = [tuple(map(int, w)) for w in TESTS[k]]
        count = 0
        for choice in product(rows, repeat=k):
            assert any(sum(a[i] for a, i in zip(choice, w, strict=True)) >= 0
                       for w in tests)
            count += 1
        print("ports, products", k, count, flush=True)


def main():
    assert __debug__
    with TemporaryDirectory() as temp:
        directory = Path(temp)
        local(directory)
        cover(groups(children(directory, "forward", forward(), "E,D")))


if __name__ == "__main__":
    main()
