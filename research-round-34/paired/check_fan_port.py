"""Certify weight two at a matched five-vertex component, with any exits."""

from collections import Counter
from functools import cache
from itertools import product
from math import comb
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

from check_fan import CHILD, FLAGS, GROUP, MISSING, minimal, rules

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "counter"))
from check_port import source


UPPER = ("D", "U", "UC", "UCD", "UCL")
LOWER = ("D", "U", "UL", "UCU", "UD")
CLASSES = (
    (("U", "U"),),
    (("UD", "UD"),),
    (("D", "U"),),
    (("UCU", "UCU"), ("D", "UCU")),
    (("UL", "UL"), ("U", "UL")),
)


def tables(directory):
    code = source()
    at = "while (step(g)) ++g;"
    assert code.count(at) == 1
    block = r"""
    assert(W==20 && words[0]=="" && missing==-1000000);
    cout<<"words";
    for(int j=1;j<W;++j)cout<<' '<<words[j];
    cout<<"\npairs";
    for(auto [i,j]:slots)cout<<' '<<i<<' '<<j;
    cout<<'\n';
    Table target;
    target.fill(missing);
    assert(words[1]=="D" && words[2]=="U" && words[7]=="UC" &&
           words[12]=="UCD" && words[13]=="UCL");
    for(int j:{1,2,7,12,13})target[j]=2;
    clip(target);
    bool covered=false;
    for(int c:{E,Z})for(const auto& a:single[c].members){
        if(c==Z && weak(a.t,target))covered=true;
        cout<<"row";
        for(int j=1;j<N;++j)cout<<' '<<a.t[j];
        cout<<'\n';
    }
    assert(covered);
"""
    driver = directory / "children.cpp"
    driver.write_text(code.replace(at, at + block), encoding="utf-8")
    exe = driver.with_suffix("")
    run(["c++", *FLAGS, driver, "-o", exe], check=True)
    log = run([exe], capture_output=True, text=True, check=True).stdout
    data = []
    pairs = None
    for line in log.splitlines():
        if line.startswith("words "):
            assert tuple(line.split()[1:]) == CHILD
        elif line.startswith("pairs "):
            raw = tuple(int(x) - 1 for x in line.split()[1:])
            assert len(raw) == 28 and all(0 <= i < len(CHILD) for i in raw)
            pairs = tuple(zip(raw[::2], raw[1::2], strict=True))
        elif line.startswith("row "):
            row = tuple(map(int, line.split()[1:]))
            assert len(row) == len(CHILD) + 14
            assert all(x == MISSING or -16 <= x <= 8 for x in row)
            data.append(row)
        else:
            print(line)
    assert pairs and data
    base = minimal(data)
    print("rows, minimal", len(data), len(base), flush=True)
    return base, pairs


@cache
def sums(row, n, pairs):
    assert len(row) == n + len(pairs)
    out = [[x + y if MISSING not in (x, y) else MISSING for y in row[:n]]
           for x in row[:n]]
    for (i, j), x in zip(pairs, row[n:], strict=True):
        out[i][j] = out[j][i] = max(out[i][j], x)
    return out


def groups(base, pairs):
    options = rules()
    indices = [CHILD.index(w) for w in GROUP]
    short = []
    for h, (i, j) in enumerate(pairs):
        if i in indices and j in indices:
            short.append((indices.index(i), indices.index(j)))
            indices.append(len(CHILD) + h)
    short = tuple(short)
    assert len(short) == 9
    rows = minimal(tuple(a[i] for i in indices) for a in base)

    def merge(a, b):
        x = sums(a, len(GROUP), short)
        y = sums(b, len(CHILD), pairs)

        def solve(p, q):
            price = max(x[i][j] + y[u][v]
                        for i, u in options[p] for j, v in options[q])
            if price < -16:
                return MISSING
            return min((price + 1) // 2, 4) if p == q else min(price, 8)

        main = tuple(solve(i, i) for i in range(len(GROUP)))
        direct = sums(main, len(GROUP), ())
        return main + tuple(max(direct[i][j], solve(i, j)) for i, j in short)

    while True:
        new = minimal(set(rows) | {merge(a, b) for a in rows for b in base})
        print("groups, products, minimal", len(rows), len(rows) * len(base), len(new))
        if rows == new:
            break
        rows = new
    counts = Counter()
    for row in rows:
        values = sums(row, len(GROUP), short)
        for i, demands in enumerate(CLASSES):
            if all(values[GROUP.index(u)][GROUP.index(v)] >= 0 for u, v in demands):
                counts[i] += 1
                break
        else:
            raise AssertionError(row)
    print("classes", *(counts[i] for i in range(len(CLASSES))), flush=True)


def local(directory):
    exe = directory / "local"
    run(["c++", *FLAGS, Path(__file__).with_suffix(".cpp"), "-o", exe], check=True)
    log = run([exe], capture_output=True, text=True, check=True).stdout.splitlines()
    assert len(log) == 8
    assert tuple(log[0].split()) == UPPER and tuple(log[1].split()) == LOWER
    choices = []
    for demands in CLASSES:
        ordered = set(demands) | {(b, a) for a, b in demands}
        choices.append([(LOWER.index(a), LOWER.index(b)) for a, b in ordered])
    radix = len(LOWER)
    for k, line in enumerate(log[2:]):
        arity, count, *common = line.split()
        assert int(arity) == k and int(count) == 3 * comb(5, k)
        assert len(common) == len(UPPER)
        products = 0
        for valid in common:
            assert len(valid) == radix ** k and set(valid) <= {"0", "1"}

            def cover(i, x, y):
                if i == k:
                    return valid[x] == valid[y] == "1"
                return any(cover(i + 1, radix * x + a, radix * y + b)
                           for a, b in pattern[i])

            for pattern in product(choices, repeat=k):
                assert cover(0, 0, 0)
                products += 1
        print("ports, cases, products", k, count, products, flush=True)


def main():
    assert __debug__
    with TemporaryDirectory() as temp:
        directory = Path(temp)
        local(directory)
        groups(*tables(directory))


if __name__ == "__main__":
    main()
