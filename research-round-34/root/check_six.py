"""Rebuild the minimal odd cores, the six group types and the local checks."""
from functools import cache
from itertools import combinations_with_replacement, product
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "paired"))
from check_fan import GROUP, children, forward, groups

# Prefix 1 or 4 sets the required number of pegs, see Six.md for the four-peg test.
SEVEN = """
1000044 100004_ 1000117 1000447 100047_ 1001111 100134_ 10017__ 1004444 100444_
10044__ 1004___ 1111147 1111177 111117_ 1117777 111777_ 1144477 1144777 114477_
1147777 114777_ 1177777 117777_ 11777__ 1177___ 1444447 1444477 144447_ 1444777
144477_ 14447__ 1447777 144777_ 14477__ 1447___ 1477777 147777_ 14777__ 1477___
147____ 1777777 177777_ 17777__ 1777___ 177____ 17_____ 4000111 4001113 400111_
40011__ 4011114 4011134 4011137 401113_ 4011177 401117_ 4011344 40113__ 4011___
401____ 4111111 4111114 4111117 411111_ 4111134 411113_ 41111__ 4111444 4111447
411144_ 4111477 411147_ 41114__ 4111777 411177_ 41117__ 4111___ 4113344 4113447
411344_ 4113477 411347_ 41134__ 4114777 411477_ 41147__ 4114___ 41177__ 4117___
411____ 4133334 4133337 413334_ 413337_ 41337__ 41344__ 4134___ 41477__ 4147___
414____ 417____ 41_____ 433333_ 43333__ 4333444 4333___ 433____ 44_____ 4______
""".split()
FIVE = """
100004 100047 100134 100444 111117 111777 114477 114777 117777 144447
144477 144777 147777 177777 400111 401113 401117 411111 411113 411144
411147 411177 411344 411347 411477 413334 413337 433333
""".split()

# Half of the actual score. The final type means an unused position.
TYPES = ({1: 0}, {3: 0, 4: 0}, {7: 1}, {4: 1, 1: -1, 3: -1},
         {3: 1, 1: -1, 4: -1}, {0: 1, 1: -1}, {11: 0})


def cover(width, patterns):
    test = {k: {s[1:] for s in patterns if s[0] == k} for k in "14"}
    count = 0
    for row in combinations_with_replacement(range(7 if width == 6 else 6), width):
        for choice in product(*(TYPES[k] for k in row)):
            s = "".join("_" if x == 11 else str(x) for x in sorted(choice))
            score = sum(TYPES[k][a] for k, a in zip(row, choice, strict=True))
            if (score >= 1 and s in test["1"]) or (score >= -1 and s in test["4"]):
                break
        else:
            raise AssertionError(row)
        count += 1
    print("covered", width, count, flush=True)


def bits(m):
    while m:
        yield m & -m
        m &= m-1

def canonical(g):
    # Repeated equitable refinement; restrict permutations further when possible.
    def canon(c):
        while True:
            classes = []
            for m in c:
                groups = {}
                for v in bits(m):
                    s = g[v.bit_length()-1]
                    key = tuple((s & t).bit_count() for t in c)
                    groups[key] = groups.get(key,0) | v
                classes.extend(groups[k] for k in sorted(groups))
            if len(classes)==len(c):
                break
            c = classes
        for j,m in enumerate(c):
            if m & (m-1):
                return min(canon(c[:j]+[x,m^x]+c[j+1:]) for x in bits(m))
        return tuple(sum(1<<i for i,y in enumerate(c) if g[x.bit_length()-1]&y) for x in c)
    return canon([(1<<len(g))-1])

def removable(g, i, j):
    a = list(g)
    a[i] ^= 1<<j
    a[j] ^= 1<<i
    if min(a[i].bit_count(), a[j].bit_count())<2:
        return False
    @cache
    def pm(s):
        if not s:
            return True
        x = s & -s
        return any(pm(s^x^y) for y in bits(a[x.bit_length()-1]&s))
    m = (1<<len(g))-1
    return all(pm(m^x) for x in bits(m))

def add(g, i, j, n):
    a = list(g)+[0]*(n-len(g))
    path = [i, *range(len(g),n), j]
    for x,y in zip(path,path[1:]):
        a[x] |= 1<<y
        a[y] |= 1<<x
    return tuple(a)

def cores():
    rows = {1: [(0,)]}
    for n in range(3, 12, 2):
        step = set()
        for k, old in rows.items():
            for g in old:
                for i, j in combinations_with_replacement(range(k), 2):
                    h = add(g, i, j, n)
                    # A new edge has a degree-two endpoint.
                    if not any(removable(h, x, y) for x in range(k)
                               for y in range(x) if h[x] & (1 << y)):
                        step.add(canonical(h))
        rows[n] = sorted(step)
    return rows


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    cover(6, SEVEN)
    cover(5, FIVE)
    records = []
    for size, boards in cores().items():
        if size < 7:
            continue
        tests = SEVEN if size == 7 else FIVE
        records.append(f"{len(boards)} {len(tests)}")
        records.extend(tests)
        records.extend(" ".join(map(str, g)) for g in boards)
    with TemporaryDirectory() as tmp:
        path = Path(tmp)
        rows = groups(children(path, "forward", forward(), "E,D"))
        assert GROUP == ("D", "U", "UC", "UD", "UL", "DC", "DD", "UCU")
        assert len(rows) == 25
        for r in rows:
            assert any(all(r[a] >= 2*b for a, b in t.items()) for t in TYPES[:-1])
        exe = path / "local"
        run(["c++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror", "-pedantic",
             str(Path(__file__).with_suffix(".cpp")), "-o", str(exe)], check=True)
        run([str(exe)], input="\n".join(records)+"\n", text=True, check=True)


if __name__ == "__main__":
    main()
