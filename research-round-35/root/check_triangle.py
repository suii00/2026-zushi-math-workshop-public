"""A matched triangle at weight two. Use the port tables of round 34."""

from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

PREV = Path(__file__).resolve().parents[2] / "research-round-34"
sys.path.insert(0, str(PREV / "paired"))
from check_fan_port import CHILD, CLASSES, FLAGS, MISSING, groups, minimal, source

TOP = ("",) + CHILD
# The last case has no children.
ROLES = CLASSES + ((("", ""),),)
ADJ = ((1,), (0, 2, 3), (1, 3), (1, 2))
DUAL = {"D": "L", "U": "C", "C": "U", "L": "D"}


def port_tables(directory):
    code = source()
    at = "while (step(g)) ++g;"
    assert code.count(at) == 1
    block = r"""
    assert(W==20 && N==34 && words[0]=="" && missing==-1000000);
    cout<<"words";
    for(int j=1;j<W;++j)cout<<' '<<words[j];
    cout<<"\npairs";
    for(auto [i,j]:slots)cout<<' '<<i<<' '<<j;
    cout<<'\n';
    for(int c:{E,Z}) for(const auto& a:single[c].members){
        cout<<(c==Z?"Z":"E");
        for(int x:a.t)cout<<' '<<x;
        cout<<'\n';
    }
"""
    path = directory / "port.cpp"
    exe = directory / "port"
    path.write_text(code.replace(at, at + block), encoding="utf-8")
    run(["c++", *FLAGS, path, "-o", exe], check=True)
    log = run([exe], capture_output=True, text=True, check=True).stdout
    family = {"Z": [], "E": []}
    pairs = None
    words = None
    for line in log.splitlines():
        label, *data = line.split()
        if label == "words":
            words = tuple(data)
        elif label == "pairs":
            raw = tuple(map(int, data))
            assert len(raw) == 28 and all(0 < x < 20 for x in raw)
            pairs = tuple(zip(raw[::2], raw[1::2], strict=True))
        elif label in family:
            row = tuple(map(int, data))
            assert len(row) == 34 and row[0] == MISSING
            assert all(v == MISSING or -16 <= v <= 8 for v in row)
            family[label].append(row)
        else:
            print(line)
    assert words == CHILD and pairs and TOP[1:3] == ("D", "U")
    assert len(family["E"]) == 70 and len(family["Z"]) == 36
    base = minimal(row[1:] for row in family["E"] + family["Z"])
    # Certify the five nonempty group roles for exactly these families.
    groups(base, tuple((i-1, j-1) for i, j in pairs))
    return family["Z"], pairs


@cache
def local(s, words):
    """Vertex 0 is the parent, 1 is the entry. Return b or -1."""
    assert 0 <= s < 16 and len(words) == 4
    best = -1
    triangle = s >> 1
    if not any(words) and triangle < 7:
        best = int(triangle > 0 and (not s & 1 or bool(s & 2) or triangle == 6))
        if best:
            return 1
    for i, word in enumerate(words):
        if not word:
            continue
        h = DUAL[word[0]] if i else word[0]
        if bool(s & (1 << i)) == (h == "C"):
            continue
        rest = words[:i] + (word[1:],) + words[i+1:]
        after = s ^ (1 << i)
        if h in "DC":
            best = max(best, local(after, rest))
        else:
            assert h in "UL"
            for j in ADJ[i]:
                if bool(s & (1 << j)) == (h == "U"):
                    best = max(best, local(after ^ (1 << j), rest))
    for center in range(4):
        if s & (1 << center):
            for a in ADJ[center]:
                for b in ADJ[center]:
                    if s & (1 << a) and not s & (1 << b):
                        best = max(best, local(s ^ (1 << center) ^ (1 << a) ^ (1 << b), words))
    return best


def row(roles, pairs):
    cells = tuple((i, i) for i in range(20)) + pairs
    bound = [MISSING] * len(cells)
    choices = [set(ROLES[t]) | {(y, x) for x, y in ROLES[t]} for t in roles]
    for lower in product(*choices):
        left, right = zip(*lower, strict=True)
        a = [local(15, (w,) + left) for w in TOP]
        b = [local(15, (w,) + right) for w in TOP]
        for k, (i, j) in enumerate(cells):
            if a[i] >= 0 and b[j] >= 0:
                score = 4 * (a[i] + b[j]) - 4
                bound[k] = max(bound[k], score // 2 if k < 20 else score)
    for k, (i, j) in enumerate(pairs, 20):
        if MISSING not in (bound[i], bound[j]):
            bound[k] = max(bound[k], bound[i] + bound[j])
    return bound


def verify(z, pairs):
    used = Counter()
    for roles in product(range(len(ROLES)), repeat=3):
        bound = row(roles, pairs)
        for i, lower in enumerate(z):
            if all(a <= b for a, b in zip(lower, bound, strict=True)):
                used[i] += 1
                break
        else:
            raise AssertionError((roles, bound))
    assert sum(used.values()) == 216
    print("assignments, Z rows used, counts", sum(used.values()), len(used),
          *sorted(used.values(), reverse=True))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions are required")
    with TemporaryDirectory() as temp:
        verify(*port_tables(Path(temp)))
