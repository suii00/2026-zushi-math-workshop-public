"""根付きサボテン等号の必要性について、同期と最終分類を別の手順で検算する。"""

from functools import cache
from itertools import product
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory


WORDS = ("", "D", "U", "DC", "DD", "DL", "DU", "UC",
         "UD", "UL", "DLC", "UCC", "UCD", "UCL", "UCU", "UCUC", "DUC")

# 主検査器と同じ関数を通して、比較する規則と条件を取り出す。
# 分類、長い閉路の判定は呼ばない。元ファイルを変更しない。
DRIVER = r"""
int main() {
    if (check_cactus_ears(base)) return 1;
    prepare();
    generate_tests();
    for (const auto &s : states) {
        cout << "row " << s.test.t << " " << s.test.r << " " << s.leaf_ok;
        for (auto [a,b,h] : s.rules) cout << " " << a << "," << b << "," << h;
        cout << '\n';
    }
    for (auto [a,b,c] : single_rules)
        cout << "single " << a << " " << b << " " << c << '\n';
    auto t = Twin();
    for (int i=0; i<S; ++i) for (int j=0; j<S; ++j)
        if (t.tab[i][j] != missing)
            cout << "twin " << i << " " << j << " " << t.tab[i][j] << '\n';
    return 0;
}
"""


def read_certificate():
    here = Path(__file__).resolve().parent
    source = (here / "check_critical.cpp").read_text(encoding="utf-8")
    head, marker, _ = source.partition("\nint main() {")
    assert marker
    with TemporaryDirectory() as tmp:
        program = Path(tmp) / "certificate.cpp"
        binary = Path(tmp) / "certificate"
        program.write_text(head + "\n" + DRIVER, encoding="utf-8")
        run(["c++", "-std=c++20", "-O3", "-I", str(here), str(program),
             "-o", str(binary)], check=True)
        lines = check_output([str(binary)], text=True)
    bridge, twin, states = [], {}, []
    for line in lines.splitlines():
        label, *entries = line.split()
        if label == "single":
            bridge.append(tuple(map(int, entries)))
        elif label == "twin":
            i, j, value = map(int, entries)
            twin[i, j] = value
        elif label == "row":
            t, r, leaf = map(int, entries[:3])
            arcs = [tuple(map(int, rule.split(","))) for rule in entries[3:]]
            states.append((t, r, leaf, arcs))
    assert len(bridge) == 882 and len(twin) == 152 and len(states) == 689
    return bridge, twin, states


@cache
def language(w, bound):
    """元の語の各隙間の左端と右端で、それぞれ恒等列を繰り返す。"""
    vals = {""}
    quota = (bound - len(w)) // 2
    for k in range(len(w) + 1):
        left = "DC" if k == 0 or w[k-1] == "C" else "CD"
        right = "" if k == len(w) else ("CD" if w[k] == "C" else "DC")
        loops = {left*i + right*j for i in range(quota + 1)
                 for j in range(quota + 1 - i)}
        vals = {s + v + w[k:k+1] for s in vals for v in loops
                if len(s) + len(v) + len(w) - k <= bound}
    return vals


SYNC = {"DD": "U", "DC": "L", "UC": "", "CU": "", "DL": "", "LD": ""}


@cache
def shuffle(a, b, c):
    """出力 c を指定して二列の処理位置を進められるかを判定する。"""
    if len(a) < len(b):
        return False
    if not b:
        return a == c
    if c and a[0] == c[0] and shuffle(a[1:], b, c[1:]):
        return True
    z = SYNC.get(a[0] + b[0])
    return z is not None and c.startswith(z) and shuffle(a[1:], b[1:], c[len(z):])


@cache
def witness(a, b, c):
    return any(shuffle(x, y, c) for x in sorted(language(a, 10))
               for y in sorted(language(b, 6)))


def check_bridges(rules):
    for k, i, j in rules:
        assert i % 2 or j % 2
        assert not (k % 2) or i % 2
        assert witness(WORDS[i // 2], WORDS[j // 2], WORDS[k // 2])
    print("bridge witnesses", len(rules))


@cache
def valid(a, b, k):
    """二つの葉を区別しない。残数 k から終点の残数全体を返す。"""
    if k < 0 or k > 2:
        return set()
    if not (a or b):
        return {k}
    res = set()
    if a.startswith("U"):
        res |= valid(a[1:], b, k+1)
    if a.startswith("L"):
        res |= valid(a[1:], b, k-1)
    if a.startswith("D") and k == 1:
        res |= valid(a[1:], b, k)
    if b.startswith("D"):
        res |= valid(a, b[1:], k-1)
    if b.startswith("C"):
        res |= valid(a, b[1:], k+1)
    if a[:1] + b[:1] in ("DU", "CL"):
        res |= valid(a[1:], b[1:], k-1)
    return res


def check_twins(table):
    entries = {}
    for i, j in product(range(2 * len(WORDS)), repeat=2):
        scores = {k for x in language(WORDS[j // 2], 8)
                  for k in valid(x, WORDS[i // 2], 2)
                  if not k or (not i % 2 and j % 2)}
        if scores:
            entries[i, j] = 5 * max(scores)
    assert entries == table
    print("twin table", len(entries))


# 子の型を橋なら大文字、四角形なら小文字にして整列する。
# 主検査器の一点 e を E、w を V で表す。
KIND = {"": "E", "B": "A", "e": "B", "w": "B", "EZ": "B", "ZZZZ": "B",
        "A": "V", "y": "V", "AA": "W", "Ay": "W", "yy": "W", "W": "Z",
        "Z": "Y", "E": "P", "ZZ": "Q", "ZZZ": "R", "?": "?"}


def classify(states):
    for key in KIND:
        # 未登録の部分集合をもつ形が、追加後に登録形になることはない。
        for i in range(len(key)):
            assert key[:i] + key[i+1:] in KIND

    live = {i for i, (_, _, leaf, _) in enumerate(states) if leaf}
    while True:
        updated = live | {i for i, (_, _, _, arcs) in enumerate(states)
                          if any(a in live and b in live for a, b, h in arcs)}
        if live == updated:
            break
        live = updated
    admits = {i for i, (_, _, _, arcs) in enumerate(states)
              if any(not h and a in live and b in live and states[b][1] >= 3
                     for a, b, h in arcs)}

    # 許す橋の有無を、子の多重集合とは別に保存する。
    tags = {i: {("", False)} if leaf else set()
            for i, (_, _, leaf, _) in enumerate(states)}
    while True:
        previous = sum(map(len, tags.values()))
        for i in live:
            for a, b, h in states[i][3]:
                for (children, flag), (sig, _) in product(tags[a], tags[b]):
                    incident = flag or (not h and states[b][1] in (3, 4))
                    if incident and i not in admits:
                        continue
                    child = KIND[sig].lower() if h else KIND[sig]
                    new = "".join(sorted(children + child))
                    tags[i].add((new if new in KIND else "?", incident))
        if sum(map(len, tags.values())) == previous:
            break
    assert tags[0] == {("B", True)}
    print("live", len(live), "admits", len(admits), "tags", previous, "root E+B")


if __name__ == "__main__":
    single, twin, tests = read_certificate()
    check_bridges(single)
    check_twins(twin)
    classify(tests)
