"""Four children at four distinct exits of an unmatched seven-vertex component."""

from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_sync import FLAGS, bits, boards, collect, forward
from check_sync_b import source as matched

WORDS = (
    "2211", "1122", "2100", "1012", "0201", "1126", "4041",
    "1412", "0111", "4210", "0040", "1261", "2001", "0421",
    "1164", "4201", "1010", "2411", "6014", "6100", "2141",
    "0001", "4400", "0210", "0401", "1142", "1114", "4211",
)


def local_code():
    base = Path(__file__).with_name("check_sync.cpp").read_text(encoding="utf-8")
    start = "int main() {"
    assert base.count(start) == 1
    code = base.split(start)[0]
    for old, new, count in (
        ("two or three exits", "four distinct exits", 1),
        ("array<int, 3>", "array<int, 4>", 1),
        ("1000", "10000", 2),
        ("999", "9999", 3),
        ("{100, 10, 1}", "{1000, 100, 10, 1}", 1),
        ("i < 3", "i < 4", 2),
        ("343", "2401", 1),
    ):
        if code.count(old) != count:
            raise ValueError("Unexpected local solver near " + old)
        code = code.replace(old, new)
    return code + r"""
int main() {
    const auto tests = read_words(4);
    for (int board = 0; board < 4109; ++board) {
        for (int v = 1; v <= entry; v *= 2)
            if (!(std::cin >> graph[v])) return 2;
        for (int v = 1; v <= entry; v *= 2) {
            assert(0 <= graph[v] && graph[v] <= full && !(graph[v] & v));
            for (int w = 1; w <= entry; w *= 2)
                assert(bool(graph[v] & w) == bool(graph[w] & v));
        }
        for (int a = 1; a < entry; a *= 2) for (int b = 2*a; b < entry; b *= 2)
            for (int c = 2*b; c < entry; c *= 2) for (int d = 2*c; d < entry; d *= 2) {
                exit_at = {a, b, c, d};
                ++instance;
                for (int i = 0; i < 3; ++i) check(i, tests);
            }
    }
    assert(instance == 61635);
    std::cout << "local, upper, lower " << instance << " 3 " << tests.size() << '\n';
}
"""


def local(directory):
    assert len(set(WORDS)) == 28
    assert all(len(w) == 4 and set(w) <= set("0123456") for w in WORDS)
    lines = [" ".join([str(len(WORDS)), *WORDS])]
    for graph in boards(7):
        lines.append(" ".join(str(graph[v]) for v in bits(127)))
    assert len(lines) == 1 + 4109
    driver = directory / "quad.cpp"
    driver.write_text(local_code(), encoding="utf-8")
    exe = driver.with_suffix("")
    run(["c++", *FLAGS, driver, "-o", exe], check=True)
    run([exe], input="\n".join(lines) + "\n", text=True, check=True)


def cover(rows):
    tests = [tuple(map(int, w)) for w in WORDS]
    count = 0
    for a, b, c, d in product(rows, repeat=4):
        assert any(a[i] + b[j] + c[k] + d[l] >= 0 for i, j, k, l in tests)
        count += 1
    print("words, products", len(tests), count, flush=True)


def main():
    assert __debug__
    with TemporaryDirectory() as temp:
        directory = Path(temp)
        local(directory)
        cover(collect(directory, "forward", forward(), "E,D"))
        cover(collect(directory, "matched", matched(), "E"))


if __name__ == "__main__":
    main()
