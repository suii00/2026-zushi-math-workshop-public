"""Certify two local pegs and the global table for forward edges."""

from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_box_cases import boards
from check_inner import source as inner
from check_exits import profiles, source as exits
from check_seven import bits

LOW = ("D", "U", "UC", "UD", "UL", "DC", "DD")
PAIRS = ("12", "21", "00", "16", "61", "01", "10")
COMMON = ("211", "000", "611", "011", "200", "106", "160", "044", "400",
          "112", "121", "124", "142")
OPTION = ("122",)
ALTERNATIVE = ("221", "412", "012")
FLAGS = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()


def local(directory):
    def encode(group):
        codes = [str(int(word.ljust(3, "9"))) for word in group]
        return " ".join([str(len(group)), *codes])

    lines = [encode(g) for g in (PAIRS, COMMON, OPTION, ALTERNATIVE)]
    for graph in boards(7):
        lines.append(" ".join(str(graph[v]) for v in bits(127)))
    assert len(lines) == 4 + 4109
    driver = Path(__file__).with_suffix(".cpp")
    exe = directory / "local"
    run(["c++", *FLAGS, driver, "-o", exe], check=True)
    run([exe], input="\n".join(lines) + "\n", text=True, check=True)


def forward():
    # Allow a new base table consisting of three nonnegative guarantees.
    code = exits(profiles(), inner())
    old = "for (int value : {-2, 2})"
    assert code.count(old) == 1
    return code.replace(old, "for (int value : {-2, 0, 2})")


def collect(directory, name, code, types):
    at = "while (step(g)) ++g;"
    assert code.count(at) == 1
    report = """
    for (int c : {TYPES}) for (const auto& x : single[c].members) {
        cout << "row";
        for (int j : {1,2,7,8,9,3,4}) cout << ' ' << x.t[j];
        cout << '\\n';
    }
""".replace("TYPES", types)
    driver = directory / (name + ".cpp")
    driver.write_text(code.replace(at, at + report), encoding="utf-8")
    exe = driver.with_suffix("")
    run(["c++", *FLAGS, driver, "-o", exe], check=True)
    output = run([exe], text=True, capture_output=True, check=True).stdout
    rows = set()
    for line in output.splitlines():
        if line.startswith("row "):
            row = tuple(map(int, line.split()[1:]))
            assert len(row) == len(LOW)
            rows.add(row)
        else:
            print(line)

    def weaker(a, b):
        return all(x <= y for x, y in zip(a, b, strict=True))

    minimal = [a for a in rows if not any(b != a and weaker(b, a) for b in rows)]
    assert minimal and all(any(weaker(a, b) for a in minimal) for b in rows)
    print(name, "projections, minimal", len(rows), len(minimal), flush=True)
    return minimal


def cover(rows):
    for group in (PAIRS, COMMON + OPTION, COMMON + ALTERNATIVE):
        arity = len(group[0])
        indices = [tuple(map(int, word)) for word in group]
        count = 0
        for choice in product(rows, repeat=arity):
            # A missing value is -1000000 and never pays for a word.
            assert any(sum(r[k] for r, k in zip(choice, w, strict=True)) >= 0
                       for w in indices)
            count += 1
        print("words, products", len(group), count)


def main():
    assert __debug__
    with TemporaryDirectory() as temp:
        directory = Path(temp)
        local(directory)
        cover(collect(directory, "forward", forward(), "E,D"))


if __name__ == "__main__":
    main()
