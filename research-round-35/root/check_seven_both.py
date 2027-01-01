"""七点の非完全自由成分で、入口以外の六点全てに出口を許す。"""

from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

PREV = Path(__file__).resolve().parents[2] / "research-round-34" / "root"
sys.path.insert(0, str(PREV))
from check_any_ports import SUFFIX, label
from check_six import GROUP, TYPES, children, cores, forward, groups


def outside(directory):
    # 大きい成分用の型 A の結合を含めた前巡の閉包で再確認する。
    code = forward()
    assert code.count("{P,E,P}") == 1
    code = code.replace("{P,E,P}", "{P,A,P},{P,E,P}")
    rows = groups(children(directory, "outside", code, "E,D"))
    assert GROUP == ("D", "U", "UC", "UD", "UL", "DC", "DD", "UCU")
    assert len(rows) == 25
    for row in rows:
        assert any(all(row[a] >= 2*s for a, s in t.items()) for t in TYPES[:-1])
    print("groups, roles", len(rows), len(TYPES) - 1, flush=True)


def source():
    text = (PREV / "check_six.cpp").read_text(encoding="utf-8")
    text = text[:text.index("void check(")] + SUFFIX
    # 2 g - 4 は二駒保証で 0、一駒保証で -2。既に 0 なら再計算しない。
    for before, after in [("val[k]>0", "val[k]>=0"), ("h==4?1:-1", "h==4?0:-2")]:
        assert text.count(before) == 1
        text = text.replace(before, after)
    return text


def verify(directory):
    # 外の六種類と空。八進の検査器に合わせ最後の空を二度入れる。
    assert TYPES[-1] == {11: 0} and len(TYPES) == 7
    words = (0, 1, 2, 3, 4, 7, 11)
    lines = []
    for t in (*TYPES, TYPES[-1]):
        lines.append(str(len(t)))
        lines.extend(f"{words.index(w)} {s}" for w, s in t.items())
    boards = cores()[7]
    rooted = sorted({label(g, p)[0] for g in boards for p in range(7)})
    assert len(boards) == 5 and len(rooted) == 13
    lines.append(str(len(rooted)))
    lines.extend(" ".join(map(str, g)) for g in rooted)
    cpp, exe = directory / "local.cpp", directory / "local"
    cpp.write_text(source(), encoding="utf-8")
    run(["c++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror", "-pedantic",
         str(cpp), "-o", str(exe)], check=True)
    res = run([str(exe)], input="\n".join(lines) + "\n", capture_output=True,
              text=True, check=True)
    assert res.stdout.splitlines() == ["0"] * len(rooted)
    print("cores, rooted, tests, misses", len(boards), len(rooted), len(rooted)*8**6, 0)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    with TemporaryDirectory() as tmp:
        outside(Path(tmp))
        verify(Path(tmp))
