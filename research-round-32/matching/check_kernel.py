"""Kernel.md. Two extra tests at the top of the decomposition in Odd.md."""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_odd_pairs import instrument, restrict
from check_prescribed import AUDIT


LAST = r"""
    assert(words[1]=="D" && words[2]=="U" && slots[0]==make_pair(1,2));
    size_t other=0, multiple=0;
    for (int c:{A,B,F,E,OUT}) {
        assert(!single[c].members.empty());
        for (const auto& [t,h]:single[c].members) {
            assert(t.bank==0);
            assert(t[1]>=4 || t[2]>=-4 || t[W]>=0);
            if (c==E) assert(t[2]>=-4);
            ++other;
        }
    }
    // In a nontrivial prefix the empty word cannot occur, since at
    // least one matched pair would have to stay completely occupied.
    for (const auto& [a,g]:single[T].members) if (a[0]==missing)
        for (const auto& [b,h]:single[G].members) {
            Table z=combine(a,b);
            assert(z.bank==0);
            adjust(z,0);
            assert(z[2]>=-4);
            ++multiple;
        }
    assert(other>0 && multiple>0);
    cout<<"outside T "<<other<<", at least two children "<<multiple<<"\n";
"""


def main():
    folder = Path(__file__).resolve().parent
    previous = folder.parents[1] / "research-round-31/matching/check_quarter.cpp"
    source = restrict(instrument(
        (folder / "check_general.cpp").read_text(encoding="utf-8"),
        previous.read_text(encoding="utf-8"),
    ))
    anchor = "    assert(verified==first && roots==checked && unpaired==0);"
    if source.count(anchor) != 1:
        raise ValueError("Unexpected closing test")
    with TemporaryDirectory() as name:
        driver = Path(name) / "kernel.cpp"
        driver.write_text(source.replace(anchor, anchor + LAST + AUDIT), encoding="utf-8")
        exe = driver.with_suffix("")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, driver, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
