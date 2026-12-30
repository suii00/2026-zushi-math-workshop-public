"""Barrier.md. Contract the odd components only after reserving a peg in each."""
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
MATCH = ROOT / "research-round-32/matching"
sys.path.insert(0, str(MATCH))
from check_three import adjacent, component, instrument, scores, three


def source():
    base = (MATCH / "check_general.cpp").read_text(encoding="utf-8")
    prev = (ROOT / "research-round-31/matching/check_quarter.cpp").read_text(encoding="utf-8")
    text = three(adjacent(component(instrument(base, prev))))

    def edit(old, new, count=1):
        nonlocal text
        if text.count(old) != count:
            raise ValueError("Unexpected source near " + old)
        text = text.replace(old, new)

    def replace(first, last, new):
        i = text.index(first)
        edit(text[i:text.index(last, i)], new)

    # Only types T, E, G, A (edge), PATH (three vertices) are used.
    replace("        for (int d:{-2", "        if (g==0) return changed;", "")
    edit("{G,P,G},{P,E,P},", "")
    edit("{PATH,E,PATH}", "{PATH,E,PATH},{PATH,A,PATH},{PATH,PATH,PATH},{A,A,A},{A,PATH,A}")
    edit("for (const auto& d:prev[E].members)",
         "for (int f:{E,A,PATH}) for (const auto& d:prev[f].members)", 2)
    edit("The second attachment point has at least one E child.", "The other end may have any children.")
    edit("Start from C, with a nonempty collection of E children.", "Start from C, allowing zero children.")
    edit("p.x[0]==missing && (g<0 || h==g-1)", "g<0 || h==g-1", 2)
    edit("q.x[0]==missing && (g<0 || max(h,j)==g-1)", "g<0 || max(h,j)==g-1")
    # A nonempty set of holes on an edge, or a nonempty proper set on a triple.
    replace("for (auto [a,d,c]:{Triple{-2", "                Table l,m;",
            "for (auto [a,d,c]:{Triple{0,0,0}}) {\n")
    edit("array<array<int,8>,12>", "array<array<int,8>,1>")
    edit(scores(), "{missing,0,0,0,0,0,0,missing}")
    edit("assert(good(z) && z[W]>=(c==P?0:-4));", "assert(good(z) && z[W]>=-4);")

    # Add credit only when closing a T,S pair. No credit for an edge in L.
    edit("goal=6;", "goal=4;")
    edit("assert(z.bank==0);\n        clip(z);",
         "assert(z.bank==x.bank+left0.bank && left0.bank==left1.bank && x.bank==y.bank);\n        clip(z);")
    edit("put(G,p.close(b,r,0,4));", "{auto z=p.close(b,r,0,4);++z.bank;put(G,z);}")
    edit("complete pair scans: unused bank limit ", "complete pair scans: goal ")
    replace("    size_t other=0,", '    std::cout<<"generation', r"""
    assert(single[P].members.empty());
    for (int c:{T,E,G,A,PATH}) assert(!single[c].members.empty());
    for (int c:{II,I,STEP}) assert(!paired[c].members.empty());
""")
    return text


def main():
    with TemporaryDirectory() as directory:
        path = Path(directory) / "barrier.cpp"
        path.write_text(source(), encoding="utf-8")
        exe = path.with_suffix("")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, path, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
