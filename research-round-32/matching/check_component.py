"""Component.md. Attach connected subgraphs via one selected vertex apiece."""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_general_products import instrument


COMPONENT = r"""
        choose(II,Choice(i,b));
        assert(words[7]=="UC" && slots[0]==make_pair(1,2));
        for (int d:{-2,0,2,4}) {
            Table p;
            p.fill(missing);
            p[1]=d;
            if (d<4) p[2]=-d;
            p[7]=-2;
            p[W]=0;
            put(P,p);
        }
        if (g==0) return changed;
    }
    for (const auto& [p,h]:part[II].members)
        if (g<0 || h==g-1) put(G,p.close(b,r,0,4));
    for (auto [left,right,out]:{Triple{T,G,T},{G,T,E},{G,T,G},
                                {G,E,G},{G,P,G},{P,E,P}})
        for (const auto& a:prev[left].members) for (const auto& d:prev[right].members)
            if (g<0 || max(a.generation,d.generation)==g-1)
                put(out,combine(a.t,d.t));
    for (const auto& a:part[II].members) for (const auto& d:prev[G].members)
        if (g<0 || max(a.generation,d.generation)==g-1)
            choose(II,a.t.append(d.t));
"""


def component(source):
    def edit(old, new):
        nonlocal source
        if source.count(old) != 1:
            raise ValueError("Unexpected verifier near " + old)
        source = source.replace(old, new)

    def replace(start, stop, new):
        i = source.index(start)
        edit(source[i:source.index(stop, i)], new)

    replace("// C4 rooted", "Table combine(", "")
    edit("++z.bank;", "assert(z.bank==0);")
    edit("complete pair scans: goal ", "complete pair scans: unused bank limit ")
    edit("A,B,Z,F,K,H,M,OUT,Q,T,E,G,NA", "P,T,E,G,NA")
    edit("I,J,X,Y,V,II,NP", "II,NP")
    edit("A B Z F K H M OUT Q T E G\"", "P T E G\"")
    edit("I J X Y V II\"", "II\"")
    edit("adjust(z,c==Q);", "adjust(z,0);")
    edit("c==A || c==B || c==F || c==OUT || c==T", "c==P || c==T")
    edit("assert(good(z));", "assert(good(z) && z[W]>=(c==P?0:-4));")
    replace("        put(A,square());", "    return changed;", COMPONENT)
    return source


def main():
    folder = Path(__file__).resolve().parent
    previous = folder.parents[1] / "research-round-31/matching/check_quarter.cpp"
    source = component(instrument(
        (folder / "check_general.cpp").read_text(encoding="utf-8"),
        previous.read_text(encoding="utf-8"),
    ))
    with TemporaryDirectory() as name:
        driver = Path(name) / "component.cpp"
        driver.write_text(source, encoding="utf-8")
        exe = driver.with_suffix("")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, driver, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
