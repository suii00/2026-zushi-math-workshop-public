"""Center.md. Keep the orientation of the matched barrier edges."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_barrier import source as previous


RULES = r"""
    // Close an edge that contains a hole. If the child is occupied the
    // parent is empty. If the child is empty the parent may be either.
    for (int c:{I,J,U}) for (const auto& [p,h]:part[c].members)
        if (g<0 || h==g-1) {
            Table l,m;
            l.fill(missing);
            m.fill(missing);
            l[1]=0;
            m[0]=m[3]=m[1]=0;
            clip(l);
            clip(m);
            auto z=p.close(l,m,0,0);
            if (c==I) { put(A,z); put(D,z); }
            if (c==J) put(C,z);
            if (c==U) put(Y,z);
        }
    for (auto [left,right,out]:{Triple{T,G,T},{G,T,E},{G,T,G},
              {G,E,G},{G,A,G},{G,PATH,G},{G,D,G},{G,C,G},{G,Y,G},
              {D,E,D},{D,A,D},{D,PATH,D},{D,D,D},{D,C,D},{D,Y,D},
              {A,E,A},{A,A,A},{A,D,A},{A,C,Y},{A,Y,Y},
              {Y,E,Y},{Y,A,Y},{Y,D,Y},
              {PATH,E,PATH},{PATH,A,PATH},{PATH,D,PATH},
              {C,E,C},{C,A,C},{C,D,C}})
        for (const auto& a:prev[left].members) for (const auto& d:prev[right].members)
            if (g<0 || max(a.generation,d.generation)==g-1)
                put(out,combine(a.t,d.t));
    auto attach=[&](int l,int r,int dest) {
        for (const auto& a:part[l].members) for (const auto& d:prev[r].members)
            if (g<0 || max(a.generation,d.generation)==g-1)
                choose(dest,a.t.append(d.t));
    };
    attach(II,G,II);
    for (int f:{E,A,PATH,D,C,Y}) attach(J,f,J);
    for (int f:{E,A,D}) { attach(I,f,I); attach(STEP,f,STEP); }
    for (int f:{Y,C}) attach(I,f,U);
"""


def source():
    text = previous()

    def edit(old, new):
        nonlocal text
        if text.count(old) != 1:
            raise ValueError("Unexpected source near " + old)
        text = text.replace(old, new)

    def replace(start, stop, new):
        i = text.index(start)
        edit(text[i:text.index(stop, i)], new)

    # A triple is always entered at the center. No credit is needed.
    edit("PATH,NA", "PATH,D,C,Y,NA")
    edit("STEP,NP", "STEP,J,U,NP")
    edit("c==PATH || c==P", "c==PATH || c==D || c==C || c==Y || c==P")
    edit("choose(I,Choice(full,empty));", "choose(I,Choice(full,empty));choose(J,Choice(full,empty));")
    edit("{auto z=p.close(b,r,0,4);++z.bank;put(G,z);}", "put(G,p.close(b,r,0,4));")
    replace("        // The bonus is paid", "        if (g<0) ++verified;", "        assert(z.bank==0);\n")
    replace("        if (g<0 || h==g-1) {\n            // At A,",
            "        for (const auto& [q,j]:part[I].members)", "")
    replace("    // The other end may have", "    return changed;", RULES)
    edit("for (int c:{T,E,G,A,PATH})", "for (int c:{T,E,G,A,PATH,D,C,Y})")
    edit("for (int c:{II,I,STEP})", "for (int c:{II,I,STEP,J,U})")
    edit('G A PATH"', 'G A PATH D C Y"')
    edit('II I STEP"', 'II I STEP J U"')
    return text


def main():
    with TemporaryDirectory() as directory:
        path = Path(directory) / "center.cpp"
        path.write_text(source(), encoding="utf-8")
        exe = path.with_suffix("")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, path, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
