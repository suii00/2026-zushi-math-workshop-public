"""Arms.md. Count the matched non-singleton components in both orientations."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_reserve import source as reserve


def source():
    code = reserve()

    def edit(old, new):
        nonlocal code
        if code.count(old) != 1:
            raise ValueError("Unexpected code near " + old)
        code = code.replace(old, new)

    edit("PATH,D,C,Y,O,X,NA", "PATH,D,C,Z,O,X,V,K,NA")
    edit("STEP,J,U,L,NP", "STEP,J,IW,L,NP")
    edit("c==C || c==Y ||", "c==C || c==K ||")
    edit("        Table j=i;", """        // The matched barrier vertex alone.
        Table v;
        v.fill(missing);
        v[0]=v[3]=-2;
        v[1]=2;
        clip(v);
        put(V,v);
        Table j=i;""")

    # Enter the triple at its center. The endpoint whose subtree contains
    # the marked vertex, if any, can be attached last.
    edit("        for (const auto& [q,j]:part[I].members)",
         "        for (int f:{I,IW}) for (const auto& [q,j]:part[f].members)")
    edit("                put(PATH,z);", "                put(f==I?PATH:K,z);")
    edit("{I,J,U,L})", "{I,J,IW,L})")
    edit("if (c==U) put(Y,z);", "if (c==IW) put(Z,z);")

    start = code.index("    for (auto [left,right,out]:")
    stop = code.index("        for (const auto& a:prev[left]", start)
    edit(code[start:stop], """    for (auto [left,right,out]:{Triple{T,G,T},{G,T,E},{G,T,G},
              {G,E,G},{G,PATH,G},{G,X,G},{G,D,G},{G,C,G},{G,K,G},
              {V,E,V},{V,PATH,V},{V,X,V},{V,D,V},{V,C,V},{V,K,V},
              {D,E,D},{D,PATH,D},{D,X,D},{D,D,D},{D,C,D},{D,K,D},
              {C,E,C},{C,D,C},{C,K,C},
              {O,O,O},{O,E,O},{O,D,O},{O,K,O},
              {X,O,X},{X,E,X},{X,D,X},{X,K,X},
              {A,E,A},{A,A,A},{A,D,A},{A,K,A},
              {Z,E,Z},{Z,A,Z},{Z,D,Z},{Z,K,Z},{A,V,Z},{A,Z,Z},
              {PATH,E,PATH},{PATH,A,PATH},{PATH,D,PATH},{PATH,K,PATH},
              {V,PATH,K},{PATH,V,K},{PATH,Z,K}})
""")
    start = code.index("    attach(II,G,II);")
    stop = code.index("    return changed;", start)
    edit(code[start:stop], """    attach(II,G,II);
    for (int f:{O,E,D,K}) attach(L,f,L);
    for (int f:{E,PATH,X,D,C,K}) attach(J,f,J);
    for (int f:{E,A,D,K}) { attach(I,f,I); attach(STEP,f,STEP); }
    for (int f:{Z,V}) attach(I,f,IW);
""")
    edit("for (int c:{T,E,G,A,PATH,D,C,Y,O,X})",
         "for (int c:{T,E,G,A,PATH,D,C,Z,O,X,V,K})")
    edit("for (int c:{II,I,STEP,J,U,L})", "for (int c:{II,I,STEP,J,IW,L})")
    edit('G A PATH D C Y O X"', 'G A PATH D C Z O X V K"')
    edit('II I STEP J U L"', 'II I STEP J IW L"')
    return code


def main():
    with TemporaryDirectory() as directory:
        path = Path(directory) / "arms.cpp"
        path.write_text(source(), encoding="utf-8")
        exe = path.with_suffix("")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, path, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
