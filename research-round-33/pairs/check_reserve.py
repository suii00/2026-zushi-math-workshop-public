"""Reserve.md. A connected set of ports with a hole on its first edge."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_center import source as center


def source():
    code = center()

    def edit(old, new):
        nonlocal code
        if code.count(old) != 1:
            raise ValueError("Unexpected code near " + old)
        code = code.replace(old, new)

    # O is a vertex without a final condition, X is a closed connected set.
    # L is its second vertex with the occupied/empty alternatives still open.
    edit("PATH,D,C,Y,NA", "PATH,D,C,Y,O,X,NA")
    edit("STEP,J,U,NP", "STEP,J,U,L,NP")
    edit("c==PATH || c==D", "c==X || c==PATH || c==D")
    edit("        Table j=i;", """        Table w;
        w.fill(missing);
        w[0]=w[1]=w[3]=0;
        clip(w);
        put(O,w);
        Table j=i;""")
    edit("choose(J,Choice(full,empty));",
         "choose(J,Choice(full,empty));\n        choose(L,Choice(full,empty));")
    edit("{I,J,U})", "{I,J,U,L})")
    edit("if (c==U) put(Y,z);", "if (c==U) put(Y,z);\n            if (c==L) put(X,z);")
    edit("{PATH,E,PATH}", """{O,O,O},{O,E,O},{O,D,O},{X,O,X},{X,E,X},{X,D,X},
              {G,X,G},{D,X,D},{PATH,E,PATH}""")
    edit("attach(II,G,II);",
         "attach(II,G,II);\n    for (int f:{O,E,D}) attach(L,f,L);")
    edit("{E,A,PATH,D,C,Y}) attach(J", "{E,A,PATH,D,C,Y,X}) attach(J")
    edit("for (int c:{T,E,G,A,PATH,D,C,Y})", "for (int c:{T,E,G,A,PATH,D,C,Y,O,X})")
    edit("for (int c:{II,I,STEP,J,U})", "for (int c:{II,I,STEP,J,U,L})")
    edit('G A PATH D C Y"', 'G A PATH D C Y O X"')
    edit('II I STEP J U"', 'II I STEP J U L"')
    return code


def main():
    with TemporaryDirectory() as directory:
        path = Path(directory) / "reserve.cpp"
        path.write_text(source(), encoding="utf-8")
        exe = path.with_suffix("")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, path, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
