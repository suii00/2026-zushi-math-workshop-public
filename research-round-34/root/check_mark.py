"""The score of one chosen endpoint in a component with several ports."""

from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-33/pairs"))
from check_forward import source as forward


def source():
    text = forward()

    def edit(old, new):
        nonlocal text
        if text.count(old) != 1:
            raise ValueError("Unexpected source near " + old)
        text = text.replace(old, new)

    # The leaf of a marked edge can receive the roots E and D, but no
    # further vertex of the same component.
    edit("Y,O,X,NA", "Y,O,X,MARK,NA")
    edit("STEP,J,U,L,NP", "STEP,J,U,L,END,NP")
    edit("if (c==X ||", "if (c==MARK || c==X ||")
    edit("choose(L,Choice(full,empty));",
         "choose(L,Choice(full,empty));choose(END,Choice(full,empty));")
    edit("for (int c:{I,J,U,L})", "for (int c:{I,J,U,L,END})")
    edit("if (c==L) put(X,z);", """if (c==L) put(X,z);
            if (c==END) put(MARK,p.close(l,m,-2,2));""")
    edit("{X,O,X}", "{X,O,X},{X,MARK,X}")
    edit("{G,X,G},{D,X,D}", """{G,X,G},{D,X,D},{G,MARK,G},{D,MARK,D},
              {O,MARK,O},{MARK,O,MARK},{MARK,E,MARK},{MARK,D,MARK}""")
    edit("for (int f:{O,E,D}) attach(L,f,L);",
         """for (int f:{O,E,D,MARK}) attach(L,f,L);
    for (int f:{E,D}) attach(END,f,END);""")
    edit("PATH,D,C,Y,X}) attach(J", "PATH,D,C,Y,X,MARK}) attach(J")
    edit("T,E,G,A,PATH,D,C,Y,O,X}) assert", "T,E,G,A,PATH,D,C,Y,O,X,MARK}) assert")
    edit("II,I,STEP,J,U,L}) assert", "II,I,STEP,J,U,L,END}) assert")
    edit('Y O X"', 'Y O X MARK"')
    edit('STEP J U L"', 'STEP J U L END"')
    return text


def main():
    with TemporaryDirectory() as name:
        driver = Path(name) / "mark.cpp"
        driver.write_text(source(), encoding="utf-8")
        exe = driver.with_suffix("")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, driver, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
