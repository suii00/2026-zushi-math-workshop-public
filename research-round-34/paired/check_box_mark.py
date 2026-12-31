"""A marked vertex or a fixed reserve in the independent-set estimate."""

from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "root"))
from check_small_box import source as earlier


def source():
    code = earlier()

    def edit(old, new):
        nonlocal code
        if code.count(old) != 1:
            raise ValueError("Unexpected source near " + old)
        code = code.replace(old, new)

    edit("FREE,BOX,NA", "FREE,BOX,PORT,MARK,NA")
    edit("IQ,STEP,NP", "IQ,STEP,END,NP")
    edit('FREE BOX"', 'FREE BOX PORT MARK"')
    edit('IQ STEP"', 'IQ STEP END"')
    edit("c==IQ || c==STEP", "c==IQ || c==STEP || c==END")
    edit("choose(IQ,Choice(full,empty));",
         "choose(IQ,Choice(full,empty));choose(END,Choice(full,empty));")

    # A child still occupied forces the parent to be empty. In the first
    # production it earns four points, versus zero when it is empty.
    # The second production keeps the fixed two points with either state.
    at = "    for (const auto& [z,h]:prev[BOX].members)"
    edit(at, """    for (int c:{END,IQ}) for (const auto& [p,h]:part[c].members)
        if (g<0 || h==g-1) {
            Table l,m;
            l.fill(missing);
            m.fill(missing);
            l[1]=0;
            m[0]=m[3]=m[1]=0;
            clip(l);
            clip(m);
            if (c==END) put(MARK,p.close(l,m,-4,0));
            else put(MARK,p.close(l,m,-2,-2));
        }
    for (const auto& [z,h]:prev[MARK].members)
        if (g<0 || h==g-1) put(A,z);
""" + at)

    # A marked endpoint may have an internal child with a direct exit.
    edit("{BOX,FREE,BOX}", """{FREE,Z,PORT},{FREE,E,PORT},{FREE,OUT,PORT},
         {MARK,FREE,MARK},{MARK,Z,MARK},{MARK,E,MARK},{MARK,OUT,MARK},
         {FREE,MARK,MARK},{BOX,FREE,BOX}""")
    edit("    return changed;\n}", """    for (int t:{Z,E,OUT,PORT})
        for (const auto& a:part[END].members) for (const auto& d:prev[t].members)
            if (g<0 || max(a.generation,d.generation)==g-1)
                choose(END,a.t.append(d.t));
    return changed;
}""")
    return code


def main():
    assert __debug__
    with TemporaryDirectory() as name:
        driver = Path(name) / "box.cpp"
        driver.write_text(source(), encoding="utf-8")
        exe = driver.with_suffix("")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, driver, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
