"""Verify the three- and five-vertex improvement using the Odd and Center rules."""

from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
MATCH = ROOT / "research-round-32/matching"
sys.path.insert(0, str(MATCH))
sys.path.insert(0, str(ROOT / "research-round-33/pairs"))
from check_center import source as center
from check_general_products import instrument
from check_odd_pairs import restrict


def source():
    earlier = ROOT / "research-round-31/matching/check_quarter.cpp"
    text = restrict(instrument(
        (MATCH / "check_general.cpp").read_text(encoding="utf-8"),
        earlier.read_text(encoding="utf-8"),
    ))

    def edit(old, new):
        nonlocal text
        if text.count(old) != 1:
            raise ValueError("Unexpected source near " + old)
        text = text.replace(old, new)

    edit("TIP,PICK,NA", "TIP,PICK,FREE,BOX,NA")
    edit("UP,UB,NP", "UP,UB,IQ,STEP,NP")
    edit('TIP PICK"', 'TIP PICK FREE BOX"')
    edit('UP UB"', 'UP UB IQ STEP"')
    edit("adjust(p.x,1);", """int parity=(c==IQ || c==STEP) ? 0 : 1;
        adjust(p.x,parity);""")
    edit("adjust(p.y,1);", "adjust(p.y,parity);")
    edit("v+=(2-v)&3;", "v+=(2*parity-v)&3;")
    edit("        Table j=i;", """        Table full,empty;
        full.fill(missing);
        empty.fill(missing);
        full[0]=full[3]=0;
        empty[1]=0;
        choose(IQ,Choice(full,empty));
        full[1]=0;
        clip(full);
        put(FREE,full);
        Table j=i;""")

    # Preserve the two distinct endpoint conditions of Center. The three
    # vertices now contribute 2 instead of 0 if they are not monochromatic.
    ref = center()
    start = ref.index("// Start from C, allowing zero children.")
    stop = ref.index("// Close an edge that contains a hole.", start)
    body = ref[start:stop]
    for old, new, count in (
        ("part[I]", "part[IQ]", 2),
        ("{missing,0,0,0,0,0,0,missing}", "{missing,2,2,2,2,2,2,missing}", 1),
        ("put(PATH,z);", "put(BOX,z);", 1),
    ):
        if body.count(old) != count:
            raise ValueError("Unexpected rule for the central triple")
        body = body.replace(old, new)
    prefix = "    for (auto [left,right,out]:{Triple{A,Z,A}"
    edit(prefix, "    " + body + """
    for (const auto& [z,h]:prev[BOX].members)
        if (g<0 || h==g-1) put(A,z);
    for (auto [left,right,out]:{Triple{FREE,FREE,FREE},{FREE,B,FREE},
         {FREE,Z,FREE},{FREE,E,FREE},{FREE,OUT,FREE},
         {BOX,FREE,BOX},{BOX,B,BOX},{BOX,Z,BOX},{BOX,E,BOX},{BOX,OUT,BOX},
         {A,Z,A}""")
    edit("    return changed;\n}", """    for (int c:{IQ,STEP}) for (int t:{FREE,B,Z,E,OUT})
        for (const auto& a:part[c].members) for (const auto& d:prev[t].members)
            if (g<0 || max(a.generation,d.generation)==g-1)
                choose(c,a.t.append(d.t));
    return changed;
}""")
    edit("    assert(!step(-1));\n    const auto first", """    for (const auto& family:single) assert(!family.members.empty());
    for (const auto& family:paired) assert(!family.members.empty());
    assert(!step(-1));
    const auto first""")
    return text


def main():
    with TemporaryDirectory() as name:
        driver = Path(name) / "small.cpp"
        driver.write_text(source(), encoding="utf-8")
        exe = driver.with_suffix("")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, driver, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
