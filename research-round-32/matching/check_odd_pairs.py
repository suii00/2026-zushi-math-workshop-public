"""Odd.md. Keep General's scoring and redo the last pass with Quarter's rules."""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_general_products import instrument


def restrict(source):
    def edit(old, new):
        nonlocal source
        if source.count(old) != 1:
            raise ValueError("Unexpected verifier near " + old)
        source = source.replace(old, new)

    # With no new credits, every bank is zero by induction.
    edit("++z.bank;", "assert(z.bank==0);")
    edit("assert(good(z));", "assert(good(z) && z[W]>=-4);")
    edit("Q,T,E,G,NA", "Q,T,E,G,OB,TIP,PICK,NA")
    edit("V,II,NP", "V,II,SOLO,MORE,UP,UB,NP")
    edit("Q T E G\"", "Q T E G OB TIP PICK\"")
    edit("V II\"", "V II SOLO MORE UP UB\"")
    edit("complete pair scans: goal ", "complete pair scans: unused bank limit ")

    # A chosen edge out of each unmatched off-target vertex.
    edit("{Q,Q,OUT},", """{Q,Q,OUT},
         {Q,Q,OB},{M,B,OB},{M,F,OB},{M,OUT,OB},
         {OB,A,OB},{OB,B,OB},{OB,F,OB},{OB,OUT,OB},{OB,E,OB},
         """)
    for piece in ("A,OUT,A", "I,OUT,I", "V,OUT,V", "I,OUT,V"):
        edit("{" + piece + "}", "{" + piece.replace("OUT", "OB") + "}")

    # B outside a cycle needs a second target neighbour. For a cycle,
    # use the direction in §4. Keep Z and K as in General.
    edit("{Z,B,B},{Z,F,B},", "")
    edit("choose(I,Choice(i,b));", """choose(I,Choice(i,b));
        choose(SOLO,Choice(i,b));""")
    edit("        put(B,z);", """    }
    for (const auto& [p,h]:part[SOLO].members) if (g<0 || h==g-1) {
        auto z=p.close(b,r,0,4);
        put(PICK,z);
        const auto zz=Choice(i,b).append(z).close(b,r,0,4);
        put(TIP,zz);
        put(PICK,zz);
    }
    for (int type:{UP,UB,MORE}) for (const auto& [p,h]:part[type].members)
      if (g<0 || h==g-1) {
        auto z=p.close(b,r,0,4);
        put(B,z);
        if (type==MORE) put(PICK,z);
        if (type==UP) {
            put(TIP,z);
            put(PICK,z);
        }""")
    edit("{Z,B,Z}", """{Z,B,PICK},{Z,F,PICK},{Z,E,PICK},{Z,OUT,PICK},
         {TIP,B,TIP},{TIP,F,TIP},{TIP,E,TIP},{TIP,OUT,TIP},
         {Z,B,Z}""")
    edit("{I,Z,I}", """{V,Z,MORE},{V,E,MORE},{V,OB,MORE},
         {I,TIP,UP},{I,PICK,UB},{I,Z,I}""")
    return source


def main():
    folder = Path(__file__).resolve().parent
    previous = folder.parents[1] / "research-round-31/matching/check_quarter.cpp"
    source = restrict(instrument(
        (folder / "check_general.cpp").read_text(encoding="utf-8"),
        previous.read_text(encoding="utf-8"),
    ))
    with TemporaryDirectory() as name:
        driver = Path(name) / "odd.cpp"
        driver.write_text(source, encoding="utf-8")
        exe = driver.with_suffix("")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, driver, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
