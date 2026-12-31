"""Close the tables for a matched component with a designated entrance."""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_attached import source as previous


def source():
    text = previous()

    def edit(old, new):
        nonlocal text
        if text.count(old) != 1:
            raise ValueError("Unexpected source near " + old)
        text = text.replace(old, new)

    edit("FREE,BOX,NA", "FREE,BOX,HOOK,NA")
    edit("IQ,STEP,NP", "IQ,STEP,STEPG,NP")
    edit("c==IQ || c==STEP", "c==IQ || c==STEP || c==STEPG")

    # A bit means that the corresponding vertex is empty. Bit 1 is the
    # entrance. Forbid a packed triple. When the entrance is empty we
    # earn four exactly if its two neighbours are occupied.
    scores = ["missing"]
    for empty in range(1, 8):
        earned = not (empty & 2) or not (empty & 5)
        scores.append("4" if earned else "0")
    start = text.index("    // Start from C, allowing zero children.")
    stop = text.index("    for (const auto& [z,h]:prev[BOX].members)", start)
    triple = text[start:stop]
    attached = triple.replace("STEP", "STEPG").replace("put(BOX,z);", "put(HOOK,z);")
    old = "missing,2,2,2,2,2,2,missing"
    assert attached.count(old) == 1
    edit(triple, triple + attached.replace(old, ",".join(scores)))
    edit("""if (g<0 || h==g-1) {
            put(A,z);
            Table v;
            v.fill(missing);
            v[0]=v[3]=0;
            v[1]=4;
            clip(v);
            auto q=combine(v,z);
            put(OUT,q);
            put(OB,q);
        }""", """if (g<0 || h==g-1) put(A,z);
    for (const auto& [z,h]:prev[HOOK].members)
        if (g<0 || h==g-1) {
            Table v;
            v.fill(missing);
            v[0]=v[1]=v[3]=0;
            clip(v);
            put(Z,combine(v,z));
        }""")
    # All external children of a removed component belong to S or D.
    edit("""{FREE,FREE,FREE},{FREE,B,FREE},
         {FREE,Z,FREE},{FREE,E,FREE},{FREE,OUT,FREE},
         {BOX,FREE,BOX},{BOX,B,BOX},{BOX,Z,BOX},{BOX,E,BOX},{BOX,OUT,BOX},""",
         """{FREE,FREE,FREE},
         {FREE,Z,FREE},{FREE,E,FREE},
         {BOX,FREE,BOX},{BOX,Z,BOX},{BOX,E,BOX},
         {HOOK,FREE,HOOK},{HOOK,Z,HOOK},{HOOK,E,HOOK},""")
    edit("for (int c:{IQ,STEP}) for (int t:{FREE,B,Z,E,OUT})",
         "for (int c:{IQ,STEP,STEPG}) for (int t:{FREE,Z,E})")
    # The special five-vertex profile still applies with 0 or 1 child.
    edit("array<int,5>{-1,B,Z,E,OUT}", "array<int,3>{-1,Z,E}")
    edit("put(OUT,z);\n            put(OB,z);", "put(Z,z);")
    edit('FREE BOX";', 'FREE BOX HOOK";')
    edit('IQ STEP";', 'IQ STEP STEPG";')
    return text


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    with TemporaryDirectory() as name:
        path = Path(name) / "port.cpp"
        path.write_text(source(), encoding="utf-8")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        exe = path.with_suffix("")
        run(["c++", *flags, path, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
