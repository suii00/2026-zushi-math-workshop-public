"""Repeat General.md's last pass with the complete pair scans from Quarter."""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


def instrument(source, previous):
    def edit(old, new):
        nonlocal source
        if source.count(old) != 1:
            raise ValueError("Unexpected verifier near " + old)
        source = source.replace(old, new)

    def block(text, start, stop):
        if text.count(start) != 1:
            raise ValueError("Unexpected loop near " + start)
        i = text.index(start)
        return text[i:text.index(stop, i)]

    def compare(start, stop, old_start, old_stop):
        fast = block(source, start, stop)
        full = block(previous, old_start, old_stop)
        edit(fast, "if (full_scan) {\n" + full + "} else {\n" + fast + "}\n")

    edit("namespace {", "namespace {\nbool full_scan=false;")
    compare(
        "auto offer=[&](const Double&", "    return z;",
        "for (auto [k,a,b,c,d]:double_rules)", "    return z;",
    )
    compare(
        "auto offer=[&](const array<int,6>&", "        for (int& z:q.mix)",
        "for (auto [k,a,b,c,d,o]:carry)", "        for (int& z:q.mix)",
    )
    compare(
        "for (int ki=0;ki<R;++ki)", "        ++z.bank;",
        "for (auto [k,a,c,b,d,o]:cross)", "        clip(z);",
    )
    edit(
        "    assert(!step(-1));",
        r"""    assert(!step(-1));
    const auto first=verified, checked=roots;
    assert(unpaired==0);
    full_scan=true;
    verified=roots=unpaired=0;
    assert(!step(-1));
    assert(verified==first && roots==checked && unpaired==0);
    cout<<"complete pair scans: goal "<<goal<<", products "<<verified
        <<", roots "<<roots<<", without pair bound "<<unpaired<<"\n";""",
    )
    return source


def main():
    folder = Path(__file__).resolve().parent
    previous = folder.parents[1] / "research-round-31/matching/check_quarter.cpp"
    source = instrument(
        (folder / "check_general.cpp").read_text(encoding="utf-8"),
        previous.read_text(encoding="utf-8"),
    )
    with TemporaryDirectory() as name:
        driver = Path(name) / "products.cpp"
        driver.write_text(source, encoding="utf-8")
        exe = driver.with_suffix("")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, driver, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
