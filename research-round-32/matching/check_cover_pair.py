"""CoverPair.md. Reweight the Quarter verifier and certify the paired bound."""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


def extend(source):
    def edit(old, new):
        nonlocal source
        if source.count(old) != 1:
            raise ValueError("Unexpected base verifier near " + old)
        source = source.replace(old, new)

    edit("array<string,17> words", "array<string,20> words")
    edit('"UCUC", "DUC"', '"UCUC", "DUC", "DDD", "DLL", "DLD"')
    edit("W=17, N=31", "W=20, N=34")
    edit(
        "changed|=single[A].store(i,g);",
        """Table unmatched=i;
        for (int k=0; k<N; ++k)
            if (unmatched[k]!=missing) unmatched[k]-=k<W ? 1 : 2;
        changed|=single[A].store(unmatched,g);""",
    )
    edit("return t[1]>=1 || t[2]>=-3 || t[W]>=-3;", "return t[W]>=-4;")
    edit(
        "if (c==A || c==B || c==F) assert(good(z));",
        """if (c==A || c==B || c==F) assert(good(z));
        if (c==B || c==F) assert(z[1]>=4 || z[2]>=-4);""",
    )
    return source


def main():
    base = Path(__file__).resolve().parents[2] / "research-round-31/matching/check_quarter.cpp"
    with TemporaryDirectory() as name:
        driver = Path(name) / "pair.cpp"
        driver.write_text(extend(base.read_text(encoding="utf-8")), encoding="utf-8")
        exe = Path(name) / "pair"
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, driver, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
