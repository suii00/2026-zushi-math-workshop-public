"""Portal.md. Add the E state to the existing 17-word verifier in a temporary file."""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


def extend(source):
    def edit(before, after):
        nonlocal source
        if source.count(before) != 1:
            raise ValueError("Check the base verifier near " + before)
        source = source.replace(before, after)

    edit("enum {A,B,Z,F,K,H,NA};", "enum {A,B,Z,F,K,H,E,NA};")
    edit("c==A || c==B || c==F", "c==A || c==B || c==F || c==E")
    edit(
        "put(A,square());",
        """put(A,square());
        assert(words[7]=="UC" && slots[2]==make_pair(1,7));
        Table exterior;
        exterior.fill(missing);
        exterior[1]=exterior[7]=-2;    // D and UC
        exterior[W]=exterior[W+2]=0;  // D + U and D + UC
        put(E,exterior);""",
    )
    edit(
        "{Z,F,B}}",
        "{Z,F,B},{E,B,E},{Z,E,Z},{Z,E,B},{Z,E,K},{K,E,K},{B,E,B}}",
    )
    edit("{Y,F,Y}}", "{Y,F,Y},{J,E,J},{Y,E,Y}}")
    edit("| A B Z F K H", "| A B Z F K H E")
    return source


def main():
    base = Path(__file__).resolve().parents[1] / "matching" / "check_quarter.cpp"
    with TemporaryDirectory() as name:
        driver = Path(name) / "portal.cpp"
        driver.write_text(extend(base.read_text(encoding="utf-8")), encoding="utf-8")
        exe = Path(name) / "portal"
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, driver, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
