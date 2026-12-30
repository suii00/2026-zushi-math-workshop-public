"""Arms.md. Count matched components entered at the barrier vertex."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_reserve import source as reserve


def source():
    code = reserve()
    # If the child w is occupied, the pair contributes 4-2. Otherwise
    # it contributes -2. The calling convention subtracts the costs.
    old = "if (c==I) { put(A,z); put(D,z); }"
    if code.count(old) != 1:
        raise ValueError("Expected one rule for a forward edge")
    return code.replace(old, "if (c==I) { put(A,z); put(D,p.close(l,m,-2,2)); }")


def main():
    with TemporaryDirectory() as directory:
        path = Path(directory) / "forward.cpp"
        path.write_text(source(), encoding="utf-8")
        exe = path.with_suffix("")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, path, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
