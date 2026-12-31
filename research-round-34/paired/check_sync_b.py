"""Apply the three-exit certificate in the table counting matched large components."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from check_sync import collect, cover

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "research-round-33/pairs"))
from check_arms import source as arms


def source():
    code = arms()
    at = "put(O,w);"
    assert code.count(at) == 1
    return code.replace(at, at + """
        assert(words[1]=="D" && words[2]=="U" && words[7]=="UC" &&
               words[8]=="UD" && words[9]=="UL" && words[3]=="DC" && words[4]=="DD");
        Table prof;
        prof.fill(missing);
        prof[1]=prof[2]=prof[7]=0;
        clip(prof);
        put(X,prof);""")


def main():
    assert __debug__
    with TemporaryDirectory() as temp:
        cover(collect(Path(temp), "matched", source(), "E"))


if __name__ == "__main__":
    main()
