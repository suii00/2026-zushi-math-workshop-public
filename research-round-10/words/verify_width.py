"""Replay a width-34 certificate using the checker independent of the generator."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
R6 = ROOT / "research-round-6/shuffle"
R7 = ROOT / "research-round-7/words"
CODEC = ROOT / "research-round-9/words/pack_cuts.py"
GRAPH_SHA = ("5da1cf0be7de1d0ba62b40463477e08c35f3a360d98567998a1cb64047322b0c",
             "9afb3ca1772064c226feac85857deeb5c18481df61995cb0d9c6d4d7d9f84a78")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("point", type=int, choices=(1, 2))
    ap.add_argument("--kernel", action="store_true")
    args = ap.parse_args()
    tag = "34a" if args.point == 1 else "34b"
    with TemporaryDirectory(prefix="fifo-34-") as tmp:
        work = Path(tmp)
        graph, text, rows = (work / name for name in ("graph", "cert", "rows"))
        subprocess.run([sys.executable, ROOT / "research-round-1/05-08/width_graph.py",
                        str(args.point), graph], check=True)
        assert sha256(graph.read_bytes()).hexdigest() == GRAPH_SHA[args.point - 1]
        cpp, checker = work / "check.cpp", work / "check"
        shutil.copy(R6 / "check_cuts.cpp", cpp)
        subprocess.run(["patch", "-s", cpp, R7 / "wide-check.patch"], check=True)
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                        cpp, "-o", checker], check=True)
        subprocess.run([sys.executable, CODEC, "unpack", HERE / (tag + ".delta.gz"), text],
                       check=True)
        more = ["5", rows] if args.kernel else []
        out = subprocess.check_output([checker, graph, "34", text, *more], text=True)
        print(out, end="", flush=True)
        assert out == (HERE / (tag + "-check.log")).read_text()
        if args.kernel:
            name = "Arc" + tag.upper()
            src = work / (name + ".lean")
            subprocess.run([sys.executable, R6 / "kernel_edges.py", graph, rows, src, "34", "4"],
                           check=True)
            shutil.copy(R6 / "LeanCutCheck.lean", work / "LeanCutCheck.lean")
            env = dict(os.environ, LEAN_PATH=tmp)
            for mod in ("LeanCutCheck", name):
                subprocess.run(["lean", "-j1", "-o", mod + ".olean", mod + ".lean"],
                               cwd=work, env=env, check=True)
            subprocess.run(["leanchecker", name], cwd=work, env=env, check=True)
            print(name, "Lean source SHA-256", sha256(src.read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
