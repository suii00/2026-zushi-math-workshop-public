"""Reconstruct both source graphs and independently check the saved width-31 cuts."""
import argparse
import gzip
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from kernel_edges import build as generate_edge_propositions


HERE = Path(__file__).resolve().parent
ORIGINAL = HERE.parents[1] / "research-round-1" / "05-08"
GRAPH_DIGESTS = (
    "5da1cf0be7de1d0ba62b40463477e08c35f3a360d98567998a1cb64047322b0c",
    "9afb3ca1772064c226feac85857deeb5c18481df61995cb0d9c6d4d7d9f84a78",
)


def run(args, **kwargs):
    return subprocess.run(args, check=True, capture_output=True, text=True, **kwargs).stdout.strip()


def expect_rejection(args, reason):
    result = subprocess.run(args, capture_output=True, text=True)
    if result.returncode != 1 or reason not in result.stderr:
        raise RuntimeError(f"unexpected rejection result: {result!r}")
    print(result.stderr.strip(), flush=True)


def small_checks(work, checker, generator, graph):
    small = work / "width7.txt"
    print(run([generator, graph, "7", "16", small]), flush=True)
    print(run([checker, graph, "7", small]), flush=True)
    lines = small.read_text().splitlines()
    vertex, count = map(int, lines[1].split())
    lines[1] = f"{vertex} {count-1}"
    del lines[2]
    small.write_text("\n".join(lines)+"\n")
    expect_rejection([checker, graph, "7", small], f"missing feasible word at cut {vertex}")

    toy_graph, toy_cert = work / "toy-graph", work / "toy-cert"
    toy_graph.write_text("1 2\n0 0 0 0\n0 0 1 0\n")
    toy_cert.write_text("fifo-cuts-v1 1 1\n0 2\n4\n5\n")
    expect_rejection([checker, toy_graph, "1", toy_cert], "reachable pop to empty")
    toy_graph.write_text("1 1\n0 0 0 0\n")
    toy_cert.write_text("fifo-cuts-v1 1 1\n")
    expect_rejection([checker, toy_graph, "1", toy_cert], "uncovered directed cycle")

def kernel_check(work, checker, generator, graph, index, width31, env):
    small=work / "kernel-width7.txt"
    run([generator, graph, "7", "16", small])
    for width,depth,cert in [(7,7,small),(31,4,width31)]:
        rows=work / "kernel-rows"
        run([checker, graph, str(width), cert, str(min(width,depth+1)), rows])
        module=f"Graph{index}Width{width}"
        source=work / (module+".lean")
        generate_edge_propositions(graph,rows,source,width,depth)
        digest=hashlib.sha256(source.read_bytes()).hexdigest()
        print(f"graph{index} width={width} target_depth={depth} Lean source SHA-256={digest}",flush=True)
        print(run(["lean","-j","1","-o",module+".olean",source.name],cwd=work,env=env),flush=True)
        print(run(["leanchecker","-v",module],cwd=work,env=env),flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true",
                        help="rerun the forward searches and compare uncompressed certificates")
    parser.add_argument("--kernel", action="store_true",
                        help="Lean 4.35.0: all width-seven checks and width-31 targets of length at most four")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="zushi-shuffle-replay-") as directory:
        work = Path(directory)
        checker, generator = work / "check", work / "generate"
        for source, binary in [(HERE / "check_cuts.cpp", checker),
                               (ORIGINAL / "width_check.cpp", generator)]:
            run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17", source, "-o", binary])
        lean_env=dict(os.environ,LEAN_PATH=str(work))
        if args.kernel:
            print(run(["lean","--version"]),flush=True)
            for module in ("LeanCutCheck","FIFOSoundness","DeadlineCheck"):
                shutil.copyfile(HERE / (module+".lean"),work / (module+".lean"))
                message=run(["lean","-o",module+".olean",module+".lean"],cwd=work,env=lean_env)
                if message:
                    print(message,flush=True)
            print(run(["leanchecker","-v","DeadlineCheck"],cwd=work,env=lean_env),flush=True)
        for index, digest in enumerate(GRAPH_DIGESTS, start=1):
            graph = work / f"graph{index}"
            run([sys.executable, ORIGINAL / "width_graph.py", str(index), graph])
            if hashlib.sha256(graph.read_bytes()).hexdigest() != digest:
                raise RuntimeError("source graph mismatch")
            if index == 1:
                small_checks(work, checker, generator, graph)
            cert = work / "width31.txt"
            with gzip.open(HERE / f"width31-{index}.txt.gz","rb") as src, cert.open("wb") as dst:
                shutil.copyfileobj(src, dst)
            report = run([checker, graph, "31", cert])
            print(f"graph{index} {report}", flush=True)
            if report != (HERE / f"check31-{index}.log").read_text().strip():
                raise RuntimeError("independent replay differs from recorded report")
            if args.regenerate:
                generated = work / "regenerated.txt"
                print(run([generator, graph, "31", "28", generated]), flush=True)
                if generated.read_bytes() != cert.read_bytes():
                    raise RuntimeError("forward search produced different cuts")
                print(f"graph{index} regenerated certificate identical", flush=True)
            if args.kernel:
                kernel_check(work, checker, generator, graph, index, cert, lean_env)


if __name__ == "__main__":
    main()
