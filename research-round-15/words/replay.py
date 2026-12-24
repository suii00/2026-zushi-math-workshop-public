"""Decode, hash and independently replay the width-35 certificate for the second fixed point."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

here=Path(__file__).resolve().parent
root=here.parents[1]
def run(cmd, **kw):
    return subprocess.run(cmd, check=True, **kw)
def digest(path):
    with path.open("rb") as f:
        h=hashlib.sha256()
        for chunk in iter(lambda:f.read(1048576),b""):h.update(chunk)
    return h.hexdigest()

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel",action="store_true")
    args=parser.parse_args()
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        graph,cert,cpp,checker,rows=(work/k for k in ("graph","cert","check.cpp","checker","rows"))
        run([sys.executable,root/"research-round-1/05-08/width_graph.py","2",graph])
        assert digest(graph)=="9afb3ca1772064c226feac85857deeb5c18481df61995cb0d9c6d4d7d9f84a78"
        packed=here/"35b.delta.gz"
        assert digest(packed)=="227330d523a6a3f35522b8926a8225ab30925ef524090c65fa271690b8abed02"
        run([sys.executable,root/"research-round-9/words/pack_cuts.py","unpack",packed,cert])
        assert digest(cert)=="2a31ffafb6daecdd468d6645481b6de7409722f20280baf7460f2c8cac76edd3"
        r6=root/"research-round-6/shuffle"
        shutil.copy(r6/"check_cuts.cpp",cpp)
        run(["patch","-s",cpp,root/"research-round-7/words/wide-check.patch"])
        run([os.environ.get("CXX","c++"),"-O3","-std=c++17",cpp,"-o",checker])
        extra=["5",rows] if args.kernel else []
        out=subprocess.check_output([checker,graph,"35",cert,*extra],text=True)
        print(out,end="",flush=True)
        assert out==(here/"35b-check.log").read_text()
        if args.kernel:
            run([sys.executable,r6/"kernel_edges.py",graph,rows,work/"Arc35B.lean","35","4"])
            shutil.copy(r6/"LeanCutCheck.lean",work/"LeanCutCheck.lean")
            env=dict(os.environ,LEAN_PATH=tmp)
            for m in ("LeanCutCheck","Arc35B"):
                run(["lean","-j1","-o",m+".olean",m+".lean"],cwd=work,env=env)
            run(["leanchecker","Arc35B"],cwd=work,env=env)
            print("Arc35B source SHA-256",digest(work/"Arc35B.lean"))
if __name__=="__main__":
    main()
