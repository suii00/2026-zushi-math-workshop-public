"""Build the 755-way certified refinement against the previous round's Lean modules."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from four_columns import pass_table, signatures
from make_certificate import certify_range
from large_checks import intervals
from large_certificate import tree


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("previous", type=Path, help="built directory from round 4 verify_large.py")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    codes = [int(line) for line in (here/"zero_class.txt").read_text().splitlines()]
    masks = signatures(pass_table(1024),4)
    values = [masks.get(q,0) for q in codes]
    assert len(values)==755 and sorted(set(values))==values
    previous = args.previous.resolve()
    assert (previous/"LargeBound.olean").is_file()
    with TemporaryDirectory(prefix="zushi-fourth-") as tmp:
        work = Path(tmp)
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join([tmp,str(previous),env.get("LEAN_PATH","")])
        def compile_module(name):
            res = subprocess.run(["lean","-j1","-M","3500","-o",name+".olean",name+".lean"],
                                 cwd=work,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if res.returncode:
                raise RuntimeError(name+"\n"+res.stdout)
            print(name,res.stdout.strip(),flush=True)
        shutil.copyfile(here/"FourRefinement.lean",work/"FourRefinement.lean")
        compile_module("FourRefinement")
        defs = "".join(f"def {name} (i : Nat) : Nat :=\n"+tree(list(map(hex,nums)),"i")+"\n"
                       for name,nums in (("codes",codes),("values",values)))
        (work/"ZeroData.lean").write_text("import FourRefinement\nnamespace PassNim.Large\n"+defs+
                "def fourth : Fourth := ⟨codes,values⟩\nend PassNim.Large\n")
        compile_module("ZeroData")
        modules, pieces = [], []
        for i in range(0,len(codes),24):
            end = min(i+24,len(codes))
            name, theorem = f"ZeroChunk{i}", f"chunk{i}"
            source, proof = intervals("fourthCheck fourth 755",i,end,3,"cells")
            (work/(name+".lean")).write_text("import ZeroData\nnamespace PassNim.Large\n"
                    "set_option maxHeartbeats 0\nset_option maxRecDepth 500000\n"+source+
                    f"theorem {theorem} : Checked (fourthCheck fourth 755) {i} {end} := {proof}\nend PassNim.Large\n")
            modules.append(name)
            pieces.append(theorem)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(compile_module,modules))
        (work/"NewBound.lean").write_text("".join("import "+name+"\n" for name in modules)+
              "namespace PassNim.Large\n"
              "theorem fourthComplete : Checked (fourthCheck fourth 755) 0 755 := "+
              certify_range(pieces)+"\n"
              "theorem bound137870 (m : Machine) [Fintype m.State] (hm : Correct m) : "
              "137870 ≤ Fintype.card m.State := refined_state_bound fourthComplete m hm\n"
              "#print axioms bound137870\nend PassNim.Large\n")
        compile_module("NewBound")


if __name__ == "__main__":
    main()
