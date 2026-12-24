"""Certify arbitrary tails for each fixed head pair in a finite square of heads."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
from math import lcm
import os
from pathlib import Path
import shutil
import subprocess

from fixed_heads import fixed_row

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SOURCE = ROOT / "research-round-1/02-audit/open-math-os/GaleLowerBound.lean"


def generate(work, bound):
    rows = {(a,b):fixed_row(min(a,b),max(a,b)) for a in range(bound+1)
            for b in range(bound+1) if a+b}
    start = max([1] + [len(r.prefix) for r in rows.values()])
    period = lcm(*(len(r.cycle) for r in rows.values()))
    drift = 2*bound
    size = start+period+drift
    bits = size.bit_length()
    src = ["import PeriodicHeadCheck", "namespace Gale.FixedHeads.Exact",
           "open Gale.FixedHeads", "def packed (a b : Nat) : Nat := match a,b with"]
    for a in range(bound+1):
        for b in range(bound+1):
            row = rows.get((a,b))
            values = [c if row is None else row.value(c) for c in range(start+period)]
            assert all(0 <= v < 1 << bits for v in values)
            packed = sum(v << (bits*c) for c,v in enumerate(values))
            src.append(f"  | {a}, {b} => {hex(packed)}")
    src += ["  | _,_ => 0",f"def value := stored (fun a b c => (packed a b >>> ({bits}*c)) % {1<<bits}) {start} {period}",
            f"def k : Nat := {drift}",
            "def check (a b c : Nat) : Bool :=",
            "  (decide (c≤value a b c + k) && decide (value a b c≤c+k)) &&",
            "  (a+b==0 || (List.range (2*k+1)).all fun j => localCheck value a b c (c-k+j))",
            "end Gale.FixedHeads.Exact"]
    (work/"HeadData.lean").write_text("\n".join(src)+"\n")
    names = []
    for a in range(bound+1):
        for b in range(bound+1):
            name = f"Head{a}x{b}"
            names.append(name)
            (work/(name+".lean")).write_text(f"""import HeadData
namespace Gale.FixedHeads.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem cells{a}x{b} : ∀ c : Fin {size}, check {a} {b} c = true := by decide +kernel
end Gale.FixedHeads.Exact
""")
    src=[f"import {name}" for name in names]
    src += ["namespace Gale.FixedHeads.Exact","open Gale.FixedHeads","set_option maxHeartbeats 0",
            f"private theorem records (a b : Nat) (ha : a≤{bound}) (hb : b≤{bound}) (c : Fin {size}) :",
            "    check a b c = true := by", "  interval_cases a <;> interval_cases b"]
    src.extend(f"  · exact cells{a}x{b} c" for a in range(bound+1) for b in range(bound+1))
    src += [f"theorem all_heights (x : Pos) (ha : x.a≤{bound}) (hb : x.b≤{bound}) :",
            "    marked value x.a x.b x.c x.d = true ↔ Losing x := by",
            f"  apply periodic_sound value {start} {period} {drift} {bound} (by decide) (by decide) ?_ ?_ ?_ x ha hb",
            "  · intro a _ b _ c hc; exact stored_shift _ _ _ _ _ _ (by decide) hc",
            "  · intro a ha b hb c hc",
            "    have h := records a b ha hb ⟨c,by omega⟩", "    change check a b c = true at h",
            "    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h", "    exact h.1",
            "  · intro a ha b hb hpos c hc d hd near",
            "    have h := records a b ha hb ⟨c,hc⟩","    change check a b c = true at h",
            "    simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at h",
            "    have all := h.2.resolve_left (by omega)",
            "    unfold inBand at near","    have j := all (d-(c-k)) (by unfold k; omega)",
            "    rw [show c-k+(d-(c-k))=d by unfold k; omega] at j","    exact j",
            "#print axioms all_heights","end Gale.FixedHeads.Exact"]
    (work/"CertifiedHeads.lean").write_text("\n".join(src)+"\n")
    return start, period, size, names


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work",type=Path)
    p.add_argument("--bound",type=int,default=7,choices=range(1,9))
    p.add_argument("--jobs",type=int,default=3)
    args=p.parse_args()
    work=args.work.resolve()
    if ROOT==work or ROOT in work.parents or args.jobs<1:
        p.error("use an external work directory and a positive job count")
    work.mkdir(parents=True,exist_ok=True)
    # The induction alternative was renamed between Lean 4.35 and 4.37.
    original=SOURCE.read_text()
    assert original.count("| h n ih =>")==1
    (work/"GaleLowerBound.lean").write_text(original.replace("| h n ih =>","| ind n ih =>"))
    for module in ("FixedHeadSound","PeriodicHeadCheck"):
        shutil.copyfile(HERE/(module+".lean"),work/(module+".lean"))
    start,period,size,names=generate(work,args.bound)
    env=os.environ.copy()
    env["LEAN_PATH"]=os.pathsep.join([str(work),env.get("LEAN_PATH","")])
    print(f"heads 0..{args.bound}; common start {start}, period {period}; checked tail indices 0..{size-1}",flush=True)
    version=subprocess.check_output(["lean","--version"],text=True).strip()
    print(version,flush=True)
    identity=hashlib.sha256(version.encode())
    for module in ("GaleLowerBound","FixedHeadSound","PeriodicHeadCheck","HeadData"):
        identity.update((work/(module+".lean")).read_bytes())
    def compile_module(name,cache=False):
        source=work/(name+".lean")
        out=work/(name+".olean")
        receipt=work/(name+".checked")
        # Only independent per-pair computations can be skipped on repeat.
        stamp=identity.copy()
        stamp.update(source.read_bytes())
        if cache and out.is_file() and receipt.is_file():
            expect=stamp.hexdigest()+" "+hashlib.sha256(out.read_bytes()).hexdigest()
            if receipt.read_text()==expect:
                return
        proc=subprocess.run(["lean","-j1","-o",out.name,source.name],cwd=work,env=env,
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if proc.returncode or "sorryAx" in proc.stdout or "declaration uses 'sorry'" in proc.stdout:
            raise RuntimeError(f"{name} failed: {proc.stdout}")
        if cache:
            receipt.write_text(stamp.hexdigest()+" "+hashlib.sha256(out.read_bytes()).hexdigest())
        if name in ("FixedHeadSound","PeriodicHeadCheck","CertifiedHeads"):
            print(proc.stdout.strip(),flush=True)
        if cache:
            print(name,"kernel exit 0",flush=True)
    for module in ("GaleLowerBound","FixedHeadSound","PeriodicHeadCheck","HeadData"):
        compile_module(module)
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(lambda name:compile_module(name,True),names))
    compile_module("CertifiedHeads")


if __name__=="__main__":
    main()
