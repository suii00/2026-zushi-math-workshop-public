"""Generate, compile and resume kernel certificates for byte-packed periodic pass-Nim rows."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from math import gcd
import os
from pathlib import Path
import struct
import subprocess

HERE = Path(__file__).resolve().parent


def tree(values, var, base=0):
    def rec(lo,hi):
        if hi-lo == 1:
            return values[lo-base]
        mid = (lo+hi)//2
        return f"(if {var} < {mid} then {rec(lo,mid)} else {rec(mid,hi)})"
    return rec(base,base+len(values))


def join(proofs):
    if len(proofs) == 1:
        return proofs[0]
    mid = len(proofs)//2
    return f"(Checked.combine {join(proofs[:mid])} {join(proofs[mid:])})"


def archive(path,top):
    data = path.read_bytes()
    assert data[:8] == b"PASSRBIN"
    start = 8
    rows = []
    for a in range(top+1):
        i,t,p = struct.unpack_from("<III",data,start)
        assert i == a and p > 0
        start += 12
        offsets = struct.unpack_from(f"<{t+p}h",data,start)
        start += 2*(t+p)
        assert all(abs(d) <= a+1 and 0 <= 64+d < 256 for d in offsets)
        rows.append((t,p,bytes(64+d for d in offsets)))
    assert start == len(data)
    return rows


def save(path, contents):
    if not path.exists() or path.read_text() != contents:
        path.write_text(contents)


def sources(work,rows,batch):
    tops = []
    checks = []
    laws = []
    for a,(t,p,blob) in enumerate(rows):
        module = f"BlockRowData{a:02}"
        tops.append(module)
        digits = [hex(int.from_bytes(blob[i:i+128],"little")) for i in range(0,len(blob),128)]
        fns,names = [],[]
        for j in range(0,len(digits),32):
            name = f"word{a:02}b{j//32}"
            names.append(name+" n")
            fns.append(f"private def {name} (n : Nat) : Nat := {tree(digits[j:j+32],'n',j)}")
        name = f"row{a:02}"
        fns.append(f"def {name} : Row := ⟨{t}, {p}, fun n => {tree(names,'(n/32)')}⟩")
        save(work/(module+".lean"), "import BlockRows\nnamespace PassNim.FixedRows.Blocks\n"+
             "\n".join(fns)+"\nend PassNim.FixedRows.Blocks\n")
    save(work/"BlockRowsData.lean","\n".join(f"import {m}" for m in tops)+
         "\nnamespace PassNim.FixedRows.Blocks\ndef row (a : Nat) : Row := "+
         tree([f"row{i:02}" for i in range(len(rows))],"a")+
         "\ndef f (a b : Nat) : Nat := (row a).value b\nend PassNim.FixedRows.Blocks\n")
    for a in range(len(rows)):
        cut = max(64,max(t for t,p,blob in rows[:a+1]))
        phase = 1 << a.bit_length()
        for t,p,blob in rows[:a+1]:
            phase = phase*p//gcd(phase,p)
        stop = cut+a+1+phase
        group = []
        for lo in range(0,stop,batch):
            hi = min(lo+batch,stop)
            module = f"BlockCheck{a:02}x{lo:06}"
            parts = []
            source = ["import BlockRowsData","namespace PassNim.FixedRows.Blocks",
                      "set_option maxRecDepth 100000","set_option maxHeartbeats 0"]
            for x in range(lo,hi,64):
                y = min(x+64,hi)
                parts.append(f"piece{x}")
                source.append(f"private theorem piece{x} : Checked (test f {a} {a+1}) {x} {y} := "
                              f"checked_chunk {x} {y-x} (by decide +kernel)")
            source.append(f"theorem check{a:02}x{lo:06} : Checked (test f {a} {a+1}) {lo} {hi} := {join(parts)}")
            source.append("end PassNim.FixedRows.Blocks")
            save(work/(module+".lean"),"\n".join(source)+"\n")
            group.append(module)
            checks.append((a,lo,module))
        module = f"BlockLaw{a:02}"
        laws.append(module)
        proof = join(["check"+m[len("BlockCheck"):] for m in group])
        save(work/(module+".lean"),"\n".join("import "+m for m in group)+
             f"\nnamespace PassNim.FixedRows.Blocks\ntheorem law{a:02} : Law f {a} :=\n"+
             f"  law_of_checks (cut := {cut}) (p := {phase}) (r := {a+1}) (by decide) (by decide)\n"+
             "    (shifts (rows := row) (by decide) (by decide +kernel))\n"+
             f"    (xor_shift (h := {a.bit_length()}) (by decide) (by decide)) {proof}\n"+
             "end PassNim.FixedRows.Blocks\n")
    top = len(rows)-1
    final = f"BlockGame{top}"
    lines = ["import "+m for m in laws]+["namespace PassNim.FixedRows.Blocks",
             f"theorem game (a b c : Nat) (ha : a ≤ {top}) : Losing true a b c ↔ f a b = c := by",
             f"  apply losing_iff_value (top := {top}) _ a b c ha","  intro i hi"]
    for i in range(top+1):
        lines += [f"  by_cases h : i={i}",f"  · subst i; exact law{i:02}"]
    lines += ["  omega","#print axioms game","end PassNim.FixedRows.Blocks"]
    save(work/(final+".lean"),"\n".join(lines)+"\n")
    return tops,checks,laws,final


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work",type=Path)
    parser.add_argument("--top",type=int,default=37,choices=range(38))
    parser.add_argument("--batch",type=int,default=512)
    parser.add_argument("--jobs",type=int,default=4)
    parser.add_argument("--stage",choices=("data","checks","final","all"),default="all")
    parser.add_argument("--rows",nargs=2,type=int)
    parser.add_argument("--columns",nargs=2,type=int)
    args = parser.parse_args()
    if args.batch < 1 or args.jobs < 1:
        parser.error("positive batch and job counts required")
    work = args.work.resolve()
    work.mkdir(parents=True,exist_ok=True)
    rows = archive(work/"rows.bin",args.top)
    foundation = next((Path(d)/"PeriodicRows.olean" for d in os.environ.get("LEAN_PATH","").split(os.pathsep)
                       if (Path(d)/"PeriodicRows.olean").is_file()),None)
    if not foundation:
        parser.error("add the verified PeriodicRows.olean to LEAN_PATH")
    version = subprocess.check_output(["lean","--version"],text=True).strip()
    deps = [Path(__file__),HERE/"BlockRows.lean",work/"rows.bin",foundation]
    stamp = "\n".join([version,str(args.batch),*(sha256(p.read_bytes()).hexdigest() for p in deps)])
    identity = work/"block-inputs"
    if identity.exists() and identity.read_text() != stamp:
        parser.error("build inputs changed; use a new build directory")
    identity.write_text(stamp)
    tops,checks,laws,final = sources(work,rows,args.batch)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(work)+os.pathsep+env.get("LEAN_PATH","")
    def build(name):
        src = work/(name+".lean")
        out = work/(name+".olean")
        receipt = work/(name+".checked")
        sh = sha256(src.read_bytes()).hexdigest()
        if receipt.exists() and out.exists() and receipt.read_text()==sh+" "+sha256(out.read_bytes()).hexdigest():
            return
        proc = subprocess.run(["lean","-j1","-M","5000","-o",out.name,src.name],cwd=work,env=env,
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if proc.returncode or "sorry" in proc.stdout:
            raise RuntimeError(f"{name}: {proc.stdout}")
        print(name,proc.stdout.strip(),flush=True)
        receipt.write_text(sh+" "+sha256(out.read_bytes()).hexdigest())
    with ThreadPoolExecutor(args.jobs) as pool:
        if args.stage in ("all","data"):
            save(work/"BlockRows.lean",(HERE/"BlockRows.lean").read_text())
            build("BlockRows")
            list(pool.map(build,tops))
            build("BlockRowsData")
        if args.stage in ("all","checks"):
            lo,hi = args.rows or (0,args.top+1)
            left,right = args.columns or (0,1<<32)
            list(pool.map(build,[name for a,x,name in checks if lo<=a<hi and left<=x<right]))
        if args.stage in ("all","final"):
            list(pool.map(build,laws))
            build(final)


if __name__=="__main__":
    main()
