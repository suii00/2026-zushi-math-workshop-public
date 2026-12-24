"""Generate the literal certificate, check its finite equations with the Lean kernel."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from odd_ray_check import build


def generate():
    labels=build()
    rows,slabs,names=[],[],[]
    for a,b,c,e in product(range(2),range(5),range(2),range(4)):
        packed=sum(labels[a,b,c,u,e,v] << (7*(21*u+v)) for u in range(21) for v in range(21))
        rows.append(hex(packed))
        name=f'slab_{a}_{b}_{c}_{e}'
        names.append(name)
        slabs.append(f'private theorem {name} : slab {a} {b} {c} {e} = true := by decide +kernel')
    template=(HERE/'Finite.lean.in').read_text()
    return (template.replace('@@TABLE@@','def packed : Array Nat := #[\n'+',\n'.join(rows)+']')
            .replace('@@SLABS@@','\n\n'.join(slabs)).replace('@@NAMES@@',', '.join(names)))


if __name__=='__main__':
    version=subprocess.check_output(['lean','--version'],text=True).strip()
    if 'version 4.35.0,' not in version: raise RuntimeError(version)
    print(version,flush=True)
    with TemporaryDirectory(prefix='cn-odd-kernel-') as tmp:
        target=Path(tmp)/'Finite.lean'
        target.write_text(generate())
        subprocess.run(['lean','-j1','-M','3000',target.name],cwd=tmp,check=True)
