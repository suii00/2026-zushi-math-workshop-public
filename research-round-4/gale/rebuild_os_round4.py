"""Validate the public ZIP and rebuild the B=15 theorem from the unchanged Lean sources."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / 'gale-round4.zip'
SHA = '4cc7365ed09a54cb1531bb144956c5bf42940db93a595dec36de088e1c63d8c5'
BASE = 'lean/problem02-gale-lower-bound/'
R4 = BASE + 'round4/'
MANIFEST = R4 + 'ZIP-MANIFEST.sha256'


def audit(z):
    digest = sha256(ARCHIVE.read_bytes()).hexdigest()
    if digest != SHA:
        raise ValueError("Unexpected archive hash")
    names = z.namelist()
    if len(set(names)) != len(names) or z.testzip() is not None:
        raise ValueError("Duplicate entry or CRC failure")
    if not all(name.startswith(BASE) and '..' not in PurePosixPath(name).parts for name in names):
        raise ValueError("Unexpected archive path")
    checked = set()
    for line in z.read(MANIFEST).decode().splitlines():
        expected, name = line.split('  ', 1)
        if name in checked or sha256(z.read(name)).hexdigest() != expected:
            raise ValueError(f"Invalid manifest entry: {name}")
        checked.add(name)
    if checked != set(names)-{MANIFEST}:
        raise ValueError("Manifest does not cover the ZIP payload")
    # source/SHA256SUMS records two external originals, not members of this ZIP.
    print(f'Public ZIP {digest}; {ARCHIVE.stat().st_size} bytes; all {len(names)} CRCs pass.', flush=True)
    print(f'{len(checked)} manifest payload hashes match.', flush=True)
    print('Uncompressed bytes:', sum(i.file_size for i in z.infolist()), flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--audit-only',action='store_true')
    p.add_argument('--crosscheck-local',action='store_true',
                   help='also verify the OS row array against the local B=23 bitmask theorem')
    args=p.parse_args()
    if args.jobs<1:p.error('--jobs must be positive')
    with ZipFile(ARCHIVE) as z, TemporaryDirectory(prefix='gale-os-round4-') as temp:
        audit(z)
        if args.audit_only:return
        out=Path(temp)
        version=subprocess.check_output(['lean','--version'],text=True).strip()
        assert 'version 4.35.0,' in version
        print(version, flush=True)
        env=os.environ.copy()
        deps=[str(Path(d).resolve()) for d in env.get('LEAN_PATH','').split(os.pathsep) if d]
        env['LEAN_PATH']=os.pathsep.join([temp]+deps)
        batches=[['GaleLowerBound'],['round3/GaleSort'],['round4/RowCertificate'],
                 ['round4/RowArray15','round4/RowSlice'],['round4/RowTile'],
                 [f'round4/RowTile15_{a:02}_{b:02}' for a in range(16) for b in range(16)],
                 [f'round4/RowSlice15_{a:02}' for a in range(16)],['round4/RowAssembled15']]
        names=[name for batch in batches for name in batch]
        for module in names:
            (out/(Path(module).name+'.lean')).write_bytes(z.read(BASE+module+'.lean'))
        def compile_one(module):
            name=Path(module).name
            cmd=['lean','-j1','-o',name+'.olean',name+'.lean']
            r=subprocess.run(cmd,cwd=out,env=env,text=True,capture_output=True)
            msg=r.stdout+r.stderr
            if r.returncode or 'sorryAx' in msg or "declaration uses 'sorry'" in msg:
                raise RuntimeError(f'{module} exit {r.returncode}\n{msg}')
            return '$ '+' '.join(cmd)+'\n'+msg+'exit 0'
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for batch in batches:
                for result in pool.map(compile_one,batch):print(result,flush=True)
            print(f'All {len(names)} modules for Gale.rowData15_correct rebuilt from sources.',flush=True)
            if args.crosscheck_local:
                local=HERE/'clique'
                sys.path.insert(0,str(local))
                from generate import generate
                for name in ('BoxMasks','MaskCheck'):
                    (out/(name+'.lean')).write_bytes((local/(name+'.lean')).read_bytes())
                slices,pairs=generate(out)
                (out/'OSRowCrosscheck.lean').write_bytes((HERE/'OSRowCrosscheck.lean').read_bytes())
                for batch in (['MaskCheck'],['BoxMasks','CliqueData'],['CliquePairs'],
                              slices+pairs,['CliqueBound'],['OSRowCrosscheck']):
                    for result in pool.map(compile_one,batch):print(result,flush=True)

if __name__=='__main__':main()
