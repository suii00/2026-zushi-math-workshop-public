"""Rebuild the Gale 75-state theorem using lean 4.35.0 in an official Mathlib lake env."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile
from zipfile import ZipFile

from generate import generate

HERE=Path(__file__).resolve().parent
ARCHIVE=HERE.parents[2]/'research-round-3/gale/gale-round3-final.zip'
GAME_SHA='d820e94a81614796c8043269d2d9e51c83f3e1a5c9629dd84db51c00cf8e5504'


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=2)
    args=parser.parse_args()
    if args.jobs < 1:parser.error('--jobs must be positive')
    with ZipFile(ARCHIVE) as z:
        game=z.read('lean/problem02-gale-lower-bound/GaleLowerBound.lean')
    if sha256(game).hexdigest() != GAME_SHA:raise ValueError('Archived game SHA-256 mismatch')
    with tempfile.TemporaryDirectory(prefix='gale-clique-') as tmp:
        dest=Path(tmp)
        (dest/'GaleLowerBound.lean').write_bytes(game)
        for name in ('MaskCheck','BoxMasks'):
            (dest/(name+'.lean')).write_bytes((HERE/(name+'.lean')).read_bytes())
        slices,pairs=generate(dest)
        env=os.environ.copy()
        env['LEAN_PATH']=os.pathsep.join([tmp]+[str(Path(v).resolve()) for v in env.get('LEAN_PATH','').split(os.pathsep) if v])
        version=subprocess.check_output(['lean','--version'],text=True,env=env).strip()
        if 'version 4.35.0,' not in version:raise RuntimeError(version)
        print(version,flush=True)
        def build(name):
            args=['lean','-j1','-o',name+'.olean',name+'.lean']
            run=subprocess.run(args,cwd=dest,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if run.returncode or 'sorry' in run.stdout:
                raise RuntimeError(' '.join(args)+'\n'+run.stdout)
            return '$ '+' '.join(args)+'\n'+run.stdout+'exit 0'
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for batch in (['GaleLowerBound','MaskCheck'],['CliqueData','BoxMasks'],['CliquePairs'],slices+pairs,['CliqueBound']):
                for line in pool.map(build,batch):print(line,flush=True)


if __name__=='__main__':main()
