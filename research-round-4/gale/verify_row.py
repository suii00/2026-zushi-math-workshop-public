"""Rebuild the game and two row lemmas using the archived source and Mathlib v4.35."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
ROUND3=HERE.parents[1]/'research-round-3/gale'


def main():
    with ZipFile(ROUND3/'gale-round3-final.zip') as archive:
        game=archive.read('lean/problem02-gale-lower-bound/GaleLowerBound.lean')
    assert sha256(game).hexdigest()=='d820e94a81614796c8043269d2d9e51c83f3e1a5c9629dd84db51c00cf8e5504'
    with TemporaryDirectory() as folder:
        out=Path(folder); env=os.environ.copy()
        libs=[str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
        env['LEAN_PATH']=os.pathsep.join([folder]+libs)
        subprocess.run(['lean','--version'],check=True,env=env)
        inputs={'GaleLowerBound':game,'SparseCompletion':(ROUND3/'completion/SparseCompletion.lean').read_bytes(),
                'RowExistence':(HERE/'RowExistence.lean').read_bytes(), 'RowBand':(HERE/'RowBand.lean').read_bytes(),
                'Boundary':(HERE/'Boundary.lean').read_bytes()}
        for name,b in inputs.items():
            (out/(name+'.lean')).write_bytes(b)
            cmd=['lean','-j1','-o',name+'.olean',name+'.lean']
            print('$',' '.join(cmd),flush=True)
            result=subprocess.run(cmd,cwd=out,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            print(result.stdout,end='',flush=True); result.check_returncode()
            if 'sorryAx' in result.stdout or "declaration uses 'sorry'" in result.stdout:
                raise RuntimeError('Unclosed proof')
        print('exit 0; rebuilt game, sparse-row theorem and bounded-completion existence.')

if __name__=='__main__':main()
