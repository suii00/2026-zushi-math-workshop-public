"""Independently replay one saved cut certificate against its full factor graph."""
import argparse
import gzip
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
GRAPH=ROOT/'research-round-1/05-08/width_graph.py'
CHECKER=ROOT/'research-round-6/shuffle/check_cuts.cpp'
DIGEST=['5da1cf0be7de1d0ba62b40463477e08c35f3a360d98567998a1cb64047322b0c',
        '9afb3ca1772064c226feac85857deeb5c18481df61995cb0d9c6d4d7d9f84a78']


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('which',choices=('32a','32b','33a','33b'))
    parser.add_argument('--kernel',action='store_true', help='verify every graph edge into lengths at most 4 in Lean 4.35.0')
    args=parser.parse_args()
    w=int(args.which[:-1]);num=1 if args.which.endswith('a') else 2
    rnd=(7 if num==1 else 8) if w==32 else 9
    folder=ROOT/f'research-round-{rnd}/words'
    with TemporaryDirectory(prefix='shuffle-replay-') as tmp:
        temp=Path(tmp)
        graph=temp/'graph'
        subprocess.run([sys.executable,GRAPH,str(num),graph],check=True)
        assert sha256(graph.read_bytes()).hexdigest()==DIGEST[num-1]
        cpp=temp/'check.cpp'
        shutil.copy(CHECKER,cpp)
        subprocess.run(['patch','-s',cpp,HERE/'wide-check.patch'],check=True)
        checker=temp/'check'
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',cpp,'-o',checker],check=True)
        cert=temp/'cert.txt'
        if w==32:
            with gzip.open(folder/(args.which+'.txt.gz'),'rb') as f, cert.open('wb') as out:
                shutil.copyfileobj(f,out)
        else:
            subprocess.run([sys.executable,folder/'pack_cuts.py','unpack',folder/(args.which+'.delta.gz'),cert],check=True)
        rows=temp/'rows'
        more=['5',rows] if args.kernel else []
        result=subprocess.check_output([checker,graph,str(w),cert,*more],text=True)
        print(result,end='')
        assert result==(folder/(args.which+'-check.log')).read_text()
        if args.kernel:
            helpers=ROOT/'research-round-6/shuffle'
            name='Arc'+args.which.upper()
            subprocess.run([sys.executable,helpers/'kernel_edges.py',graph,rows,temp/(name+'.lean'),str(w),'4'],check=True)
            shutil.copy(helpers/'LeanCutCheck.lean',temp/'LeanCutCheck.lean')
            env=dict(os.environ, LEAN_PATH=str(temp))
            for mod in ('LeanCutCheck',name):
                subprocess.run(['lean','-j1','-o',mod+'.olean',mod+'.lean'],cwd=temp,env=env,check=True)
            subprocess.run(['leanchecker',name],env=env,cwd=temp,check=True)
            print(name,'Lean source SHA-256',sha256((temp/(name+'.lean')).read_bytes()).hexdigest())


if __name__=='__main__':
    main()
