"""Build a Lean kernel certificate for every compressed six-heap recurrence."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,subprocess,os
from concurrent.futures import ThreadPoolExecutor
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'research-round-7/games'))
from diagonal import tables,slices

def build(bmax,onset,period,width,jobs):
    keys=slices(bmax);limit=onset+period+width+1; arrays=tables(bmax,limit)
    enc=[]
    for key in keys:
        val=0
        for low in range(onset+period):
            for offset in range(2*width+1):
                d=(offset+1)//2
                u=low+(d if offset%2 else 0);v=low+(0 if offset%2 else d)
                bit=7*(low*(2*width+1)+offset)
                val|=arrays[key][u*(limit+1)+v]<<bit
        enc.append(val)
    template=(ROOT/'research-round-3/games/01/Finite.lean.in').read_text()
    src='import Std\nnamespace Six\nset_option maxRecDepth 250000\nset_option maxHeartbeats 0\n'
    src+='def packed : Array Nat := #[\n'+',\n'.join(map(hex,enc))+']\n'
    src+=f'''def label (a b c u e v : Nat) : Nat :=
  let low := min u v
  let m := if low < {onset} then low else {onset} + (low-{onset})%{period}
  let offset := if u>v then 2*(min {width} (u-v))-1 else 2*(min {width} (v-u))
  let row := packed[((a*{bmax+1}+b)*2+c)*4+e]?.getD 0
  (row >>> (7*(m*{2*width+1}+offset))) % 128
'''
    src+=template[template.index('def valid'):template.index('def slab')]
    src+=f'''def slab (a b c e : Nat) : Bool :=
  (List.range {onset+period+1}).all fun h =>
    ((List.range {width+2}).all fun d => valid a b c (h+d) e h) &&
    ((List.range {width+1}).all fun d => valid a b c h e (h+d+1))
end Six
'''
    with TemporaryDirectory(prefix='six-slabs-') as tmp:
        dest=Path(tmp);env=dict(os.environ,LEAN_PATH=tmp+os.pathsep+os.environ.get('LEAN_PATH',''))
        def compile(key,text):
            path=dest/(key+'.lean');path.write_text(text)
            ret=subprocess.run(['lean','-j1','-o',key+'.olean',path.name],cwd=dest,env=env,capture_output=True,text=True)
            if ret.returncode:raise RuntimeError(key+ret.stdout+ret.stderr)
            if ret.stdout.strip():print(ret.stdout.strip(),flush=True)
        compile('Data',src)
        names=[]
        def block(num):
            group=keys[4*num:4*num+4]
            decls=['theorem checked_'+'_'.join(map(str,g))+' : slab '+' '.join(map(str,g))+' = true := by decide +kernel' for g in group]
            compile('Block'+str(num),'import Data\nnamespace Six\nset_option maxRecDepth 250000\nset_option maxHeartbeats 0\n'+'\n'.join(decls)+'\nend Six\n')
            print('checked',group[0][:3],flush=True)
        nblocks=len(keys)//4
        with ThreadPoolExecutor(max_workers=jobs) as pool:list(pool.map(block,range(nblocks)))
        # Each finite conjunct is one slab theorem: all kernel-checked, not a trust in counts.
        declarations=['checked_'+'_'.join(map(str,g)) for g in keys]
        statement=' ∧ '.join('slab '+' '.join(map(str,g))+' = true' for g in keys)
        term='⟨'+', '.join(declarations)+'⟩'
        compile('All',''.join(f'import Block{i}\n' for i in range(nblocks))+'namespace Six\nset_option maxRecDepth 250000\ntheorem complete : '+statement+' := '+term+'\n#print axioms complete\nend Six')
if __name__=='__main__':
    q=argparse.ArgumentParser();q.add_argument('b',type=int);q.add_argument('onset',type=int);q.add_argument('period',type=int);q.add_argument('width',type=int);q.add_argument('--jobs',type=int,default=2);a=q.parse_args()
    build(a.b,a.onset,a.period,a.width,a.jobs)
