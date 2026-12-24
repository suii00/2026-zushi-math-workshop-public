"""Generate all group checks and compile the general lower-bound theorem."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from itertools import groupby
from pathlib import Path
import argparse
import os
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT/'research-round-4/pass'))
from make_certificate import certify_range
from large_checks import intervals
from large_certificate import tree


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('previous',type=Path)
    parser.add_argument('work',type=Path)
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--stage',choices=['checks','theorem','all'],default='all')
    parser.add_argument('--rectangle',action='store_true',help='verify the round-9 rectangle')
    args=parser.parse_args()
    previous=args.previous.resolve()
    work=args.work.resolve()
    work.mkdir(parents=True,exist_ok=True)
    if not (previous/'LargeBound.olean').is_file():
        parser.error('previous directory must contain verified round-4 modules')
    env=dict(os.environ)
    env['LEAN_PATH']=os.pathsep.join([str(work),str(previous),env.get('LEAN_PATH','')])
    def compile(name):
        proc=subprocess.run(['lean','-j1','-M','3200','-o',name+'.olean',name+'.lean'],cwd=work,
                    env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if proc.returncode:
            raise RuntimeError(name+'\n'+proc.stdout)
        print(name,proc.stdout.strip(),flush=True)
    def definition(name,values):
        return f'def {name} (i : Nat) : Nat :=\n'+tree(list(map(hex,values)),'i')+'\n'
    if args.rectangle:
        rect=ROOT/'research-round-9/pass'
        sys.path.insert(0,str(rect))
        from rectangle import rectangles,pass_table
        masks=rectangles(pass_table(1024),16,128)
        pairs=[tuple(map(int,row.split())) for row in (rect/'rect-codes.tsv').read_text().splitlines()]
        rows=[(k,q,masks.get(q,0)) for k,q in pairs]
        groups,count,bound=577,3674,140213
        definition_module,check,lemma='RectProfiles','rectCheck','rectangle_bound'
    else:
        import gzip
        with gzip.open(ROOT/'research-round-7/pass/groups.tsv.gz','rt') as f:
            rows=[(int(k),int(q),int(v,16)) for k,q,v in (line.split() for line in f)]
        groups,count,bound=532,3236,139820
        definition_module,check,lemma='MultiProfiles','replacementCheck','replacement_bound'
    ids=[k for k,_ in groupby(k for k,_,_ in rows)]
    idx={k:i for i,k in enumerate(ids)}
    assert len(ids)==groups and len(rows)==count and ids==sorted(set(ids))
    assert all((a[0],a[2])<(b[0],b[2]) for a,b in zip(rows,rows[1:]))
    modules=[]
    names=[]
    for i in range(0,count,24):
        name=f'GroupChunk{i}'
        modules.append(name);names.append(f'replacement_{i}')
        if args.stage != 'theorem':
            stop=min(i+24,count)
            source,proof=intervals(f'{check} chosen {groups} {count}',i,stop,3,'cells')
            (work/(name+'.lean')).write_text('import GroupData\nnamespace PassNim.Large\n'
                'set_option maxHeartbeats 0\nset_option maxRecDepth 500000\n'
                'set_option exponentiation.threshold 8192\n'+source+
                f'theorem replacement_{i} : Checked ({check} chosen {groups} {count}) {i} {stop} := {proof}\nend PassNim.Large\n')
    if args.stage!='theorem':
        shutil.copyfile(HERE/'MultiProfiles.lean',work/'MultiProfiles.lean')
        compile('MultiProfiles')
        if args.rectangle:
            shutil.copyfile(rect/'RectProfiles.lean',work/'RectProfiles.lean')
            compile('RectProfiles')
        data=definition('groupOwner',ids)+definition('whichGroup',[idx[k] for k,q,v in rows])
        data+=definition('newCode',[q for k,q,v in rows])+definition('newValue',[v for k,q,v in rows])
        (work/'GroupData.lean').write_text(f'import {definition_module}\nnamespace PassNim.Large\nset_option maxHeartbeats 1000000\n'+data+
                'def chosen : Replacement := ⟨whichGroup,groupOwner,newCode,newValue⟩\nend PassNim.Large\n')
        compile('GroupData')
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futures=[pool.submit(compile,n) for n in modules]
            for f in as_completed(futures): f.result()
    if args.stage!='checks':
        shutil.copyfile(HERE/'MultiBound.lean',work/'MultiBound.lean')
        compile('MultiBound')
        proof_module='MultiBound'
        if args.rectangle:
            shutil.copyfile(rect/'RectBound.lean',work/'RectBound.lean')
            compile('RectBound')
            proof_module='RectBound'
        name=f'State{bound}'
        (work/(name+'.lean')).write_text(f'import {proof_module}\n'+''.join('import '+n+'\n' for n in modules)+
            f'namespace PassNim.Large\ntheorem replacementComplete : Checked ({check} chosen {groups} {count}) 0 {count} := '+
            certify_range(names)+'\n'+
            f'theorem bound{bound} (m : Machine) [Fintype m.State] (h : Correct m) : {bound} ≤ Fintype.card m.State := by\n'+
            f'  have e := {lemma} replacementComplete m h\n  omega\n#print axioms bound{bound}\nend PassNim.Large\n')
        compile(name)


if __name__=='__main__':
    main()
