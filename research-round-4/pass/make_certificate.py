"""Generate a kernel-checkable box of both pass-Nim completion tables."""
from pathlib import Path
import argparse


def pass_table(n):
    cols = [0]*n
    table = []
    for a in range(n):
        used = 0
        row = []
        for b in range(n):
            blocked = cols[b] | used
            if a or b:
                blocked |= 1 << (a ^ b)
            bit = (blocked + 1) & ~blocked
            row.append(bit.bit_length()-1)
            cols[b] |= bit
            used |= bit
        table.append(row)
    return table


def pack(values, width):
    return sum(v << (width*i) for i, v in enumerate(values))


def balanced(rows, name, start=0):
    if len(rows) == 1:
        return hex(rows[0])
    split = len(rows)//2
    return (f'(if {name} < {start+split} then {balanced(rows[:split],name,start)}'
            f' else {balanced(rows[split:],name,start+split)})')


def certify_range(names):
    if len(names)==1:
        return names[0]
    mid = len(names)//2
    return f'(Checked.combine {certify_range(names[:mid])} {certify_range(names[mid:])})'


def header(module):
    return f'import {module}\nnamespace PassNim\nset_option maxRecDepth 500000\nset_option maxHeartbeats 0\n'


def generate(work, n):
    work.mkdir(parents=True, exist_ok=True)
    table = pass_table(n)
    mask_bits = max(max(map(max, table))+1, 1<<((n-1).bit_length()))
    value_bits = mask_bits.bit_length()
    rows = [pack(row,value_bits) for row in table]
    code=header('PassCertificate') + f'def passRows (a : Nat) : Nat :=\n{balanced(rows,"a")}\n'
    for name, normal in [('plainMasks',True),('passMasks',False)]:
        rows = []
        for a in range(n):
            used=0
            anchors=[]
            for b in range(n+1):
                if b%8==0:
                    anchors.append(used)
                if b<n:
                    used |= 1 << ((a ^ b) if normal else table[a][b])
            rows.append(pack(anchors,mask_bits))
        code += f'def {name} (a : Nat) : Nat :=\n{balanced(rows,"a")}\n'
    code += (f'def data : Certificate := ofPacked passRows (fun p => if p then passMasks else plainMasks) '
             f'{value_bits} {mask_bits}\nend PassNim\n')
    (work/'PassData.lean').write_text(code)
    blocks = []
    for lo in range(0,n,4):
        hi=min(n,lo+4)
        name=f'GameRows{lo:03}'
        code=header('PassData')
        leaves=[]
        for a in range(lo,hi):
            leaf=f'row{a}'
            code+=f'private theorem {leaf} : rowCheck data {n} {a} = true := by decide +kernel\n'
            leaves.append(f'(Checked.single {a} {leaf})')
        code+=f'theorem rows{lo} : Checked (rowCheck data {n}) {lo} {hi} := {certify_range(leaves)}\nend PassNim\n'
        (work/(name+'.lean')).write_text(code)
        blocks.append((name,f'rows{lo}'))
    code=''.join(f'import {name}\n' for name,_ in blocks)+'namespace PassNim\n'
    code+=(f'theorem completeTable : Valid data {n} := valid_of_checked '
           f'{certify_range([thm for _,thm in blocks])}\n'
           'theorem origin : data.value false 0 0 = 0 := by decide\n'
           '#print axioms completeTable\nend PassNim\n')
    (work/'GameBox.lean').write_text(code)
    return table


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path)
    parser.add_argument('--size',type=int,default=332)
    args=parser.parse_args()
    generate(args.directory,args.size)
