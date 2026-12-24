"""Generate the 137116 representatives and their adaptive continuation profiles."""
from collections import defaultdict
from make_certificate import balanced, certify_range, header, pack
from large_certificate import tree
from large_checks import witness_source


ROWS_PER_FILE = 4096
CHECK_BLOCK = 256


def representatives(table):
    shorts = {}
    longs = {}
    for d, offset in ((0,0), (1,1), (2,9), (3,0)):
        r = 2**d
        cap = 128 if d == 3 else 256
        response = longs if d == 3 else shorts
        for a in range(cap*r):
            for b in range(cap*r):
                c = table[a][b]
                if c >= cap*r:
                    continue
                x, low_a = divmod(a,r)
                y, low_b = divmod(b,r)
                z, low_c = divmod(c,r)
                word = x*65536+y*256+z
                bit = offset + (r*r-1 - (low_a*r+low_b))*r + low_c
                response[word] = response.get(word,0) | 1<<bit
    assert 127 not in shorts and 127 not in longs
    shorts[127] = 0
    base = {}
    refined = defaultdict(dict)
    for code in sorted(set(shorts)|set(longs)):
        short = shorts.get(code, 0)
        base.setdefault(short,code)
        if code//65536<128 and code//256%256<128 and code%256<128:
            refined[short].setdefault(longs.get(code,0),code)
    split = sorted(short for short, group in refined.items() if len(group)>1)
    split_set = set(split)
    out = []
    for short, code in sorted(base.items()):
        if short in split_set:
            for long, chosen in sorted(refined[short].items()):
                out.append((short,long,chosen))
        else:
            out.append((short,0,code))
    assert len(base)==107644 and len(out)==137116 and len(split)==4361
    return out, split


def membership(values, key):
    mid = len(values)//2
    if not values: return 'false'
    if len(values)==1: return f'({key} == {hex(values[0])})'
    return (f'(if {key} < {hex(values[mid])} then {membership(values[:mid],key)}'
            f' else {membership(values[mid:],key)})')


def lookup(name, entries, bits, span, start):
    packs = [pack(entries[i:i+span],bits) for i in range(0,len(entries),span)]
    return (f'def {name} (i : Nat) := let group := i/{span}\n'
            f'  field {bits} {balanced(packs,"group",start//span)} (i%{span})\n')


def generate(work, table):
    items, split = representatives(table)
    count = len(items)
    modules = []
    for start in range(0,count,ROWS_PER_FILE):
        name=f'LargeWitnessData{start:06}'
        code=header('LargeRanking').replace('namespace PassNim','namespace PassNim.Large')
        chunk = items[start:start+ROWS_PER_FILE]
        shorts,longs,codes = zip(*chunk)
        code+=lookup(f'short{start}',shorts,73,32,start)
        code+=lookup(f'long{start}',longs,512,16,start)
        code+=lookup(f'code{start}',codes,24,64,start)
        (work/(name+'.lean')).write_text(code+'end PassNim.Large\n')
        modules.append(name)
    code=''.join(f'import {m}\n' for m in modules)+'namespace PassNim.Large\n'
    starts = list(range(0,count,ROWS_PER_FILE))
    for name in ('short','long','code'):
        code+=f'def all{name} (i : Nat) := '
        code+=tree([f'{name}{i} i' for i in starts],'i/4096')+'\n'
    code+=f'def splitGroup (m : Nat) : Bool := {membership(split,"m")}\n'
    code+='def family : Family := ⟨allcode, allshort, alllong, splitGroup⟩\nend PassNim.Large\n'
    (work/'LargeFamily.lean').write_text(code)
    groups = []
    for start in range(0,count,CHECK_BLOCK):
        end=min(start+CHECK_BLOCK,count)
        name=f'LargeWitnessCheck{start:06}'
        (work/(name+'.lean')).write_text(witness_source(start,end,count))
        groups.append((name,f'records{start}'))
    code=''.join(f'import {name}\n' for name,_ in groups)+'namespace PassNim.Large\n'
    code+=f'theorem completeFamily : Checked (recordCheck largeData family {count}) 0 {count} := '
    code+=certify_range([t for _,t in groups])+'\nend PassNim.Large\n'
    (work/'LargeAllWitnesses.lean').write_text(code)
    print(f'generated {count} witnesses, {len(split)} split groups, {len(groups)} check modules',flush=True)
