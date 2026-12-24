"""Serialize ordered representative words and their 73-bit response profiles."""
from pathlib import Path
import argparse
from make_certificate import balanced, certify_range, header, pack, pass_table


def representatives(table):
    by_prefix = {}
    for d, offset in ((0,0),(1,1),(2,9)):
        radix = 2**d
        for a in range(83*radix):
            for b in range(83*radix):
                c = table[a][b]
                if c >= 83*radix:
                    continue
                x, low_a = divmod(a,radix)
                y, low_b = divmod(b,radix)
                z, low_c = divmod(c,radix)
                code = (x*128+y)*128+z
                index = offset+(low_a*radix+low_b)*radix+low_c
                by_prefix[code] = by_prefix.get(code,0) | (1 << (72-index))
    assert 2 not in by_prefix
    by_prefix[2] = 0
    by_mask = {}
    for code, mask in sorted(by_prefix.items()):
        by_mask.setdefault(mask,code)
    return sorted(by_mask.items())


def lookup(name, entries, width):
    packs = [pack(entries[i:i+64],width) for i in range(0,len(entries),64)]
    return (f'def {name} (i : Nat) : Nat :=\n  let block := i/64\n'
            f'  field {width} {balanced(packs,"block")} (i%64)\n')


def generate_witnesses(work):
    items = representatives(pass_table(332))
    count = len(items)
    assert count == 14_286
    masks, codes = zip(*items)
    code = header('PassData')
    code += lookup('codes', codes, 21) + lookup('masks',masks,73)
    code = 'import PassRanking\n' +code
    code += 'def witnesses : Witnesses := ⟨codes,masks⟩\nend PassNim\n'
    (work/'PassWitnesses.lean').write_text(code)
    blocks = []
    for lo in range(0,count,128):
        hi = min(count,lo+128)
        name = f'WitnessRows{lo:05}'
        block = header('PassWitnesses')
        block += (f'theorem verified{lo} : Checked (witnessCheck data witnesses {count}) {lo} {hi} := by\n'
                  f'  have h : (List.range\' {lo} {hi-lo}).all (witnessCheck data witnesses {count}) = true := by decide +kernel\n'
                  f'  intro i hl hh\n'
                  f'  exact List.all_eq_true.1 h i (List.mem_range\'_1.mpr ⟨hl,by omega⟩)\nend PassNim\n')
        (work/(name+'.lean')).write_text(block)
        blocks.append((name,f'verified{lo}'))
    code = ''.join(f'import {name}\n' for name,_ in blocks)
    code += 'namespace PassNim\n'
    code += (f'theorem allWitnesses : Checked (witnessCheck data witnesses {count}) 0 {count} :=\n  '
             f'{certify_range([thm for _,thm in blocks])}\nend PassNim\n')
    (work/'PassAllWitnesses.lean').write_text(code)
    print(f'representatives={count} distinct profiles; first={items[0]} last={items[-1]}')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path)
    generate_witnesses(parser.parse_args().directory)
