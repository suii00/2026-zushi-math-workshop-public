"""Generate the 1024-square certificate in small separately importable Lean modules."""
from large_checks import game_source
from make_certificate import balanced, certify_range, header, pack, pass_table


SIDE = 1024
ROWS_PER_FILE = 16
ANCHORS_PER_PACK = 8


def tree(leaves, key, start=0):
    if len(leaves) == 1:
        return leaves[0]
    mid = len(leaves) // 2
    return (f'(if {key} < {start+mid} then {tree(leaves[:mid],key,start)}'
            f' else {tree(leaves[mid:],key,start+mid)})')


def generate(work):
    table = pass_table(SIDE)
    value_bits = max(map(max, table)).bit_length()
    mask_bits = max(map(max, table)) + 1
    modules = []
    for start in range(0, SIDE, ROWS_PER_FILE):
        name = f'LargeData{start:04}'
        code = header('PassCertificate')
        values = []
        mask_functions = {'Plain': [], 'Pass': []}
        for a in range(start, start+ROWS_PER_FILE):
            row = table[a]
            values.append(pack(row, value_bits))
            for label, get in [('Plain', lambda b: a ^ b), ('Pass', row.__getitem__)]:
                used = 0
                anchors = []
                for b in range(SIDE+1):
                    if b % 8 == 0:
                        anchors.append(used)
                    if b < SIDE:
                        used |= 1 << get(b)
                packs = [pack(anchors[i:i+ANCHORS_PER_PACK], mask_bits)
                         for i in range(0,len(anchors),ANCHORS_PER_PACK)]
                fn = f'{label}Row{a}'
                code += f'def {fn} (group : Nat) : Nat := {balanced(packs,"group")}\n'
                mask_functions[label].append(f'{fn} group')
        code += f'def values{start} (a : Nat) : Nat := {balanced(values,"a",start)}\n'
        for label, functions in mask_functions.items():
            code += f'def {label}Pack{start} (a group : Nat) : Nat := {tree(functions,"a",start)}\n'
        (work / (name+'.lean')).write_text(code+'end PassNim\n')
        modules.append(name)
    code = ''.join(f'import {name}\n' for name in modules)+'namespace PassNim\n'
    starts = list(range(0,SIDE,ROWS_PER_FILE))
    code += f'def largeValue (p : Bool) (a b : Nat) := if p then field {value_bits} '
    code += f'{tree([f"values{i} a" for i in starts],"a/16")} b else a ^^^ b\n'
    for label in ('Plain','Pass'):
        code += f'def large{label} (a group : Nat) := '
        code += tree([f'{label}Pack{i} a group' for i in starts], 'a/16')+'\n'
    code += f'''def largeData : Certificate := ⟨largeValue, fun p a b =>
  let chunk := b/8
  let block := if p then largePass a (chunk/{ANCHORS_PER_PACK}) else largePlain a (chunk/{ANCHORS_PER_PACK})
  let base := field {mask_bits} block (chunk%{ANCHORS_PER_PACK})
  advance (largeValue p a) (8*chunk) base (b%8)⟩
end PassNim
'''
    (work/'LargeData.lean').write_text(code)
    game = []
    for start in range(0,SIDE,4):
        name=f'LargeGame{start:04}'
        (work/(name+'.lean')).write_text(game_source(start,SIDE))
        game.append((name,f'largeRows{start}'))
    code=''.join(f'import {name}\n' for name,_ in game)+'namespace PassNim\n'
    code+=f'theorem largeComplete : Valid largeData {SIDE} := valid_of_checked '
    code+=certify_range([t for _,t in game])+'\n'
    code+='theorem largeOrigin : largeData.value false 0 0 = 0 := by decide\n#print axioms largeComplete\nend PassNim\n'
    (work/'LargeBox.lean').write_text(code)
    print(f'generated {len(modules)} table parts and {len(game)} game checks; side={SIDE} mask bits={mask_bits}',flush=True)
    return table
