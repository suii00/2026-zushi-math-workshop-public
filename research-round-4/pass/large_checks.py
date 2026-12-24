"""Subdivide kernel reductions without changing their proved propositions."""
from make_certificate import certify_range, header


def intervals(check, start, end, size, tag):
    names = []
    code = ''
    for lo in range(start,end,size):
        hi = min(lo+size,end)
        name = f'{tag}_{lo}'
        code += (f'private theorem {name} : Checked ({check}) {lo} {hi} := '
                 f'interval {lo} {hi-lo} (by decide +kernel)\n')
        names.append(name)
    return code, certify_range(names)


def game_source(start, side):
    source = 'import LargeChecks\n'+header('LargeData')+'open PassNim.Large\n'
    rows = []
    for a in range(start,start+4):
        part, test = intervals(f'both largeData {a}',0,side,16,f'cell{a}')
        source += part
        rows.append(f'(Checked.single {a} (row_of_intervals largeData {a} {side} {test}))')
    source += f'theorem largeRows{start} : Checked (rowCheck largeData {side}) {start} {start+4} := '
    return source+certify_range(rows)+'\nend PassNim\n'


def witness_source(start,end,count):
    source = 'import LargeChecks\nimport LargeData\n'+header('LargeFamily').replace('namespace PassNim','namespace PassNim.Large')
    part, test = intervals(f'fastRecord largeData family {count}',start,end,32,'small')
    source += part
    source += (f'theorem records{start} : Checked (recordCheck largeData family {count}) {start} {end} := by\n'
               f'  rw [← fastRecord_eq]\n  exact {test}\nend PassNim.Large\n')
    return source
