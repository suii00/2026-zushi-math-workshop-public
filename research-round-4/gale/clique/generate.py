"""Generate packed mask data and kernel check modules. All stored numbers are untrusted."""
from pathlib import Path
from make_clique import certificate


def balanced(values, key, first=0):
    if len(values) == 1:
        return values[0]
    k = len(values)//2
    return (f'(if {key} < {first+k} then {balanced(values[:k],key,first)} '
            f'else {balanced(values[k:],key,first+k)})')


def header(module):
    return f'import {module}\nnamespace Gale.Clique75\nopen BoxMasks\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'


def literal(width, heaps):
    cols = ['⟨'+','.join('true' if h>>k&1 else 'false' for h in heaps)+'⟩' for k in range(width)]
    return '['+','.join(cols)+']'


def generate(build):
    data,table = certificate(23)
    n = 24
    blocks = []
    for a in range(n):
        for b in range(n):
            value = 0
            for c in range(n):
                for d in range(n):
                    if table[tuple(sorted((a,b,c,d)))]:value |= 1 << (n*c + d)
            blocks.append(hex(value))
    code = header('MaskCheck')+'def packed (ab : Nat) : Nat :=\n'+balanced(blocks,'ab')+'\n'
    code += '''def rows (a b c : Nat) := (packed (a*24+b) >>> (24*c)) % 2^24

def slice (a : Nat) := (List.range 24).all fun b => (List.range 24).all fun c => valid rows 24 a b c
end Gale.Clique75
'''
    (build/'CliqueData.lean').write_text(code)
    game=[]
    for a in range(n):
        name=f'Slice{a:02}'
        code=header('CliqueData')+f'theorem slice{a} : slice {a} = true := by decide +kernel\nend Gale.Clique75\n'
        (build/(name+'.lean')).write_text(code)
        game.append(name)
    suffixes = {}
    words = data['prefixes']
    count = len(words)
    assert count == 75
    idx = [[0]*count for _ in words]
    for i,j,s in data['witnesses']:
        index=suffixes.setdefault(s,len(suffixes));idx[i][j]=idx[j][i]=index
    width=max(1,(len(suffixes)-1).bit_length())
    pref=balanced([literal(k,x) for k,x in words],'i')
    suff=balanced([literal(max(x).bit_length(),x) for x in suffixes],'i')
    cuts=balanced([hex(sum(k<<(width*j) for j,k in enumerate(row))) for row in idx],'i')
    code=header('CliqueData')+'end Gale.Clique75\n'
    code=code.replace('import CliqueData','import CliqueData\nimport GaleLowerBound')
    code=code[:code.rindex('end Gale.Clique75')]+f'''def representative (i : Nat) : Word := {pref}
def suffixAt (i : Nat) : Word := {suff}
def indices (i : Nat) : Nat := {cuts}
def suffix (i j : Nat) := suffixAt ((indices i >>> ({width}*j)) % 2^{width})
def accepted (x : Pos) := (rows x.a x.b x.c).testBit x.d

def pair (i j : Nat) : Prop :=
  let v := representative i ++ suffix i j
  let w := representative j ++ suffix i j
  NormalWord v ∧ NormalWord w ∧ InBox 23 (decode v) ∧ InBox 23 (decode w) ∧
    accepted (decode v) ≠ accepted (decode w)
instance (i j : Nat) : Decidable (pair i j) := by unfold pair; infer_instance

def pairRow (i : Nat) := (List.range 75).all fun j => decide (i=j ∨ pair i j)
end Gale.Clique75
'''
    (build/'CliquePairs.lean').write_text(code)
    checks=[]
    for lo in range(0,count,25):
        name=f'PairRow{lo:02}'
        code=header('CliquePairs')+''.join(f'theorem check{i} : pairRow {i} = true := by decide +kernel\n'
                                              for i in range(lo,min(count,lo+25)))+'end Gale.Clique75\n'
        (build/(name+'.lean')).write_text(code)
        checks.append(name)
    code=''.join(f'import {m}\n' for m in game+checks)+header('BoxMasks')
    def combine(name,n,checker,lemma):
        all_i=', '.join(str(i) for i in range(n))
        lemmas=', '.join(f'{lemma}{i}' for i in range(n))
        return f'''theorem {name} : (List.range {n}).all {checker} = true := by
  change [{all_i}].all {checker} = true
  simp only [List.all_cons, List.all_nil, {lemmas}, Bool.true_and]
'''
    code+=combine('allSlices',24,'slice','slice')+combine('allPairs',75,'pairRow','check')
    code+='''theorem accepted_iff (x : Pos) (hx : InBox 23 x) : accepted x = true ↔ Losing x := by
  apply BoxMasks.game _ x hx
  intro a b c ha hb hc
  have row := List.all_eq_true.mp allSlices a (List.mem_range.mpr (by omega))
  have col := List.all_eq_true.mp row b (List.mem_range.mpr (by omega))
  exact List.all_eq_true.mp col c (List.mem_range.mpr (by omega))

theorem state_bound {M : DFA Column} [Fintype M.State] (hM : Correct M) :
    75 ≤ Fintype.card M.State := by
  let f (i : Fin 75) := M.run (representative i.val)
  have inj : Function.Injective f := by
    intro i j eqs
    by_contra h
    have hne : i.val ≠ j.val := fun eq => h (Fin.ext eq)
    have row := List.all_eq_true.mp allPairs i.val (List.mem_range.mpr i.isLt)
    have hp := (of_decide_eq_true (List.all_eq_true.mp row j.val (List.mem_range.mpr j.isLt))).resolve_left hne
    obtain ⟨hi,hj,bi,bj,delta⟩ := hp
    have same := M.accepts_append_of_run_eq eqs (suffix i.val j.val)
    have sameGame := (hM _ hi).symm.trans (same.trans (hM _ hj))
    exact delta (Bool.eq_iff_iff.mpr ((accepted_iff _ bi).trans (sameGame.trans (accepted_iff _ bj).symm)))
  simpa using Fintype.card_le_of_injective f inj

#check state_bound
#print axioms state_bound
end Gale.Clique75
'''
    (build/'CliqueBound.lean').write_text(code)
    print(f'{len(suffixes)} distinct common suffixes, matrix index width {width} bits')
    return game,checks

if __name__=='__main__':
    import sys
    generate(Path(sys.argv[1]))
