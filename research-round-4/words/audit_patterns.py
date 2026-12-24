"""Check that each Lean case uses a sound bound on the 1-, 3-, 4-run windows."""
import ast
from itertools import product
from pathlib import Path
import re
import sys

sys.dont_write_bytecode=True
import z3 as z
from seven_runs import short_count

ROW=re.compile(r'^def pattern(\d+) : Pattern := ⟨(\[.+?\]), (\[.+?\]), \[(.*)\]⟩$')
TERM=re.compile(r'\.half (\d+) (?:none|\(some (\d+)\))|\.whenEven (\d+) (\d+)|\.minusOne')


def ordered_cases():
    for reverse, cuts in product((False,True),product((False,True),repeat=5)):
        chains=[]
        for seq, marks in [([0,2,4,6],cuts[:3]),([5,3,1] if reverse else [1,3,5],cuts[3:])]:
            groups=[[seq[0]]]
            for i, split in zip(seq[1:], marks):
                if split: groups.append([])
                groups[-1].append(i)
            chains.append(groups)
        yield chains


def read_term(x, token):
    if token=='.minusOne':return -1
    match=TERM.fullmatch(token)
    if match is None:raise ValueError(token)
    i,j,source,test=match.groups()
    if source is not None:return z.If(x[int(test)]%2==0,x[int(source)],0)
    residue=0 if j is None else x[int(j)]%2
    return (x[int(i)]+residue)/2


def main():
    file=Path(__file__).with_name('PatternBounds.lean')
    rows=[m.groups() for line in file.read_text().splitlines() if (m:=ROW.fullmatch(line))]
    cases=list(ordered_cases())
    assert len(rows)==len(cases)==64
    x=z.Ints('a b c d e f g')
    real=short_count(x,(3,4))
    for n,((idx,alpha,beta,raw),expected) in enumerate(zip(rows,cases)):
        groups=[ast.literal_eval(alpha),ast.literal_eval(beta)]
        assert int(idx)==n and groups==expected
        solver=z.SolverFor('QF_LIA')
        solver.add(*(v>0 for v in x))
        for chain in groups:
            for group in chain:
                solver.add(*(x[i]==x[group[0]] for i in group[1:]))
            solver.add(*(x[left[0]]<x[right[0]] for left,right in zip(chain,chain[1:])))
        picked=sum(read_term(x,t) for t in raw.split(','))
        checks=(picked>real, picked<=sum(x)/4)
        for test in checks:
            if solver.check(test)!=z.unsat: raise AssertionError((idx,test))
    print('64 order branches covered; selected count bounded by the 1/3/4-run families;')
    print('strict inequality checked on all branches (128 symbolic UNSAT checks).')


if __name__=='__main__':
    main()
