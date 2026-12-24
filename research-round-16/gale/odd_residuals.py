"""Compute different replies to equal-high-tail suffixes from exact periodic Gale rows."""
from argparse import ArgumentParser
from collections import Counter
from fixed_heads import fixed_row


def odd_classes(row):
    # start+j+stride*z has, for fixed j, a purely odd cycle of q offsets.
    p=len(row.cycle)
    stride=p & -p
    q=p//stride
    words=set()
    for j in range(stride):
        masks={}
        for i in range(q):
            k=row.cycle[j+stride*i]
            if k>=0:
                masks[k]=masks.get(k,0) | (1<<i)
        for mask in masks.values():
            # Compare periodic languages by their primitive word at sizes
            # dividing q. Keep *all* rotations, as each is a different state.
            length=q
            for t in range(1,q+1):
                if q%t==0:
                    leaf=mask & ((1<<t)-1)
                    if leaf*((1<<q)-1)//((1<<t)-1)==mask:
                        length=t
                        break
            mask &= (1<<length)-1
            for _ in range(length):
                words.add((length,mask))
                mask=(mask>>1) | ((mask & 1)<<(length-1))
    # Choosing k larger than the band produces the constantly false language.
    words.add((1,0))
    return words


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("a",type=int)
    p.add_argument("max_b",type=int)
    args=p.parse_args()
    if not 0<args.a<=args.max_b:
        p.error("use 0 < a <= max_b")
    words=set()
    for b in range(args.a,args.max_b+1):
        row=fixed_row(args.a,b)
        single=odd_classes(row)
        words.update(single)
        counts=sorted(Counter(q for q,_ in single).items())
        print("heads",args.a,b,"start",len(row.prefix),"period",len(row.cycle),
              "distinct odd cycles (rotations counted by length)",counts,
              "cumulative states",len(words),flush=True)


if __name__=="__main__":
    main()
