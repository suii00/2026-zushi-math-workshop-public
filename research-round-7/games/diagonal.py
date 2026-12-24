"""Test diagonal period and tail truncation for six-heap Circular Nim."""
import argparse
from itertools import product

def slices(bmax):
    return list(product(range(2), range(bmax+1), range(2), range(4)))

def tables(bmax, limit):
    side=limit+1
    out={}
    for key in slices(bmax):
        board=bytearray(side*side)
        out[key]=board
        static=[]
        for t,pos in enumerate((0,1,2,4)):
            if key[t]:
                k=list(key); k[t]-=1
                static.append((out[tuple(k)],(1<<pos)|(1<<((pos-1)%6))))
        for u in range(side):
            for v in range(side):
                i=u*side+v
                win=0
                for arr,mask in static: win |= arr[i]&mask
                if u: win |= board[i-side]&12
                if v: win |= board[i-1]&48
                board[i]=win or 127
    return out

def project(u,v,onset,period,width):
    low=min(u,v)
    base=low if low<onset else onset+(low-onset)%period
    return base+min(width,u-low), base+min(width,v-low)

def audit(bmax,limit,period):
    side=limit+1; ts=tables(bmax,limit)
    # Minimal onset for diagonal translation and minimal truncation distance on this box.
    last=-1; width=0; latest=None; farthest=None
    for k,arr in ts.items():
        for u in range(side):
            for v in range(side):
                i=u*side+v
                if max(u,v)+period<=limit and arr[i]!=arr[i+period*(side+1)] and min(u,v)>last:
                    last=min(u,v);latest=k,u,v,arr[i],arr[i+period*(side+1)]
                d=abs(u-v)
                if d>width and arr[i]!=arr[i-(side if u>v else 1)]:
                    width=d;farthest=k,u,v
    print('box',limit,'bmax',bmax,'period',period,'onset',last+1,'width',width,'last',latest,'farthest',farthest)
    return ts,last+1,width

def closure(bmax,ts,limit,onset,period,width):
    side=limit+1; cases=0
    for key,arr in ts.items():
        def label(k,u,v):
            x,y=project(u,v,onset,period,width)
            return ts[k][x*side+y]
        for low in range(onset+period+1):
            for d in range(width+2):
                for u,v in ([(low,low)] if d==0 else [(low,low+d),(low+d,low)]):
                    x=[key[0],key[1],key[2],u,key[3],v];win=0;cases+=1
                    for j,n in enumerate(x):
                        if not n: continue
                        x[j]-=1
                        val=label((x[0],x[1],x[2],x[4]),x[3],x[5])
                        x[j]+=1
                        win |= val&((1<<j)|(1<<((j-1)%6)))
                    assert (win or 127)==label(key,u,v),(x,win,label(key,u,v))
    print('all boundary equations',cases,'passed','onset',onset,'period',period,'width',width)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('b',type=int);p.add_argument('limit',type=int);p.add_argument('period',type=int)
    a=p.parse_args(); t,o,w=audit(a.b,a.limit,a.period)
    if o+a.period+w+1<a.limit: closure(a.b,t,a.limit,o,a.period,w)
if __name__=='__main__':main()
