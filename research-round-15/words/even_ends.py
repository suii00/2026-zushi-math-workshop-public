"""Literal square census and the change from an even to an odd middle run."""
from itertools import product


def classify(a,b,d):
    w = "01" + "0"*a + "1"*d + "0"*b + "10"
    sums=[0]
    for c in w:
        sums.append(sums[-1]+(c=="1"))
    actual=set()
    ordinary=set()
    for start in range(len(w)):
        for h in range(1,(len(w)-start)//2+1):
            mid,end=start+h,start+2*h
            if sums[start]+sums[end]==2*sums[mid]:
                word=w[start:end]
                actual.add(word)
                if word[:h]==word[h:]:
                    ordinary.add(word)
    zeros=max(a,b)//2
    unary={"0"*(2*i) for i in range(1,zeros+1)} | {"1"*(2*i) for i in range(1,d//2+1)}
    short=lambda z:"0"*(z%2)+"1"+"0"*z+"1"
    left,right=short(a),short(b)[::-1]
    expected=unary|{left,right}|{"0"*j+"1"*d+"0"*j for j in range(1,min(a,b)+1)}
    for start in (0,1):
        for added in (0,1):
            if start+added==a+1-b:
                expected.add(w[start:len(w)-1+added])
    assert expected==actual
    assert len(actual)==len(unary)+min(a,b)+1+int(a!=b or a%2==1)+max(0,2-abs(a-b))
    assert ordinary==unary|({left} if a==1 else set())|({right} if b==1 else set())
    return len(actual)


def odd_count(a,b,d):
    w="01"+"0"*a+"1"*d+"0"*b+"10"
    return len({w[i:i+2*h] for i in range(len(w)) for h in range(1,(len(w)-i)//2+1)
                if w[i:i+h].count("1")==w[i+h:i+2*h].count("1")})


if __name__=="__main__":
    for a,b,d in product(range(1,25),range(1,25),range(4,17,2)):
        even=classify(a,b,d)
        assert odd_count(a,b,d+1)-even==2-min(a,b)-max(0,2-abs(a-b))
    print("4032 even-run words: predicted and literal abelian and ordinary factor sets coincide")
    print("4032 paired one-letter insertions: exact count change agrees with independent literal half-counts")
