"""Independent finite tests of the crossing proof; no representation tables."""
from collections import Counter
from itertools import permutations
def times(x,y): return tuple(x[t] for t in y)
def swap(g,i,j):
    a=list(g);a[i],a[j]=g[j],g[i]
    return tuple(a)
def sorted_word(g):
    p=tuple(range(len(g)))
    for i,target in enumerate(g):
        j=p.index(target)
        while j>i:
            p=swap(p,j-1,j)
            yield j-1
            j-=1
    assert p==g
def algebra(x,y):
    out=Counter()
    for a,u in x.items():
        for b,v in y.items():out[times(a,b)]+=u*v
    return out
def sub(x,y):
    r=Counter(x);r.subtract(y)
    return {k:c for k,c in r.items() if c}
def plus(x,y):
    r=Counter(x);r.update(y)
    return {k:c for k,c in r.items() if c}
def check(n):
    e=tuple(range(n))
    S=[swap(e,i,i+1) for i in range(n-1)]
    J=[{swap(e,i,j):1 for j in range(i)} for i in range(n)]
    for i in range(n):
        for j in range(i):
            assert algebra(J[i],J[j])==algebra(J[j],J[i])
    for i,s in enumerate(S):
        D=sub(J[i],J[i+1])
        assert all(times(g,g)==e for g in D)
        assert plus(algebra(D,{s:1}),algebra({s:1},D))=={e:-2}
        for k in range(n):
            # s J_k - J_{s(k)} s
            c=int(k==i+1)-int(k==i)
            assert sub(algebra({s:1},J[k]),algebra(J[s[k]],{s:1}))==({e:c} if c else {})
    count=0
    for g in permutations(e):
        if g==e:continue
        a=next(k for k in e if g[k]!=k)
        b=g[a]
        assert a<b and g.index(b)<g.index(a)
        u=e
        cross=[]
        word=list(sorted_word(g))
        for j,i in enumerate(word):
            if (u[i],u[i+1])==(a,b):cross.append(j)
            u=times(u,S[i])
        assert cross and u==g
        # Deliberately insert cancelling pairs; the word need not be reduced.
        k=word[-1]
        u=e
        found=False
        for i in [k,k]+word:
            found|=(u[i],u[i+1])==(a,b)
            u=times(u,S[i])
        assert u==g and found
        count+=1
    return count
if __name__=="__main__":
    for n in range(8):
        print(n,check(n))
