"""Explicit integral coefficient certificates for commutator rows after inversion."""
from itertools import permutations
from collections import defaultdict, Counter
from fractions import Fraction as Q
from math import lcm
from functools import cache

def mul(x,y): return tuple(x[i] for i in y)
def inv(x): return tuple(x.index(i) for i in range(len(x)))
def trans(n,i,j):
    g=list(range(n));g[i],g[j]=j,i
    return tuple(g)
def occ(i,h):
    n=len(h)
    for j in range(i):
        t=trans(n,i,j)
        for pos,g in ((0,mul(t,h)),(2,mul(h,t))):
            u=inv(g)
            if u!=g:
                yield (i,h,j,pos),min(g,u),(1 if pos==0 else -1)*(1 if g<u else -1)

def sub(a,c,b):
    for x,y in b.items():
        a[x]=a.get(x,0)-c*y
        if not a[x]: del a[x]
def rows(n):
    R=[]
    for i in range(1,n):
        for h in permutations(range(n)):
            a={}
            for _,v,s in occ(i,h):a[v]=a.get(v,0)+s
            a={k:Q(v) for k,v in a.items() if v}
            if a:R.append((i,h,a))
    return sorted(R,key=lambda z:(len(z[2]),z[0],z[1]))
@cache
def cert(n):
    V={g for g in permutations(range(n)) if g<inv(g)}
    base={}
    for i,h,a in rows(n):
        b={(i,h):Q(1)}
        while a:
            g=min(a)
            c=a[g]
            if g not in base:
                base[g]=({x:y/c for x,y in a.items()},{x:y/c for x,y in b.items()})
                break
            aa,bb=base[g];sub(a,c,aa);sub(b,c,bb)
        if len(base)==len(V):break
    assert base.keys()==V
    out={}
    for g in sorted(V,reverse=True):
        a,b=base[g]
        for x in a:
            if g!=x:sub(b,a[x],base[x][1])
        m=lcm(*(v.denominator for v in b.values()))
        D={k:int(m*v)for k,v in sorted(b.items())}
        test=Counter()
        for (i,h),d in D.items():
            for _,v,s in occ(i,h):test[v]+=s*d
        assert {x:y for x,y in test.items() if y}=={g:m}
        out[g]=(m,D)
    return out
if __name__=='__main__':
    for n in range(2,7):
        d=cert(n)
        print(n,len(d),Counter(m for m,b in d.values()),'max_rows',max((sum(map(abs,b.values()))for m,b in d.values()),default=0),flush=True)
