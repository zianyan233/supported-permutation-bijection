from pathlib import Path
from itertools import permutations,product
import sys, random
from collections import Counter
from functools import cache
sys.path.insert(0,str(Path(__file__).parent/'verification'))
import swap
from jucys import cert

def fixed(n):
    for p in permutations(range(n)):
        moved=sum(2**i for i,x in enumerate(p) if x!=i)
        for X in range(2**n):
            if moved & ~X == 0:
                yield p,X
@cache
def type_of(item):
    p,X=item;n=len(p)
    assert sorted(p)==list(range(n)) and 0<=X<2**n
    assert all(p[i]==i or X>>i&1 for i in range(n))
    count=[]
    for i in range(n):
        if X>>i&1:
            k=0;j=i
            while X>>j&1:k+=1;X-=1<<j;j=p[j]
            assert j==i
            count.append(k)
    return tuple(sorted(count))
def summary(A,B):
    p,x=A;q,y=B
    return tuple(p[q[j]]for j in range(len(q))),x&y,x|y,type_of(B),type_of(A)
def check_step(i,e,u):
    pos,j,flags,(sign,a,b)=u;n=len(a[0]);p,X=a;q,Y=b
    assert i!=j and (flags>>i)&1==0 and (flags>>j)&1==0 and pos in [e,e+1]
    perm=[]
    for k in range(n):
        x=k
        for r in [2,1,0]:
            if pos==r:
                if x==i:x=j
                elif x==j:x=i
            elif r-(r>pos)==0:
                x=p[x]
            else:
                x=q[x]
        perm.append(x)
    degree=[2-((X>>k)&1)-((Y>>k)&1) for k in range(n)]
    for k in range(n):
        if k not in [i,j]:degree[k if flags>>k&1 else i]+=1
    return (perm,tuple(degree),type_of(a),type_of(b),sign*(-1)**(flags.bit_count()+pos-e))
def local(n):
    sig=Counter()
    shell=(tuple(reversed(range(n))),(1<<n)-1)
    for a in fixed(n):
        for i,j in permutations(range(n),2):
            for flags in range(1<<n):
                if flags>>i&1 or flags>>j&1:continue
                for e,side in product(range(2),repeat=2):
                    u=(e+side,j,flags,(-1,*((shell,a) if e else (a,shell))))
                    v=swap.step(i,e,u)
                    assert v!=u and swap.step(i,e,v)==u
                    l=check_step(i,e,u);r=check_step(i,e,v)
                    assert l[:-1]==r[:-1] and l[-1]==-r[-1]
                    sig[u[0]==v[0],u[1]==v[1]]+=1
    print('switch',n,sum(sig.values()),sig,flush=True)
def checkpair(n):
    L=list(fixed(n)); world=list(product(L,L)) if n<=4 else random.Random(37+n).sample(list(product(L,L)),1000) if n==5 else [(random.Random(91+i).choice(L),random.Random(880+3*i).choice(L)) for i in range(35)]
    outs=set(); rev={};full=0
    for a,b in world:
        p,x,y,v,u=summary(a,b)
        c,d=swap.swap(a,b)
        assert (p,x,y,u,v)==summary(c,d)
        outs.add((c,d));rev[c,d]=a,b
        full+=(y+1==2**n)
    assert len(outs)==len(world)
    swap.matching.clear();swap.clone.cache_clear()
    for c,d in sorted(outs):
        assert swap.unswap(c,d)==rev[c,d]
    print("pairs",n,len(world),full,dict(swap.stats),flush=True)

def checkrows(n):
    def inverse(g):
        x=[0]*n
        for j,a in enumerate(g):x[a]=j
        return tuple(x)
    certs=cert(n)
    classes={p for p in permutations(range(n)) if tuple(p)<inverse(p)}
    assert set(certs)==classes
    for v,(m,D) in certs.items():
        assert m>0
        rat=Counter()
        for (i,h),c in D.items():
            for j in range(i):
                p=h.index(i);q=h.index(j)
                for x,y,coeff in [(p,q,c),(i,j,-c)]:
                    z=list(h);z[x],z[y]=z[y],z[x]
                    g=tuple(z);u=inverse(g)
                    if g<u:rat[g]+=coeff
                    if g>u:rat[u]-=coeff
        assert {key:val for key,val in rat.items() if val}=={v:m}
    print("weights",n,len(classes),flush=True)
for n in range(0,7):
    if 1<n<6:local(n)
    if n>1:checkrows(n)
    checkpair(n)
