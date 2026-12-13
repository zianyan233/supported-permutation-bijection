"""An algorithm from a single factorization; no Fac cardinalities or ranks are inputs.
Permutations are tuples on 0,...,n-1, composed left after right.
Each factor is a pair (permutation, declared support bitmask).
An oriented object is (sign, first factor, second factor).
The sign tags the copy of the source (+1) or target (-1), even at equal types.
"""
from jucys import mul,inv,trans,occ,cert
from collections import defaultdict,Counter,deque
from functools import cache
stats=Counter()
def bit(x,i):return (x>>i)&1
def rev(a):return inv(a[0]),a[1]
def flip(o):s,a,b=o;return -s,rev(b),rev(a)
def product(o):return mul(o[1][0],o[2][0])
def power(o):
    _,a,b=o
    return sum(3**k*(2-bit(a[1],k)-bit(b[1],k))for k in range(len(a[0])))
def conj(a,t,i,j):
    h,A=a
    return mul(t,mul(h,t)),A^(((1<<i)|(1<<j)) if bit(A,i)!=bit(A,j) else 0)
def step(i,edge,u):
    """Cancel neighboring B and E terms, on either side, possibly staying on one side."""
    pos,j,flags,o=u;s,a,b=o
    right=pos-edge
    assert right in (0,1) and not bit(flags,j) and not bit(flags,i) and i!=j
    n=len(a[0]);t=trans(n,i,j)
    h=(a,b)[edge]
    if right:h=conj(h,t,i,j)
    g,A=h
    if bit(A,i)==bit(A,j):
        right=1-right
    else:
        w=mul(t,g)
        old=bit(A,i)
        total=A|(1<<i)|(1<<j)
        flags |= (old^right)<<j
        j=w[i] if old else inv(w)[i]
        t=trans(n,i,j)
        h=mul(t,w),total^(1<<(i if old else j))
        right=bit(flags,j)^(1-old)
        flags &= ~(1<<j)
    if right:h=conj(h,t,i,j)
    return edge+right,j,flags,((s,h,b)if edge==0 else(s,a,h))
def value(i,edge,u):
    pos,j,f,o=u;s,a,b=o;n=len(a[0])
    z=3**i
    d=power(o)+sum((3**k if bit(f,k) else z) for k in range(n) if k!=i and k!=j)
    w=[a[0],b[0]];w.insert(pos,trans(n,i,j))
    return mul(w[0],mul(w[1],w[2])),d,s*(-1)**(f.bit_count()+pos-edge)
def shuttle(i,u):
    edge=0 if u[0]==0 else 1
    while True:
        v=step(i,edge,u)
        g,a,s=value(i,edge,u)
        assert value(i,edge,v)==(g,a,-s) and step(i,edge,v)==u
        stats['local_moves']+=1
        if v[0]!=1:return v
        edge=1-edge;u=v
def actual(i,h,j,pos):
    t=trans(len(h),i,j)
    return mul(t,h) if pos==0 else mul(h,t)
@cache
def ports(g):
    """Cancel pairs of opposite occurrences of each variable, on labels only."""
    m,D=cert(len(g))[g];by=defaultdict(lambda:[[],[]])
    for (i,h),c in D.items():
        for (_,_,j,p),v,s in occ(i,h):
            for r in range(abs(c)):by[v][int(c*s<0)].append((i,h,r,j,p))
    unmatched=[];cross={}
    for v,(a,b) in by.items():
        assert len(a)-len(b)==(m if v==g else 0)
        for i,j in zip(a,b):cross[i]=j;cross[j]=i
        if v==g:unmatched=a[len(b):]
    assert len(unmatched)==m
    return unmatched,cross
def line(label,o):
    """Pair signed objects in one compressed JM commutator equation."""
    i,h,r,j,pos=label;q=power(o);n=len(h);g=actual(i,h,j,pos)
    flag=sum(1<<k for k in range(i+1,n))
    assert product(o)==min(g,inv(g)) and j<i
    if inv(g)<g:o=flip(o)
    u=pos,j,flag,o
    while True:
        pos,j,f,o=shuttle(i,u)
        assert product(o)==actual(i,h,j,pos)
        d=power(o);g=product(o)
        assert d>=q
        if d>q:
            stats['higher']+=1
            o=partner(o)
        elif g==inv(g):
            stats['involution']+=1
            o=flip(o)
        else:
            assert j<i and f==flag
            return (i,h,r,j,pos),(flip(o) if inv(g)<g else o)
        u=pos,j,f,o
@cache
def clone(g,k,o):
    residual,cross=ports(g)
    label=residual[k];s=o[0];d=power(o)
    while True:
        stats['lines']+=1
        label,o=line(label,o)
        if label not in cross:
            assert o[0]==-s and product(o)==g and power(o)==d
            return residual.index(label),o
        label=cross[label]
        stats['joins']+=1

def augment(x,adj,mate):
    """One deterministic alternating augmentation, never ranking opposite Fac sets."""
    seen={x:None};Q=deque([x])
    while Q:
        a=Q.popleft()
        for b in adj[a]:
            if b in seen:continue
            seen[b]=a
            if b not in mate:
                while b is not None:
                    a=seen[b];mate[a]=b;mate[b]=a;b=seen[a]
                return
            t=mate[b]
            if t not in seen:seen[t]=b;Q.append(t)
    raise AssertionError('regular bipartite augmentation failed')
matching={}
def component(g,o):
    m=len(ports(g)[0]);Q=deque([o]);adj={};seen={o}
    while Q:
        x=Q.popleft();adj[x]=[]
        for j in range(m):
            b,y=clone(g,j,x)
            assert clone(g,b,y)==(j,x)
            adj[x].append(y)
            if y not in seen:seen.add(y);Q.append(y)
    mate={}
    for x in sorted(v for v in adj if v[0]>0):augment(x,adj,mate)
    assert len(mate)==len(adj) and not matching.keys()&mate.keys()
    matching.update(mate)
    stats['components']+=1
    stats['max_vertices']=max(stats['max_vertices'],len(adj))
    stats['max_copies']=max(stats['max_copies'],m)
def partner(o):
    g=product(o);v=inv(g)
    if g==v:return flip(o)
    if g>v:return flip(partner(flip(o)))
    if o not in matching:component(g,o)
    return matching[o]
def swap(a,b):
    """Input pair (σ_X,π_Y) in source; return swapped-type pair with same product and marks."""
    s,x,y=partner((1,a,b))
    assert s==-1
    return x,y
def unswap(a,b):
    s,x,y=partner((-1,a,b))
    assert s==1
    return x,y
