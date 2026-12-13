"""Independent direct checks of all factor pairs through n=4 and selected n=5,6. No external package."""
from itertools import permutations
from swap import swap,unswap,stats
def fac(n):
    for X in range(1<<n):
        support=[i for i in range(n)if X&(1<<i)]
        for perm in permutations(support):
            f=list(range(n))
            for p,q in zip(support,perm):f[p]=q
            yield tuple(f),X
def typ(a):
    f,k=a;n=len(f)
    assert sorted(f)==list(range(n))
    S={i for i in range(n) if k&(1<<i)}
    assert all(i in S or f[i]==i for i in range(n))
    C=[]
    while S:
        p=min(S);q=p;size=0
        while q in S:S.remove(q);size+=1;q=f[q]
        assert q==p;C.append(size)
    return tuple(sorted(C))
def xy(a,b):
    (f,X),(g,Y)=a,b
    return tuple(f[j]for j in g),X&Y,X|Y
def check(a,b):
    c,d=swap(a,b)
    assert xy(c,d)==xy(a,b)
    assert typ(c)==typ(b) and typ(d)==typ(a)
    assert unswap(c,d)==(a,b)
    return (a[1]|b[1])==(1<<len(a[0]))-1
if __name__=='__main__':
    for n in range(5):
        A=list(fac(n));z=sum(check(a,b) for a in A for b in A)
        print(n,'objects',len(A)**2,'cover',z,dict(stats),flush=True)
    # Forced examples include cycles with uneven gaps between overlap points, and marked fixed points.
    cases=[
      (((1,2,3,0,4),15),((0,1,4,3,2),29)),
      (((0,2,1,4,3),30),((1,2,0,3,4),15)),
      (((1,2,3,0,4,5),15),((0,4,2,5,3,1),62)),
      (((3,1,4,2,0,5),31),((1,0,5,3,4,2),55)),
    ]
    for a,b in cases:
        assert check(a,b)
        print(a,b,swap(a,b),dict(stats),flush=True)
