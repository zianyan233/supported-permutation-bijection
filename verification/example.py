"""Four-letter trace in Section 6, using the same deterministic tie breaks as swap.py."""
from swap import product, power, cert, ports, inv, actual, clone, flip, partner, shuttle, value, swap, unswap

def support(mask):
    return ''.join(str(i+1) for i in range(4) if (mask>>i)&1) or '-'

def images(p):
    return ''.join(str(x+1) for x in p)

def row(op,term):
    pos,j,f,o=term
    s,(p,X),(q,Y)=o
    print(op,'B' if pos==0 else 'A',j+1,support(f),power(o),'+' if s==1 else '-',
          images(p)+':'+support(X),images(q)+':'+support(Y))
    assert value(2,0 if pos==0 else 1,term)[:2]==((3,2,1,0),64)
    assert product(o)==actual(2,(3,2,1,0),j,pos)

A,B=((1,0,2,3),7),((0,2,3,1),14)
C,D=((1,2,0,3),7),((0,1,3,2),14)
source=1,A,B
v=product(source)
h=(3,2,1,0)
assert v==(1,2,3,0) and v<inv(v) and power(source)==28
assert cert(4)[v]==(2,{(2,h):-1})
assert ports(v)==([(2,h,0,0,0),(2,h,0,0,2)],{})
for k,pos in enumerate([0,2]):
    u=pos,0,8,flip(source) if pos==0 else source
    row('start',u)
    while True:
        pp,j,f,o=shuttle(2,u);row('switch',(pp,j,f,o))
        if power(o)>28: o=partner(o)
        elif product(o)==inv(product(o)):o=flip(o)
        else:break
        u=pp,j,f,o;row('pair',u)
    assert (pp,j,f)==(pos,0,8)
    assert (flip(o) if pp==0 else o)==(-1,C,D)
    assert clone(v,k,source)==(k,(-1,C,D))
assert swap(A,B)==(C,D) and unswap(C,D)==(A,B)
print('PASS: both copies and the selected matching edge.')

# Prior one-type switch (5.2) with both auxiliary masks empty.
# Its Lemma 5.1 requires all cycles of pi*tau to be singletons.
from itertools import permutations
from jucys import mul
from verify import typ
e=(0,1,2); tau=(1,2,0); cosupport=0
choices=[p for p in permutations(e) if mul(p,tau)==e]
assert choices==[inv(tau)]
xi=e
hat=mul(choices[0],xi)
new_first=mul(inv(hat),mul(inv(e),inv(hat)))
new_second=mul(hat,mul(inv(tau),inv(hat)))
assert mul(new_first,new_second)==tau
assert new_first==mul(tau,tau) and new_second==inv(tau)
assert typ((new_first,7))==(3,) and typ((e,7))==(1,1,1)
print('PASS: the earlier sign-preserving switch is not a two-type switch.')
