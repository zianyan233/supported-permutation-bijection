"""All 106,276 supported pairs on 5 points; exact inverse and marked invariants."""
from collections import defaultdict
from verify import fac,typ,check
from swap import clone,matching,stats,swap
n=5
groups=defaultdict(list)
for a in fac(n):groups[typ(a)].append(a)
count=full=0
for L in groups.values():
 for R in groups.values():
    images=set()
    for a in L:
        for b in R:
            full+=check(a,b)
            v=swap(a,b)
            assert v not in images
            images.add(v)
            count+=1
    assert images=={(b,a)for b in R for a in L}
    clone.cache_clear();matching.clear()
print('n',n,'objects',count,'full_union',full,'types',len(groups),dict(stats))
