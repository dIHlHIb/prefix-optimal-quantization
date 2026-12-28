"""Independent check. Pairwise squared distances, all prefix cut masks, dyadic first lengths."""
from itertools import product, permutations
from fractions import Fraction as R
from pathlib import Path
from functools import lru_cache
@lru_cache(None)
def price(a):
    return R(sum(a[i]*a[j]*(j-i)**2 for j in range(len(a)) for i in range(j)),sum(a))
# weights scaled by 8. Pure dyadic last cell cost = 8 * sum j^2/2^j - 16*1^2 = 32.
T={1:(R(32),1)}
for n in range(2,11):
    v=[(price((8,4,2)[:s])+T[n-1][0]/2**s,T[n-1][1]) for s in (1,2,3)]
    a=min(x for x,c in v)
    assert a<price((8,4,2,1))
    T[n]=(a,sum(c for x,c in v if x==a))
def cases():
    for r in range(1,6):
        yield from permutations([16,32,64,128,256][:r])
    for r in range(1,4):
        yield from product((1,2,4,8,16),repeat=r)
def audit(p,m):
    # Last block touching prefix cannot contain 3 tail samples. Those alone cost > T[m].
    assert price((8,4,2))>T[m][0]
    scores=[]
    for bits in range(1<<(len(p)-1)):
        left=0;cost=0
        for j in range(len(p)-1):
            if bits>>j&1:
                cost+=price(p[left:j+1]);left=j+1
        for s in (0,1,2):
            a,c=T[m+len(p)-1-bits.bit_count()]
            scores.append((cost+price(p[left:]+(8,4)[:s])+a/2**s,c,s==0 and bits.bit_count()==len(p)-1))
    best=min(x for x,_,_ in scores)
    return str(best/8),str(sum(c for x,c,_ in scores if x==best)),str(sum(c for x,c,b in scores if x==best and b))
mine=[audit(p,m) for p in cases() for m in (3,4,5)]
other=[tuple(l.split()[-3:]) for l in Path(__file__).with_name('dp.txt').read_text().splitlines()]
assert mine==other and len(mine)==924
print(len(mine),'matching costs, multiplicities, and counts with singleton prefix')
print(sum(0<int(b)<int(c) for x,c,b in mine),'instances with both types of optima')
