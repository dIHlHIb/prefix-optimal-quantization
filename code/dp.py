"""Exact unbounded ordered segmentation. Prune by strict lower bounds only."""
from fractions import Fraction as F
from functools import cache
from itertools import permutations,product
from pathlib import Path

@cache
def dp(p,n):
    # first geometric weight is one
    if not p and n>1:
        v,sets=tail(n)
        return v,sets
    return solve(p,n)

def solve(p,n):
    w=x=y=0
    for j,z in enumerate(p):
        w+=z;x+=j*z;y+=j*j*z
    r=len(p)
    if n==1:
        return y+2*(r+1)**2+4-F((x+2*r+2)**2,w+2),[()]
    best=None;cuts=[]
    w=x=y=0
    j=0
    while True:
        z=p[j] if j<r else F(1,2**(j-r))
        w+=z;x+=j*z;y+=j*j*z
        v=y-F(x*x,w)
        if best is not None and v>best:break
        d,t=dp(p[j+1:],n-1)
        v+=d/2**max(0,j+1-r)
        if best is None or v<best:
            best=v;cuts=[]
        if v==best:
            cuts.extend((j+1,)+s for s in t)
        j+=1
    return best,cuts
@cache
def tail(n):return solve((),n)
def check(p,m,orig):
    v,c=dp(p,len(p)+m)
    good=sum(s[:len(p)]==(1,)*len(p) for s in c)
    z=p+(1,)
    h=min(F(x*y,x+y) for x,y in zip(z,z[1:]))
    goal=F(8,3*2**m)
    assert (good>0)==(h>=goal) and (good==len(c))==(h>goal)
    if orig:
        assert v==goal*2
        n=len(p)+m
        assert sorted(c)==[(1,)*(n-2)+(2,),(1,)*(n-3)+(2,2)]
    return f'{p} {m} {v} {len(c)} {good}\n'
rows=[]
for l in range(1,6):
    for p in permutations(2**i for i in range(1,l+1)):
        for m in (3,4,5):rows.append(check(p,m,True))
print(len(rows),'permutation instances')
for l in range(1,4):
    for p in product([F(i,8) for i in (1,2,4,8,16)],repeat=l):
        for m in (3,4,5):rows.append(check(p,m,False))
print(len(rows),'total')
Path(__file__).with_suffix('.txt').write_text(''.join(rows))
