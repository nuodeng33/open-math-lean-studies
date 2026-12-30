"""Small exact Schur-character audit using interlacing patterns."""
if not __debug__:raise RuntimeError('keep assertions enabled')
from itertools import product,combinations_with_replacement
from functools import lru_cache
from collections import Counter
from fractions import Fraction as F
@lru_cache(None)
def weights(shape):
    if len(shape)==1:return {shape:1}
    ans=Counter()
    for row in product(*(range(y,x+1)for x,y in zip(shape,shape[1:]))):
        tail=(sum(shape)-sum(row),)
        for z,n in weights(row).items():ans[z+tail]+=n
    return ans

def evaluate(s,g,r):
    X=24*F(r*r+1,r);Y=8*(r*r+11)
    V=g*X/r+(4*g*X+3*(s*s-g)*(Y-X))/(r*(r-1))
    if r>=3:V+=6*(2*g-s*s)*(2*X-Y)/(r*(r-1)*(r-2))
    if r>=4:V+=(3*s*s-6*g)*(3*Y-6*X)/(r*(r-1)*(r-2)*(r-3))
    assert V/24==s*s*(1+F(6,r*(r-1)))+2*g/(r-1)
    return V/24
def test(shape):
    r=len(shape)
    t=F(sum(shape),r)
    q=weights(shape)
    N=sum(q.values())
    c=b=F(0)
    for weight,rep in q.items():
        s=sum((x-t)**2 for x in weight);g=sum((x-t)**4 for x in weight)
        c+=F(rep*r,N*(r-1))*s
        b+=F(rep,N)*evaluate(s,g,r)
    rho=[F(r-1,2)-i for i in range(r)]
    K=sum((s-t+x)**2-x*x for x,s in zip(rho,shape))
    P=sum((s-t+x)**4-x**4 for x,s in zip(rho,shape))
    k=c/r
    g=F(r*r-3*r+3,r*(r-1))*K*K+F((r-1)**2,2)*K-P
    assert c==K*r/(r*r-1) and c>=1
    assert (c+k)**2-2*k-b==2*g/(r*(r*r-1))
    assert (c-k)**2+2*k<=b<=(c+k)**2-2*k
    assert ((c-k)**2+2*k==b)==(shape[0]==1)
    assert (b==(c+k)**2-2*k)==(r<4 or shape[1]==0 or shape[0]==shape[-2])
    return N
count=total=0
for r in range(2,8):
 for w in combinations_with_replacement(range(7),r-1):
    if 0<sum(w)<=6:
        total+=test(w[::-1]+(0,));count+=1
print('PASS',count,'nonconstant Schur modules and',total,'weight occurrences')
