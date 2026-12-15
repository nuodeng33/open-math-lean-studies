"""Direct exact trace at the 11-node coalescent diagonal."""
from fractions import Fraction as Q
from math import factorial, comb
from check_derivative_append import coeff

if not __debug__:
    raise RuntimeError("Enable assertions when running this verification.")

n=11
def value(rho):
    g=[Q(1)]+[Q(0)]*(n-1)
    def B():
        # g(shift) times (1+(1+y) d/dy)
        return [[(j+1)*(g[i-j] if i>=j else 0)+
                 j*(g[i-j+1] if j>0 and i>=j-1 else 0)
                 for j in range(n)] for i in range(n)]
    for k in range(1,n):
        c=(-1)**(k-1)*factorial(k)*comb(n,k+1)
        g[k]=(comb(n,k)*rho**k-coeff(B())[k])/c
    A=B()
    assert coeff(A)==[Q(comb(n,k)*rho**k) for k in range(n)]+[Q(factorial(n))]
    for i in range(n):A[i][i]-=rho
    H=[[g[i-j]+(g[i-j-1] if i>j else 0) if i>=j else 0
           for j in range(n)] for i in range(n)]
    for _ in range(n-1):
        H=[[sum(x*y for x,y in zip(r,c)) for c in zip(*H)] for r in A]
    return sum(H[i][i] for i in range(n))

# Interpolate at rho=0,...,10. Degree <= 10 by row minus column offsets.
tab=[value(Q(i)) for i in range(n)]
P=[Q(0)]*n
basis=[Q(1)]
for j in range(n):
    for i,x in enumerate(basis):
        P[i]+=x*tab[0]/factorial(j)
    tab=[v-u for u,v in zip(tab,tab[1:])]
    basis=[a-j*b for a,b in zip([Q(0)]+basis,basis+[Q(0)])]
print("ascending trace coefficients",*(str(v) for v in P))
lo,hi=Q(4),Q(6)
for _ in range(140):
    mid=(lo+hi)/2
    if mid**n<factorial(n):
        lo=mid
    else:
        hi=mid
assert lo**n<factorial(n)<hi**n
low=sum(a*(lo if a>=0 else hi)**k for k,a in enumerate(P))/factorial(n)
upp=sum(a*(hi if a>=0 else lo)**k for k,a in enumerate(P))/factorial(n)
assert Q(-17,10**11)<low<=upp<Q(-16,10**11)
print("-1.7e-10 < U < -1.6e-10, exact rational enclosure.")
