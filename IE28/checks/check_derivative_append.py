"""Exact rational leading obstruction after appending a distant derivative node."""
from fractions import Fraction as Q
from math import factorial, comb, lcm, gcd
from functools import reduce

if not __debug__:
    raise RuntimeError("Enable assertions when running this verification.")

def pencil(m,p,t):
    # Coordinates 1,z,...,z^(m-1) of the left interpolation polynomial, then y.
    A = [[Q(0) for _ in range(m+1)] for _ in range(m+1)]
    for i in range(m):
        for k in range(1,i+2):
            if k<m:
                A[i][k] = k*p[i+1-k]
    for k in range(m):
        A[m-1][k] -= m
        A[m][k] = t*(k-m)
    A[m-1][m] = m
    A[m][m] = t*m
    return A

def coeff(A):
    # Final-row recurrence for det(I+z A), leading principal blocks.
    polys=[[Q(1)]]
    for i,row in enumerate(A):
        v=polys[-1]+[Q(0)]
        b=Q(1)
        for j in range(i,-1,-1):
            for a,h in enumerate(polys[j]):
                v[a+i-j+1]+=row[j]*b*h
            if j:
                b*=-A[j-1][j]
        polys.append(v)
    return polys[-1]

def remainder(m,t):
    p=[Q(1)]+[Q(0)]*(m-1)
    for j in range(1,m):
        c=(-1)**(j-1)*factorial(j)*comb(m,j+1)
        p[j]=-coeff(pencil(m,p,t))[j]/c
    E=coeff(pencil(m,p,t))
    assert all(E[k]==0 for k in range(1,m)) and E[m+1]==0
    return E[m]

def polynomial(m):
    vals=[remainder(m,Q(i)) for i in range(m+1)]
    P=[Q(0)]*(m+1)
    basis=[Q(1)]
    for j in range(m+1):
        for i,x in enumerate(basis):
            P[i]+=x*vals[0]/factorial(j)
        vals=[v-u for u,v in zip(vals,vals[1:])]
        basis=[a-j*b for a,b in zip([Q(0)]+basis,basis+[Q(0)])]
    assert sum(P)==0
    H=[sum(P[k:]) for k in range(1,m+1)]
    assert all(h>0 for h in H) or all(h<0 for h in H)
    scale=reduce(lcm,(v.denominator for v in H))
    nums=[abs(int(v*scale)) for v in H]
    div=reduce(gcd,nums)
    return H[0]/(nums[0]//div),tuple(v//div for v in nums)

if __name__=="__main__":
    for m in range(2,11):
        scale,Qm=polynomial(m)
        print("m",m,"scale",scale,"ascending coefficients",Qm,flush=True)
