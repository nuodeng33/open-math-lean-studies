"""Hoggatt coefficients and a grading obstruction. Standard library."""
from math import comb, factorial, prod
from fractions import Fraction as Q

def a(m,k,n=7):
    return prod(Q(factorial(2*m+i)*factorial(i),
                  factorial(k+i)*factorial(2*m-k+i)) for i in range(n))

def decompose(m,n=7):
    v=[a(m,k,n) for k in range(2*m+1)]
    assert v==v[::-1]
    g=[0]*(m+1)
    for j in range(m,-1,-1):
        c=v[m+j]
        assert c.denominator==1 and c>0
        g[j]=int(c)
        for k in range(2*j+1):
            v[m-j+k]-=c*comb(2*j,k)
    assert not any(v)
    return g

if __name__=="__main__":
    if not __debug__:raise SystemExit('Run without -O')
    for m in range(1,13):
        g=decompose(m)
        assert g[-1]==1
        if m<=4:
            print("Copies",m,"coefficients by increasing elliptic power",g)
    assert decompose(2)==[302,116,1]
    m=819
    defect=comb(m*m+2,3)-comb(m+6,7)
    print("degree six obstruction at 819:",defect)
    assert defect==-12635439320439
