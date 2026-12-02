"""Check the 12-fold terminal angle against actual division over Q[q,1/q].

Only the leading angular rows are tested here. Hensel lifting and the
generic nonvanishing arguments are given in q-pole-deep.md.
"""
from fractions import Fraction as F


class Laurent:
    def __init__(self, value=0):
        if isinstance(value,Laurent):
            self.c=value.c
        elif isinstance(value,dict):
            self.c={i:F(a) for i,a in value.items() if a}
        else:
            self.c={0:F(value)} if value else {}

    def __add__(self,other):
        values=self.c.copy()
        for i,a in Laurent(other).c.items():
            values[i]=values.get(i,0)+a
        return Laurent(values)
    __radd__=__add__

    def __neg__(self):
        return Laurent({i:-a for i,a in self.c.items()})

    def __sub__(self,other):
        return self+(-Laurent(other))

    def __rsub__(self,other):
        return (-self)+other

    def __mul__(self,other):
        values={}
        for i,a in self.c.items():
            for j,b in Laurent(other).c.items():
                values[i+j]=values.get(i+j,0)+a*b
        return Laurent(values)
    __rmul__=__mul__

    def __truediv__(self,other):
        return self*(1/F(other))

    def at_infinity(self,order):
        assert all(i<=order for i in self.c), (order,self.c)
        return self.c.get(order,0)


def power(j):
    return Laurent({j:1})


def add(*arrays):
    return [sum((p[j] for p in arrays if j<len(p)),Laurent()) for j in range(max(map(len,arrays)))]


def scale(p,a):
    return [a*x for x in p]


def mul(p,r):
    a=[Laurent()]*(len(p)+len(r)-1)
    for i,v in enumerate(p):
        for j,w in enumerate(r):
            a[i+j]=a[i+j]+v*w
    return a


def divide(p,monic):
    r=p[:]
    quotient=[Laurent()]*max(0,len(p)-len(monic)+1)
    for i in reversed(range(len(quotient))):
        quotient[i]=r.pop()
        for j,c in enumerate(monic[:-1]):
            r[i+j]=r[i+j]-quotient[i]*c
    return quotient,r


def main():
    A,k,l,s,c1=map(F,(1,2,3,2,0))
    K,L=2*k-A,2*l
    T6=F(2)
    n=-L*T6
    χ=-l*K
    f1=c1+l*s
    den=f1-l*A*A-3*k*χ
    η=L*K/den
    a=-2/T6
    b=L*a**3/(L+2*χ*η)
    H=n*a/(b*η)
    b1=n
    m=-L*T6
    sig1=n*T6/4
    q=power(1)
    y=η*power(3)
    B=b1/η*power(-2)
    h=H/η*power(-5)
    sig=sig1/η*power(-2)
    T5=m/η*power(-1)
    chi=h+A*l+B*k-2*k*l
    octic=list(map(Laurent,[0,c1,3,chi,s,B,A,0,1]))
    quart=list(map(Laurent,[1,l,k,0,1]))
    T3=(A-k)*T5+(B-l)*T6-2*sig
    W=add(mul(octic,quart),list(map(Laurent,[3,1,2,T3,4,T5,T6])))
    Hpoly,_=divide(mul(octic,octic),W)
    neg=[Laurent(2),Laurent(5),Laurent(-2),Laurent(1),-h*power(2)/2]
    w=neg+W
    target=mul(octic,mul(w,w))[10:]
    base=add(W,scale(octic,q),scale(Hpoly,power(2)/2))
    V,J=divide(divide(target,base)[0],base)
    M,_=divide(base,V)
    u=a*q*y
    c=b*(η**3)*power(9)
    def rows(angle):
        z=J[9]/2+angle*power(-2)/2
        D=add(base,scale(M,u),[c,z,y])
        _,r=divide(target,D)
        return [r[i]-r[8]*V[i] if i<=8 else r[i] for i in (11,10,9,7,6,5,3)]
    first=rows(0)
    angle=-first[2].at_infinity(7)/(b*η**3)
    result=rows(angle)
    assert result[0].at_infinity(5)==0
    assert result[1].at_infinity(12)==2*b*η**4
    assert result[2].at_infinity(7)==0
    assert result[3].at_infinity(10)==0
    assert result[4].at_infinity(13)==0
    assert result[5].at_infinity(12)==0
    reduced=result[6]+l*result[4]
    # r=(T3+j/2)/T6; the c*u component is removed exactly.
    j=J[11]
    reduced=reduced-((T3+j/2)/T6+l)*result[4]
    assert reduced.at_infinity(12)==0
    print("Terminal angle η,a,b,H:",η,a,b,H)
    print("Ninth-row correction:",angle,"; tenth-row degree and leading coefficient:",12,2*b*η**4)


if __name__=="__main__":
    main()
