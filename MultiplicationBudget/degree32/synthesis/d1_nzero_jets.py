"""Universal angular identities and first variation at the double n=0 chart."""
from d1_nzero import system,initial,CASES


class Rational:
    """A fraction in the universal polynomial ring; denominators are checked below."""
    ring=None
    def __init__(self,p,q=None):
        if isinstance(p,Rational):
            self.p,self.q=p.p,p.q;return
        one=self.ring.constant(1)
        if not isinstance(p,type(one)):p=self.ring.constant(p)
        if q is None:q=one
        if p and q!=one:
            divisor=p.gcd(q);p=p/divisor;q=q/divisor
        elif not p:q=one
        assert q
        lead=q.leading_coefficient();self.p,self.q=p/lead,q/lead
    def __add__(self,b):
        b=Rational(b);return Rational(self.p*b.q+b.p*self.q,self.q*b.q)
    __radd__=__add__
    def __neg__(self):return Rational(-self.p,self.q)
    def __sub__(self,b):return self+-Rational(b)
    def __rsub__(self,b):return Rational(b)-self
    def __mul__(self,b):
        b=Rational(b);return Rational(self.p*b.p,self.q*b.q)
    __rmul__=__mul__
    def __truediv__(self,b):
        b=Rational(b);return Rational(self.p*b.q,self.q*b.p)
    def __pow__(self,n):return Rational(self.p**n,self.q**n)
    def __bool__(self):return bool(self.p)


def angular_identity():
    case=CASES[2];C,rows=system(case[0]);Rational.ring=C
    u,v,s,t,g,A,B,k,l=C.gens()[:9]
    b0=C.gens()[C.names().index("P13")]
    a,b=A-2*k,B-2*l
    zeroth=[initial(C,f,case)[0] for f in rows]
    first=[initial(C,f,case,1)[0] for f in rows]
    p=(3*s*s+8*b0*s+32*b0*b0)/8
    U=Rational(1,2*b);T=Rational(-5*a*b*s**3/4);G=Rational(-2*a*b*p)
    V=Rational(0)
    def val(f):
        # Substitute U,V,T,G simultaneously; s remains an indeterminate.
        data={}
        for mon,c in f.to_dict().items():
            angle=tuple(mon[j] for j in (0,1,3,4));e=list(mon)
            e[0]=e[1]=e[3]=e[4]=0
            data.setdefault(angle,{})[tuple(e)]=c
        out=Rational(0)
        for angle,d in data.items():
            part=Rational(C.from_dict(d))
            for z,j in zip((U,V,T,G),angle):
                if j:part=part*z**int(j)
            out+=part
        return out
    V=-val(zeroth[1])/val(zeroth[1].derivative(1))
    for i in (0,1,2,4,5):assert not val(zeroth[i])
    phi=s*s+16*b0*s-96*b0*b0
    extra=val(zeroth[3])
    quotient,rem=divmod(extra.p,phi)
    assert not rem and quotient.degrees()[2]==0
    def J(i,j):return val(zeroth[i].derivative(j))
    def f1(i):return val(first[i])
    det=J(2,0)*J(4,4)-J(4,0)*J(2,4)
    dU=(J(2,4)*f1(4)-J(4,4)*f1(2))/det
    dT=-(f1(0)+J(0,0)*dU)/J(0,3)
    dY=f1(5)+J(5,0)*dU+J(5,3)*dT
    assert dY and not dY.p%phi
    assert all(y.q.gcd(phi).degrees()[2]==0 for y in (U,V,T,G,extra,det,dU,dT,dY))
    assert det.p.gcd(phi).degrees()[2]==0 and J(0,3).p.gcd(phi).degrees()[2]==0
    print("Quadratic S^2+16*b0*S-96*b0^2; both negative-third and negative-second jets vanish.")


if __name__=='__main__':angular_identity()
