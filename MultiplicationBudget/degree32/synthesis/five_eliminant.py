"""Reproduce the two-variable eliminant at the supplied F_1009 target.

Optional python-flint 0.9+ computation (around one second); the unconditional
degree lower bound only uses the independent standard-library RUR verifier.
"""
import json
from pathlib import Path
from flint import nmod_mpoly_ctx


P=1009
ctx=nmod_mpoly_ctx.get(("A","a","d"),P)
Avar,avar,dvar=ctx.gens()
ONE=ctx.constant(1)


def polynomial(x):
    return x if type(x)==type(ONE) else ctx.constant(x%P)


class Frac:
    """Reduced rational functions of three independent coordinates."""
    def __init__(self,n=0,d=1):
        if isinstance(n,Frac):
            self.n,self.d=n.n,n.d
            return
        n,d=polynomial(n),polynomial(d)
        if not d:
            raise ZeroDivisionError
        if not n:
            self.n,self.d=ctx.constant(0),ONE
            return
        if d!=ONE:
            g=n.gcd(d)
            n,d=n/g,d/g
            k=pow(int(d.leading_coefficient()),-1,P)
            n,d=n*k,d*k
        self.n,self.d=n,d

    def __add__(x,y):
        y=Frac(y)
        return Frac(x.n*y.d+y.n*x.d,x.d*y.d)
    __radd__=__add__

    def __neg__(x):
        return Frac(-x.n,x.d)

    def __sub__(x,y):
        return x+(-Frac(y))

    def __rsub__(x,y):
        return Frac(y)+(-x)

    def __mul__(x,y):
        y=Frac(y)
        return Frac(x.n*y.n,x.d*y.d)
    __rmul__=__mul__

    def __truediv__(x,y):
        y=Frac(y)
        return Frac(x.n*y.d,x.d*y.n)

    def __rtruediv__(x,y):
        return Frac(y)/x

    def __pow__(x,n):
        return Frac(x.n**n,x.d**n)


def series(Y,A,chi,s,c2,c1,n):
    c={2:A,4:s,5:chi,6:c2,7:c1}
    ratio,W,T=[Frac(1)],[Frac(1)],[Frac(1)]
    for j in range(1,n+1):
        ratio.append(Y[j]-sum((v*ratio[j-i] for i,v in c.items() if i<=j),Frac()))
        W.append((ratio[j]-sum((W[i]*W[j-i] for i in range(1,j)),Frac()))/2)
        if j<=9:
            T.append(W[j]-sum((v*T[j-i] for i,v in c.items() if i<=j),Frac()))
    return W,T


def equations(Y):
    A,a,d=map(Frac,(Avar,avar,dvar))
    l=Frac(Y[3])/2
    k=(Y[2]-3*A)/2
    chi=(Y[5]-(Y[2]+3*A)*l)/3
    h=chi-A*l+2*k*l
    t5=chi/a-2*l*a*a*d

    def shape(s):
        t6=(s-A*A)/a-d*(a*a*(2*k-A)+3*a)
        _,b=series(Y,A,chi,s,0,0,7)
        c2=2*(b[6]-t6)/3
        c1=2*(b[7]-t5)/3
        _,b=series(Y,A,chi,s,c2,c1,9)
        err=a*(b[9]+A*b[7])-(c1-A*chi)+d*(a**3*(2*k*l-chi)+3*a*a*l)
        return err,c2,c1,t6

    s=-shape(0)[0]/(3*a*h/2+2*l)
    err,c2,c1,t6=shape(s)
    assert not err.n
    W,T=series(Y,A,chi,s,c2,c1,17)
    w=-2*d*d*(l+a*chi-2*l*a**4*d)/h
    return tuple(p.n for p in
                 (W[13],(W[14]+w)*t5-W[15]*t6,(W[17]-l*w)*t5-W[15]*T[9]))


def primitive_part(poly):
    # At this specified target, horizontal factors are distinguished
    # from the guard factors by their positive degrees in both A and a.
    choices=[g for g,_ in poly.factor()[1] if min(g.degrees()[:2])>1]
    assert len(choices)==1
    return choices[0]


def lead_d(f):
    deg=f.degrees()[2]
    return ctx.from_dict({(i,j,0):int(v) for (i,j,k),v in f.to_dict().items() if k==deg})


def main():
    doc=json.loads(Path(__file__).with_name("five-third-rur.json").read_text())
    f,g,h=equations(list(reversed(doc["head"])))
    assert [x.degrees() for x in (f,g,h)]==[(7,9,2),(13,17,4),(13,18,4)]
    first=primitive_part(f.resultant(g,2))
    def pseudo_remainder(x):
        while x and x.degrees()[2]>=2:
            x=lead_d(f)*x-lead_d(x)*dvar**(x.degrees()[2]-2)*f
        return x
    second=primitive_part(pseudo_remainder(g).resultant(pseudo_remainder(h),2))
    elim=first.resultant(second,1)
    assert first.degrees()==(32,25,0) and second.degrees()==(27,22,0)
    counts={}
    for factor,n in elim.factor()[1]:
        counts[n]=counts.get(n,0)+int(factor.degrees()[0])
    assert counts=={1:281,2:164,14:1,38:1,56:3}
    print("Finite-field two-variable bidegrees (32,25), (27,22); eliminant degree",elim.degrees()[0])
    print("Geometric A counts by eliminant multiplicity:",counts)


if __name__=="__main__":
    main()
