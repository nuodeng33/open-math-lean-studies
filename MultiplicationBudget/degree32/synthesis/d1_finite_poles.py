"""Count the 33 finite ordinary t-poles of the degree-40 x-projection."""
from fractions import Fraction
from functools import lru_cache
from math import comb
from pathlib import Path
import json
from flint import nmod_poly
from d1_horizontal_upper import universal_rows


@lru_cache(None)
def expansion(a,k):
    """Coefficients for ((d+x)/4)^a ((d-3x)/8)^k."""
    return [Fraction(sum(comb(a,u)*comb(k,j-u)*(-3)**(j-u)
                         for u in range(max(0,j-k),min(a,j)+1)),2**(2*a+3*k))
            for j in range(a+k+1)]


def hyperbola(f):
    """Expand A,k and B,l with independent d,e,gamma, collecting all cancellations."""
    ans={}
    for key,co in f.to_dict().items():
        u,v,s,t,g,A,B,k,l,*tail=key
        assert not (u or v or t or g)
        co=Fraction(int(co.numerator),int(co.denominator))
        for i,a in enumerate(expansion(int(A),int(k))):
            for j,b in enumerate(expansion(int(B),int(l))):
                if a and b:
                    index=(int(s),i-j,int(A+k)-i,int(B+l)-j,j,*tail)
                    ans[index]=ans.get(index,0)+co*a*b
    return {k:v for k,v in ans.items() if v}


def run(slope=0):
    ring,raw=universal_rows(slope=slope)
    F=[]
    for f in raw[2:4]:
        factors=f.subs({0:0,1:0,4:0}).factor()[1]
        assert len(factors)==2 and all(e==1 for _,e in factors)
        F.append(next(p for p,_ in factors if p.degrees()[2]))
        n=next(p for p,_ in factors if not p.degrees()[2])
    reduced=[]
    for f in F:
        co=[ring.from_dict({k[:2]+(0,)+k[3:]:c for k,c in f.to_dict().items() if k[2]==j})
            for j in range(3)]
        assert all(not c%n**j for j,c in enumerate(co))
        reduced.append([c/n**j for j,c in enumerate(co)])
        assert not co[2]%(ring.gen(6)+slope*ring.gen(5))
    a,b=reduced
    assert not (a[2]*b[0]-b[2]*a[0])%n and not (a[2]*b[1]-b[2]*a[1])%n

    both=[hyperbola(f) for f in F]
    ranges=[[(min(k[1] for k in ff if k[0]==j),max(k[1] for k in ff if k[0]==j))
            for j in range(3)] for ff in both]
    expected_ranges=[[(-9,11),(-9,9),(-6,7)],[(-10,10),(-8,8),(-8,5)]]
    if slope:
        expected_ranges=[[(-10,12),(-9,10),(-6,8)],[(-10,11),(-9,9),(-8,6)]]
    assert ranges==expected_ranges
    doc=json.loads(Path(__file__).with_name("d1-820-rur.json").read_text())
    p=doc["p"];Y=doc["Y"]
    gamma=(7*Y[2]*Y[3]-8*Y[5])*pow(15,-1,p)%p
    par=[Y[2],Y[3],gamma]+[Y[i] for i in range(4,17) if i!=5]
    def at(ff,j,offset):
        c=[0]*(max(k[1] for k in ff if k[0]==j)+offset+1)
        for k,q in ff.items():
            if k[0]!=j:continue
            v=q.numerator*pow(q.denominator,-1,p)%p
            for x,i in zip(par,k[2:]):v=v*pow(x,int(i),p)%p
            c[k[1]+offset]=(c[k[1]+offset]+v)%p
        return nmod_poly(c,p)
    x=nmod_poly([0,1],p)
    a,b=[[at(f,j,t) for j in range(3)] for f,t in zip(both,[9+int(bool(slope)),10])]
    l0=a[2]*b[0]-b[2]*a[0];l1=a[2]*b[1]-b[2]*a[1]
    resultant=(a[2]*l0*l0-a[1]*l0*l1+a[0]*l1*l1)//a[2]
    nx=at(hyperbola(n),0,3);bx=slope*x*x+(Y[3]+slope*Y[2])*x+gamma
    c,rem=divmod(resultant,x**(4 if slope else 2)*bx*nx**6)
    assert not rem and c.degree()==(36 if slope else 33) and c.gcd(c.derivative()).degree()==0
    assert (x*bx*nx*a[2]*b[2]*l1).gcd(c).degree()==0
    print("Ordinary finite t-pole centres: two quadratic row supports",ranges)
    print(f"Sylvester degree {resultant.degree()}, exactly {c.degree()} simple poles.")


if __name__=="__main__":run()
