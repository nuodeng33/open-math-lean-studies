"""Check the constant quadratic residue and the fourteen sixfold poles."""
from pathlib import Path
from math import prod
import json
from flint import nmod_poly
from d1_horizontal_upper import universal_rows
from d1_horizontal_boundary import RAYS,toric
from d1_finite_poles import hyperbola
from d1_native_rur import F,p


def main():
    C,raw=universal_rows(with_last=True)
    V=list(C.gens());ep,gg,R,S,T,A,B,k,l=V[:9];a=A-2*k;b=B-2*l
    rows=[toric(C,f,RAYS[1]) for f in raw]
    def coeff(f,i,d):
        return C.from_dict({j[:i]+(0,)+j[i+1:]:c for j,c in f.to_dict().items() if j[i]==d})
    def at(f,with_T=False):
        if not f:return C.constant(0),0
        assert not f.degrees()[1]
        if with_T:
            z=V[:];z[4]=-5*a*S**3/8;f=f.compose(*z)
        assert f.degrees()[4]==0
        deg=int(f.degrees()[2])
        return sum((coeff(f,2,j)*a**(deg-j)*b**j for j in range(deg+1)),C.constant(0)),deg
    def parts(f):return [q for q,e in f.factor()[1] if q.degrees()[3]]
    H=(rows[1]-R*rows[0]).subs({1:0,4:0})
    J=(rows[3]-R*rows[2]).subs({1:0,4:0})
    assert not at(coeff(H,0,1))[0] and not at(coeff(J,0,1))[0]
    f=parts(at(rows[2].subs({0:0,1:0,4:0}))[0])[0]
    firsts=[at(z) for z in (coeff(J,0,2),H.subs({0:0}).derivative(2),
                              J.subs({0:0}).derivative(2),coeff(H,0,2))]
    (c1,i),(c2,j),(c3,m),(c4,y)=firsts
    d=max(i+j,m+y)
    pivot=c1*c2*a**(d-i-j)-c3*c4*a**(d-m-y)
    factors=pivot.factor()[1]
    n=next(z for z,e in factors if len(z)==21)
    assert raw[2].derivative(4).subs({0:1,1:0,4:0})==-B*n**3/8
    cubic=next(z for z,e in factors if z.degrees()[3]==3)
    assert not (pivot//cubic)%(B*a*n*S)
    fs=[coeff(f,3,j)/n**j for j in range(3)]
    assert fs==[128*b**2,-48*a*b,27*a**2]
    rem=[n*coeff(cubic,3,j)/n**j for j in range(4)]
    small=sum((v*V[2]**i for i,v in enumerate(rem)),C.constant(0))
    generic=hyperbola(small)
    ranges=[(min(k[1] for k in generic if k[0]==j),max(k[1] for k in generic if k[0]==j))
            for j in range(4)]
    assert ranges==[(-7,-1),(-5,2),(-3,4),(-1,6)]
    # n*S=(B-2l)/(A-2k) * z = gamma*z/x^2. Let z satisfy
    # 27 z²−48 z+128=0. Then x^7*I(x,z) reduces to a pair of degree <=7.
    doc=json.loads(Path(__file__).with_name("d1-820-rur.json").read_text())
    Y=doc["Y"];gamma=(7*Y[2]*Y[3]-8*Y[5])*pow(15,-1,p)%p
    pa=[Y[2],Y[3],gamma]+[Y[j] for j in range(4,18) if j!=5]
    terms=[[0]*8 for _ in range(4)]
    for k,c in generic.items():
        j,ex=k[:2];ee=ex-2*j+7
        w=c.numerator*pow(c.denominator,-1,p)%p
        w*=gamma**j*prod(pow(t,int(u),p) for t,u in zip(pa,k[2:]))
        terms[j][ee]=(terms[j][ee]+w)%p
    c0,c1,c2,c3=map(lambda q:nmod_poly(q,p),terms)
    h0=-128*pow(27,-1,p)%p;h1=48*pow(27,-1,p)%p
    c0+=h0*c2+h0*h1*c3;c1+=h1*c2+(h0+h1*h1)*c3
    poly=27*c0*c0+48*c0*c1+128*c1*c1
    assert poly.degree()==14 and poly.gcd(poly.derivative()).degree()==0 and c1.gcd(poly).degree()==0
    F.m=poly
    x=F(nmod_poly([0,1],p));z=-F(c0)/F(c1)
    af,bf=(Y[2]+x)/4,(Y[3]+gamma/x)/4
    kf,lf=(Y[2]-3*af)/2,(Y[3]-3*bf)/2
    pars=[af,bf,kf,lf]+[Y[j] for j in range(4,18) if j!=5]
    def val(f,zs):
        cache={};v=F(0)
        for e,c in f.to_dict().items():
            t=F(int(c.numerator)*pow(int(c.denominator),-1,p)%p)
            for i,j in enumerate(e):
                if j:
                    if (i,j) not in cache:cache[i,j]=F(zs[i])**int(j)
                    t*=cache[i,j]
            v+=t
        return v
    nn=val(n,[0]*5+pars);s0=z*(bf-2*lf)/((af-2*kf)*nn)
    coords=[F(0),F(0),(bf-2*lf)/(af-2*kf),s0,-5*(af-2*kf)*s0**3/8]+pars
    assert not any(val(row,coords) for row in rows[:5])
    val(rows[5],coords).inv()
    print("The cone has residue field sqrt(-5); generic second-jet norm has degree 14.")
    print("All fourteen ordinary poles of Y15 on this cone have order 6.")


if __name__=="__main__":main()
