"""Physical heads of a C divisor involving Y5, with Y3,Y6 free.
All computations take place over Q. The variable v is the linear coefficient,
not its ratio with u as in c_mixed_vertical.py.
"""
import sympy as sp
from c_mixed_vertical import qs,i5,i6,i3,R11

a,b,d,u,v,z,y,p,m,c=sp.symbols("a b d u v z y p m c")
wt=[2,3,4,6,1,8,2,3,5,4,*range(6,33)]


def head(f,order,odd=True):
    # Check every original monomial, even those that disappear upon scaling.
    result=0
    for mm,k in f.to_dict().items():
        assert len(mm)==len(wt) and sum(w*j for w,j in zip(wt,mm))==order
        A,B,D,U,V,C,T,Y=mm[:8]
        assert U>=V and (B+V+Y+mm[8]+sum(mm[11::2]))%2==int(odd)
        if T or any(mm[8:]) or B+V+Y!=int(odd):
            continue
        result+=sp.Rational(str(k))*a**A*b**B*d**D*u**(U-V)*v**V*c**C*y**Y
    return sp.expand(result)


r=[head(f,k) for f,k in zip(qs[:3],(25,33,35))]
t6,t5,t3=head(qs[4],6,False),head(qs[5],7),head(qs[6],9)
normal_t=t5+z*t6+m*t3
normal_i=head(i5,27)+z*head(i6,26,False)+m*head(i3,29)
rw=head(R11,13)
assert [f.degrees()[5] for f in qs[:3]]==[2,3,3]
assert max(f.degrees()[5] for f in (i5,i6,i3))==3


def unit(fs,*vs):
    assert list(sp.groebner([sp.cancel(f) for f in fs],*vs,domain=sp.QQ))==[1]


def check():
    # u != 0 and d = 1. First take a != 0. The leading linear system
    # fixes b,v,y,z upon setting p=1. See CFifthNormal.lean.
    ss={d:1,m:-1/u,b:-(a+2*u)/(2*u),v:-sp.Rational(1,2),
        y:-(5*a+6*u)/(2*u),z:-1/(2*u)}
    assert sp.factor(normal_t.subs(ss)+5*a**3*(u-a)/(32*u**2))==0
    f,g,h=[sp.cancel(q.subs(ss).subs(u,a)) for q in [r[0],r[1],normal_i]]
    unit([f/a,g/a,h],a,c)
    unit([f.coeff(c,2)/a,g.coeff(c,3)/a],a)
    # u != 0 and d = 0 with a = 1.
    ss={a:1,d:0,m:0,b:1,y:3,z:0,v:0}
    fs=[sp.expand(q.subs(ss)) for q in [*r,normal_i]]
    unit(fs,u,c)
    assert fs[-1].coeff(c,3)==1
    # u = 0, a != 0, normal coordinate m at infinity.
    assert sp.factor((t3+z*t6).subs({v:-z*d,u:0,y:5*b+2*z})-5*a**3*(b+z)/16)==0
    print("Sixth coefficient at scale excluded, including the projective constant.")

    # u != 0, a = 0, d = 1. The infinite-constant case needs y=4b.
    ss={m:-1/u,d:1,a:0,z:b/(2*u),v:b/2}
    q=sp.expand(r[0].subs(ss))
    assert sp.expand(q.coeff(c,2)-3*u*(4*b-y))==0
    assert sp.expand(q.subs(y,4*b)+2*u**3*b)==0
    assert sp.factor(rw.subs(ss)-3*u*(y-4*b)/4)==0
    # u = 1, a = d = 0. Finite c implies c=0, v=0 and y=5b.
    ss={a:0,d:0,u:1,m:0,z:-v}
    fs=[sp.expand(q.subs(ss)) for q in r]
    assert sp.factor(sp.Matrix(fs).jacobian([b,y,v]).det()-9*c**4)==0
    assert not any(sp.expand(q.subs(c,0)-k) for q,k in zip(fs,[4*v,3*(5*b-y)/2,0]))
    print("Quadratic coefficient at scale: finite-constant necessary conditions verified.")


if __name__=="__main__":
    check()
