"""Birational normalized A chart and the two sextic equations over Q(S)."""
import sympy as sp
from flint import fmpq

from a_shift_high import ee, ctx, u, w, K
from a_shift_zero import wall, names, symbols

_,U,W,L,G,B,A=names[:7]
s7,s9,s10,s11,s12,s13,s14=names[14],*names[16:22]
r11,r13,r14,r15=names[30],*names[32:35]
x,y,z=sp.symbols('x y z')
ratios={r11:x,r14:y,r13:z,r15:1}


def chart(pp,d):
    dd={}
    for mm,cc in pp.to_dict().items():
        k=mm[0]+sum(mm[2:5])-d
        assert k>=0
        dd[k,*mm[1:]]=cc
    return ctx.from_dict(dd)


def graph():
    piv=[30,29,28,26,25,24,22]
    for i,(pp,p) in enumerate(zip(ee,piv)):
        assert pp.derivative(p)==[K,K**2,K**2,K**2,2*w*K**3,2*u*K**3,2*u*K**3][i]
        assert not any(pp.derivative(c) for c in piv[i+1:])
    rows=[chart(pp,1 if i<4 else 2) for i,pp in enumerate(ee)]
    point={i:0 for i in range(35)}
    point.update({6:2,5:3,1:1,3:5,2:7,4:2,**{7+j:j-8 for j in range(10,15)}})
    point.update({j:fmpq(*map(int,rat.split('/'))) for j,rat in
                  [(34,'4/1'),(32,'33/1'),(33,'129/5'),(16,'-478/5'),(14,'-165/2'),(30,'348/5')]})
    assert not any(pp.subs(point) for pp in rows)
    jac=sp.Matrix([[sp.Rational(str(pp.derivative(i).subs(point))) for i in range(7)]
                   for pp in rows])
    assert jac.det()==-sp.Rational(6075086709522,625)
    assert [j for j in range(7,35) if any(pp.subs({0:0}).derivative(j) for pp in rows)]==[
        14,16,17,18,19,20,21,30,32,33,34]
    print("Seven graph pivots and transverse axis Jacobian verified.")
    return [symbols(pp.subs({0:0})) for pp in rows]


def axis(rows):
    # Keep the amplitude tau symbolic until independence has been checked.
    sub={r15:U*(3*B-s13),G:(s14-A)*U/2}
    v=[vv.subs(sub).expand() for vv in rows]
    rs={}
    assert not v[1] and not v[2]
    for row,col,slope in [(3,32,-U),(4,2,-2*U**3),(5,16,-2*U**3),(6,14,-2*U**3),(0,30,1)]:
        var=names[col]
        assert sp.expand(v[row].diff(var)-slope)==0
        root=sp.cancel(-v[row].subs({var:0})/slope)
        rs[var]=root
        v=[sp.cancel(vv.subs({var:root})) for vv in v]
    assert not any(v)
    assert sp.cancel(rs[s9].diff(L)-(3*B-s13))==0
    assert sp.cancel(rs[r13].diff(A)+3*U*(5*B-s13)/2)==0
    u0=r15/(3*B-s13)
    a0=(-2*r13*s13+6*r13*B+2*r15*s11+r15*s13*s14-9*r15*s14*B)/(3*r15*(s13-5*B))
    assert sp.cancel(rs[r13].subs({U:u0,A:a0})-r13)==0

    def num(jj):
        return sp.cancel(rs[jj].subs({U:u0,A:a0}))
    l0=sp.cancel((s9-num(s9).subs(L,0))/(3*B-s13))
    out=[]
    for tag in (s7,r11):
        val=sp.cancel(num(tag).subs(L,l0)/r15**int(tag==r11))
        f=sp.cancel(val.subs({r13:z*r15,r14:y*r15}))
        assert not f.has(r15)
        out.append(f)
    f,g=out
    assert not f.has(y) and sp.cancel(g.diff(y)-5*(s13-B)/4)==0
    d=5*B-s13
    e=3*B-s13
    m=sp.cancel(216*d**3*f)
    n=sp.cancel(12*d**2*e**2*g)
    assert sp.Poly(m,B).degree()==6 and sp.Poly(m,B).LC()==16875
    assert sp.Poly(n,B).degree()==5 and sp.Poly(n,B).LC()==-3375*y
    chi=2*z*s13-5*s11+2*s13*s14
    assert sp.cancel(m.subs(B,s13/5)+8*s13*chi**3/125)==0
    assert sp.cancel(n.subs(B,s13/5)+8*s13**2*chi**2/125)==0
    assert sp.cancel(n.subs(B,s13/3).diff(s9)-16*s13**3/3)==0
    assert m.is_polynomial(B,z) and n.is_polynomial(B,z,y)
    assert sp.Poly(m.subs(B,s13/3),z).degree()==1
    assert sp.cancel(f.diff(B).subs(B,s13/3).diff(s10))==sp.Rational(1,2)
    assert not (m.has(s7) or n.has(s7))
    # At chi=0 and d=0 there is no pole on any sheet. Keep both variables.
    c,t=sp.symbols("c t")
    for poly,deg in [(m,3),(n,2)]:
        num0=sp.cancel(poly.subs({B:(t+s13)/5,z:(c+5*s11-2*s13*s14)/(2*s13)}))
        assert min(sum(mm) for mm in sp.Poly(num0,t,c).monoms())>=deg
    print("Axis functions of degrees 6 and 5. Both exceptional denominators checked.")
    return m-216*d**3*s7,12*d**2*e**2*x-n


def sigma():
    h,(f,g)=wall()
    d=4*s11-3*s13*s14
    for poly in (f,g):
        pp=poly.as_expr()
        assert sp.expand(pp-r15*pp.subs(ratios).subs({x:r11/r15,y:r14/r15,z:r13/r15}))==0
    assert sp.expand(f.LC()+675*r15*s13)==sp.expand(f.TC()-100*r15*d**3)==0
    assert sp.expand(f.as_expr().diff(r13)-1152*h**4*d)==0
    assert sp.expand(g.as_expr().diff(r11)-4608*h**4*d)==0
    assert not f.as_expr().has(r11) and not g.as_expr().has(r13)
    print("Sigma homogeneity, degree six and unit endpoint coefficients checked.")
    return h,f.as_expr().subs(ratios),g.as_expr().subs(ratios)


if __name__=="__main__":
    sigma()
    axis(graph())
