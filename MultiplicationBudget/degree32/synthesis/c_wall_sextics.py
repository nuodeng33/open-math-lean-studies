"""Exact degrees of the three vertical C wall projections.
No solver, approximate roots, or assumed generic fiber size.
"""
from c_fifth_tie import *
from c_mixed_vertical import U,V as Vr,coef,ctx,J
from flint import fmpq
import sympy as sp
q6=2*k-A
q5=2*l-B
f=r11-2*t6*t5/3
assert max(f.degrees()[3:6])==0
theta=-3*f/2
p=g+q6*t5+q5*t6
assert j7.derivative(5)==-p and r10.derivative(5)==-t6 and r9.derivative(5)==-t5
jj=j7.subs({5:0})
hi=[p*r10-t6*j7,p*r9-t5*j7]
hi.append(q5*hi[0]-q6*hi[1])
def tr(pp):
 a0=t6.subs({3:0,4:0})*2/3-2*U/3
 a1=t5.subs({3:0,4:0})*2/3-2*Vr/3
 # replace U,V(old U*V) with a0,a1
 new=ctx.from_dict({(m[0],m[1],m[2],m[3]-m[4],*m[4:]):cf for m,cf in pp.to_dict().items()})
 ar=list(ctx.gens())
 ar[3],ar[4]=a0,a1
 return new.compose(*ar)
def span(pp):
 return min(mm[3]-mm[4] for mm in pp.monoms()),max(mm[3]-mm[4] for mm in pp.monoms())


def high():
    assert tr(t6)==U and tr(t5)==Vr
    assert theta.derivative(2).derivative(2)==9*h/4
    assert g.derivative(2)==3*h/2 and g.derivative(13)==sp_to_q(1,2)
    assert max(g.degrees()[3:6])==0
    assert theta.derivative(17)==sp_to_q(-3,2)
    assert jj.derivative(21)==1
    assert r10.derivative(18)==1 and r9.derivative(19)==1
    assert not r10.derivative(19) and not r9.derivative(18)
    for f0 in (p,theta,jj,*hi):
        assert not any(f0.derivative(i) for i in range(22,37))
    assert ps0[0].derivative(22)==ps0[1].derivative(23)==-1
    assert not ps0[0].derivative(23) and not ps0[1].derivative(22)
    assert all(not f0.derivative(i) for f0 in ps0[:2] for i in range(24,37))
    assert qs[0].derivative(29)==1
    assert qs[0].derivative(25)==A**2-D
    assert qs[0].derivative(23)==-A**3+2*A*D+B**2-U
    assert qs[0].derivative(22)==2*A**2*B-A**2*Y-A*B*T+2*A*J+2*B*D-U*Vr
    assert jred.derivative(5).derivative(21)==sp_to_q(1,2)
    for i,q0 in enumerate((q6,q5)):
        assert coef(ps0[i],5,2)==-3*q0/4
    print("Hyperbola, affine constant, high pivots and two separating derivatives checked.")


def sp_to_q(n,d):
    return fmpq(n,d)


def end_coeffs(i,ff):
    if i==2:
        ar=list(ctx.gens())
        ar[8]=(A*Y+B*T-4*A*B)/2
        ff=ff.compose(*ar)
    assert span(ff)==(-3,3)
    def get(j):
        return ctx.from_dict({mm:v0 for mm,v0 in ff.to_dict().items()
                              if mm[3]-mm[4]==j}).subs({3:1,4:1})
    assert not any(m[3]+m[4]>3 for m in ff.monoms())
    assert get(-3)==[q6/3,-q5/3,2*q6*q5/3][i]
    assert get(3)==[(2*J-A*Y)/6,-q5*(5*B-Y)/6,q6*q5*(6*B-Y)/6][i]


def initial(f,wt,bound,point):
    # The order bound uses the full symbolic polynomial; the values
    # of the leading coefficients alone are tested at a rational point.
    def weight(m):
        return sum(i*k for i,k in zip(wt,m[2:6]))
    assert all(weight(m)<=bound for m in f.monoms())
    sf=ctx.from_dict({m:k for m,k in f.to_dict().items() if weight(m)==bound}).subs(point)
    return sum(sp.Rational(str(k))*x**m[3]*v**m[4]*s**m[5] for m,k in sf.to_dict().items())


def strip(f):
    f=sp.Poly(sp.cancel(f).as_numer_denom()[0],x,domain=sp.QQ)
    assert f
    while not f.nth(0):
        f=f.exquo(sp.Poly(x,x,domain=sp.QQ))
    return f


def edges():
    # wt = (D,X,W,c), followed by orders of p,j0,H_i,output pole
    # in half-integer units, then number of Laurent roots with D fixed.
    cases=[
      [(2,2,4,2,6,8,8,3),(4,0,4,4,8,12,12,1),(1,3,3,3,6,9,8,2)],
      [(2,2,4,2,6,8,8,3),(0,4,4,4,8,12,10,1),(3,1,3,3,6,9,8,2)],
      [(2,2,4,2,6,8,10,4),(4,0,4,4,8,12,14,1),(0,4,4,4,8,12,14,1)]]
    for i,rws in enumerate(cases):
        pt={j:0 for j in range(37) if j not in (2,3,4,5)}
        pt.update({0:2,1:3,6:1,7:2,8:fmpq(-17,2) if i==2 else -1})
        assert (2*chi-A*B).subs(pt)==0 if i==2 else (2*chi-A*B).subs(pt)!=0
        fs=[tr(f0) for f0 in (theta,p,jj,hi[i],(ps0[0],ps0[1],jred)[i])]
        end_coeffs(i,fs[3])
        degree=0
        for nx,ny,nc,np,nj,nh,no,count in rws:
            wt=(2,nx,ny,nc)
            assert nx+ny==4 and nc==nj-np
            t0,p0,j0,h0,b0=[initial(f0,wt,N,pt) for f0,N in zip(fs,(4,np,nj,nh,no))]
            assert t0!=0
            # Laurent support upper bound on the full generic edge.
            seen=[m[3]-m[4] for m in fs[3].monoms()
                  if sum(i*k for i,k in zip(wt,m[2:6]))==nh]
            assert max(seen)-min(seen)==count
            edge=strip(h0.subs(v,t0/x))
            assert edge.degree()==count and edge.gcd(edge.diff()).degree()==0
            assert edge.gcd(strip(p0.subs(v,t0/x))).degree()==0
            assert edge.gcd(strip(b0.subs(s,j0/p0).subs(v,t0/x))).degree()==0
            degree+=count*no
        assert sum(row[-1] for row in rws)==6 and not degree%2
        ans=degree//2+(4 if i<2 else 2)
        assert ans==[30,29,36][i]
        print("Wall",2**i,": six distinct directions; pole degree",ans)



def original():
    from fractions import Fraction
    from c_wall_duals import WITNESS,third_wall
    from tail_signs import boundary
    for i in range(3):
        vs=list(WITNESS)
        vs[20]=0
        out=third_wall(vs) if i==2 else boundary(vs,2**i)
        pts=[*vs[:3],vs[4],Fraction(vs[5],vs[4]),vs[6],
             out[30],out[29],(Fraction(out[27])-Fraction(out[30])*out[29]/2)/3,out[28]]
        pts.extend(out[k0] for k0 in range(26,-1,-1))
        pt={j:fmpq(Fraction(x0).numerator,Fraction(x0).denominator) for j,x0 in enumerate(pts)}
        assert len(pt)==37
        assert all(not ff.subs(pt) for ff in [r11,j7,hi[i],*qs[:3]])
        if i<2:
            assert not ps0[i].subs(pt)
        else:
            assert not (2*chi-A*B).subs(pt)
            assert not (r10-vs[17]*q6).subs(pt)
            assert not (r9-vs[17]*q5).subs(pt)
        print("Raw zero section",2**i,"checked at rational sample.")


if __name__=="__main__":
    high()
    edges()
    original()
