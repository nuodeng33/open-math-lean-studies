"""J44AT: one real collision across the J44AS packet boundary.
python3 -B verify-transverse-fold.py [--cross]; python-flint 0.9.0, sympy 1.14.0.
"""

import sys
import sympy as s
from flint import nmod_mpoly_ctx as MC, nmod_poly as Poly, nmod_mat, arb, arb_mat, arb_poly, ctx, fmpq

A,d,r,c,w=s.symbols("A d r c w")
D=[1,A,d,r,c]
def power(t, m=13):
    """Power series by D*(D^t)'=t*D'*D^t."""
    a=[s.Integer(1)]
    for k in range(1,m+1):
        a.append(s.expand(sum(((1+t)*i-k)*D[i]*a[k-i]
                              for i in range(1,min(4,k)+1))/k))
    return a
fi=power(-s.S.Half)
gi=power(s.S.Half)
hi=power(-3*s.S.Half,7)
G=gi[11]
X0=2*fi[8]
Y0=2*(fi[9]+A*fi[8])
F=-2*gi[13]+3*A*gi[12]+(3*d-15*A**2/4)*G
w0=r-5*A*d/2+35*A**3/24
Jperp=((hi[5]+5*A*hi[4]/2)*(hi[5]-3*A*hi[4]/2)
       -hi[3]*(hi[7]+A*hi[6]-15*A**2*hi[5]/4))
def zero(e):
    assert s.cancel(e)==0
zero(2*s.diff(G,c)-fi[7])
zero(s.diff(fi[7],c)-3*w0/4)
zero(4*s.diff(G,r)-X0)
zero(4*(s.diff(G,d)+A*s.diff(G,r))-Y0)
k=-3*A/2
m0=fi[2]-d-A*k
zero(fi[3]-r-d*k-A*m0+3*w0/2)
P=480*d**3-480*d**2-126*d+157
rr=w+5*d/2-s.Rational(35,24)
cc=5*w/4+5*(-77+72*d+48*d**2)/192+P/(288*w)
def norm(e):
    return s.cancel(e.subs(A,1).subs(c,cc).subs(r,rr))
zero(norm(fi[7]))
def pol(e):
    return s.Poly(e,d,w,domain=s.QQ)
g,f,x,y,j=[pol(s.cancel(norm(e)*w**i)) for e,i in
           zip((G,F,X0,Y0,Jperp),(1,3,2,2,2))]


guard=61200*w**3+7008*w**2-15403*w-3658
assert s.Poly(guard,w).is_irreducible and s.discriminant(guard,w)<0
zero(j.as_expr().subs(d,1)+w*guard/3072)
low=s.Rational("0.54636652813765780480301283324605892874759251716192831907662")
up=low+s.Rational(1,10**59)
assert guard.subs(w,low)<0<guard.subs(w,up)
print("A=d=1: j=-w*p3/3072; p3 irreducible; single real root w in (0.54636,0.54637)")
prime=65519
wv=13818
assert s.isprime(prime)
def fp(a):
    a=s.Rational(a)
    return int(a.p)*pow(int(a.q),-1,prime)%prime
def at(e):
    return fp(norm(e).subs({d:1,w:wv}))
assert fp(guard.subs(w,wv))==0 and at(Jperp)==0
mu=at(F)*pow(at(X0)*pow(at(Y0),-1,prime),13,prime)%prime
lam=-2*at(G)*at(X0)**3*pow(at(Y0)*at(F)**2,-1,prime)%prime
assert (mu,lam)==(44162,35404)
print("p=65519 w=13818 (mu,lambda) =",mu,lam)
q20,err=s.div(s.resultant(x.as_expr(),y.as_expr(),w),P**4,d)
assert err==0 and s.degree(q20,d)==20
ct=MC.get(["d","w"],prime)
dd,ww=ct.gens()
def lift(q):
    return ct.from_dict({e:fp(co) for e,co in q.terms()})
def project(z):
    assert z and z.degrees()[1]==0
    a=[0]*(z.degrees()[0]+1)
    for (i,_),b in z.to_dict().items():
        a[i]=int(b)
    return Poly(a,prime)
gm,fm,xm,ym,jm=map(lift,(g,f,x,y,j))
p3=project(lift(pol(P)))
q20m=project(lift(pol(q20)))
assert p3.degree()==3 and q20m.degree()==20
assert project(xm.resultant(ym,1))==p3**4*q20m
Mm=fm*xm**13-mu*ww**3*ym**13
Hm=lam*ym*fm**2+2*ww*gm*xm**3
assert Mm.degrees()[1]==68 and Hm.degrees()[1]==17
R=project(Mm.resultant(Hm,1))
T,err=divmod(R,p3**232*q20m**13)
assert not err and R.degree()==1845 and T.degree()==889
assert T.gcd(T.derivative()).degree()==T.gcd(p3*q20m).degree()==0
print("deg(R,T)=1845,889; exact division; gcd(T,T'PQ)=1")
for tag,var,deg in zip(("g","f","x","y","w","J"),
                       (gm,fm,xm,ym,ww,jm),(446,664,434,465,87,484)):
    u=project(Mm.resultant(var,1))
    assert u.degree()==deg and T.gcd(u)==(Poly([-1,1],prime) if tag=='J' else Poly([1],prime))
    print(tag,"deg Res(M,guard)=",u.degree(),"gcd deg",T.gcd(u).degree())


# The explicit d=1 common root; no second d in char 0 may meet J.
def ev(poly):
    return sum(int(a)*pow(wv,k,prime) for (i,k),a in poly.to_dict().items())%prime
assert ev(Mm)==ev(Hm)==ev(jm)==0
assert T(1)==0
assert ev(gm)*ev(fm)*ev(xm)*ev(ym)*wv
assert P.subs(d,1)!=0 and q20m(1)!=0
muw=s.cancel((f.as_expr()*(x.as_expr()/y.as_expr())**13/w**3).subs(d,1))
assert w in muw.free_symbols
assert f.as_expr().subs({d:1,w:0})!=0
assert x.as_expr().subs({d:1,w:0})!=0
# Real algebraic enclosure. No floating-point data are accepted as signs.
ctx.prec=280
def fq(z):
    z=s.Rational(z)
    return fmpq(int(z.p),int(z.q))
def ball(z):
    return arb(fq(z))
omega=arb(fq((low+up)/2),fq((up-low)/2))
def eval2(poly,dv,w1):
    return sum(ball(c0)*dv**i*w1**k for (i,k),c0 in poly.terms())
def eval1(e):
    rr=s.Poly(e.subs(A,1).subs(d,1),r,c,domain=s.QQ)
    return eval2(rr,omega+ball(s.Rational(25,24)),5*omega/4+ball(s.Rational(215,192))+ball(s.Rational(31,288))/omega)
# 5*(-77+72+48)/192=215/192, r=w+25/24
zero(hi[3]+3*w0/2)
Gamma=(183600*omega**2+14016*omega-15403)/(4608*omega**2)
assert 34<Gamma<35 and 35**2<4*1559
assert eval1(G)<0
nabs=(-2*eval1(G)).sqrt()
assert ball("0.57279")<nabs<ball("0.57280")
Mu=eval1(F)*(eval1(X0)/eval1(Y0))**13
Lam=-2*eval1(G)*eval1(X0)**3/(eval1(Y0)*eval1(F)**2)
assert ball("-0.02306")<Mu<ball("-0.02305") and ball("0.78170")<Lam<ball("0.78171")
print("Arb: n+ in (0.57279,0.57280), mu in (-0.02306,-0.02305), lambda in (0.78170,0.78171)")

# Delete Y15 row, B column; coefficients in a univariate displacement via degree <= 5.
weights=s.Matrix([[i**j for j in range(6)] for i in range(6)]).inv()
def original(n,real):
    if real:
        val=eval1
        ko=ball
        Mat=arb_mat
        X=arb_poly([0,1])
    else:
        val=at
        Zp=Poly([1],prime)[0]
        ko=lambda a: Zp*fp(a)
        Mat=lambda rows:nmod_mat(rows,prime)
        X=Poly([0,1],prime)
        assert (n*n+2*at(G))%prime==0
    I=[3]+list(range(5,31))
    base=list(map(ko,[1,0,1,0]))+[val(r),ko(0),val(c)]
    base+= [ko(0) if i%2 else val(fi[(12-i)//2]) for i in (10,9,8,6,5,4,3,2,1,0)]
    base+= [ko(0),ko(0),ko(0),ko(n) if not real else n,ko(0)]
    base+= [val(X0),val(Y0),ko(0),val(2*(fi[10]+fi[9]+fi[8])),val(2*gi[12]-3*G)]
    assert len(base)==27
    def read(a):
        D0=X**8+sum(X**i*h for i,h in zip((6,5,4,3,2,1,0),a[:7]))
        M0=X**12+sum(X**i*h for i,h in zip((10,9,8,6,5,4,3,2,1,0),a[7:17]))
        M0+=X**7*(a[3]+a[0]*a[8]+a[1]*a[7]-2*a[0]*a[1])
        N0=D0*a[17]+sum(X**i*h for i,h in zip((4,2,1,0),a[18:22]))
        V0=sum(X**i*h for i,h in zip((4,2,1,0),a[22:26]))
        pol=D0*(M0**2-N0**2)+(M0+N0)*V0+D0*a[26]
        return [pol[i] for i in I]
    def vanishing(z):
        return (0 in z) if real else (not z)
    target=[n*val(Y0),n*val(X0),val(F)]+[ko(0)]*24
    assert all(vanishing(a-b) for a,b in zip(read(base),target))
    wei=[[ko(weights[i,j]) for j in range(6)] for i in range(3)]
    def jet(u,k):
        samples=[read([x+j*z for x,z in zip(base,u)]) for j in range(6)]
        return [sum(c*m for c,m in zip(wei[k],row)) for row in zip(*samples)]
    jac=list(zip(*(jet([ko(int(i==j)) for i in range(27)],1) for j in range(27))))
    rows=[i for i in range(27) if I[i]!=15]
    cols=[i for i in range(27) if i!=1]
    mat=Mat([[jac[i][k] for k in cols] for i in rows])
    det=mat.det()
    assert not vanishing(det)
    ker=mat.solve(Mat([[-jac[i][1]] for i in rows]))
    u=[ker[i,0] for i in range(26)]
    u.insert(1,ko(1))
    assert all(vanishing(a) for a in jet(u,1))
    R=jet(u,2)
    v=mat.solve(Mat([[R[i]] for i in rows]))
    h2=R[I.index(15)]-sum(jac[I.index(15)][k]*v[i,0] for i,k in enumerate(cols))
    assert not vanishing(h2) and not vanishing(u[17])
    return det,u[17],h2

for a,expected in [(23164,(31809,55700,46857)),(42355,(33710,9819,18662))]:
    got=tuple(map(int,original(a,False)))
    assert got==expected
    print("mod n, (minor, dq, half curvature)",a,got)
if "--cross" in sys.argv:
    for sg in (1,-1):
        det,qdot,h2=original(sg*nabs,True)
        assert 240924 < -sg*det < 240925
        assert 8 < sg*qdot < 9
        assert 1559 < sg*h2 < 1560
        print("real sign n =",sg,": signed (-minor, dq, half curvature) in (240924,240925) x (8,9) x (1559,1560)")

# A distinct real angular point by a two-dimensional contraction; never infer emptiness from this fold.
center=[ball("0.141964963987881303876883348110269272670855169008539"),
        ball("-0.720081171706302524249860802708550858377283173245435")]
rad=ball("1e-16")
box=[a+arb(0,fq("1e-16")) for a in center]
def equations(v):
    a,b=v
    g0,f0,x0,y0,j0=[eval2(z,a,b) for z in (g,f,x,y,j)]
    assert all(0 not in z for z in (g0,f0,x0,y0,j0,b))
    val1=f0*(x0/y0)**13
    val2=Lam*y0*f0**2
    val3=2*b*g0*x0**3
    jac=[]
    for u0 in (d,w):
        dg,df,dx,dy=[eval2(z.diff(u0),a,b) for z in (g,f,x,y)]
        db=int(u0==w)
        jac.append([val1*(df/f0+13*dx/x0-13*dy/y0)-3*Mu*b**2*db,
                    val2*(dy/y0+2*df/f0)+val3*(db/b+dg/g0+3*dx/x0)])
    return arb_mat([[val1-Mu*b**3],[val2+val3]]),arb_mat(jac).transpose()
fc,jc=equations(center)
_,jb=equations(box)
bmat=jc.inv()
dis=bmat*fc
lin=arb_mat([[1,0],[0,1]])-bmat*jb
for i in range(2):
    assert abs(dis[i,0])<ball("1e-50") and sum(abs(lin[i,j]) for j in range(2))<ball("1e-10")
    assert abs(dis[i,0])<rad/2 and sum(abs(lin[i,j]) for j in range(2))<ball("0.5")
assert 1 not in box[0] and 0 not in eval2(pol(P*q20),*box)
print("second same-target real root: contraction certified")

print("PASS J44AT")
