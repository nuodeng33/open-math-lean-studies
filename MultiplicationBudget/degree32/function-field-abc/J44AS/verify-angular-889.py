"""J44AS. Exact symbolic data and one degree-preserving reduction.
    python3 -B verify-angular-889.py [--cross]
    sympy 1.14.0; python-flint 0.9.0
"""
import sys
import sympy as s
from flint import nmod_mpoly_ctx as MC, nmod_poly as Poly, nmod_mat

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

def mask(q,order):
    z=s.Poly(q.as_expr(),w)
    for i in range(order):
        assert s.rem(z.nth(i),P**(order-i),d)==0
    return tuple(s.degree(z.nth(i),d) if z.nth(i) else -1
                 for i in range(z.degree()+1))
masks=[mask(q,e) for q,e in zip((g,f,x,y),(1,3,2,2))]
assert masks==[(6,5,4,2,1),(9,8,7,6,5,3,2),(6,-1,4,2,1),(6,5,4,3,1,0)]
assert s.Poly(y.as_expr(),w).LC()==-s.Rational(5,8)
print("deg_d at increasing w exponents, g f x y:",masks)
def face(q,k):
    return s.factor(sum(co*w**b for (a,b),co in q.terms() if a+b==k))
f1,x1=face(f,9),face(x,6)
zero(216*f1+27*w**4-72*w**3-675*w**2-1125*w-500)
zero(24*x1+5*(3*w**2-10))
assert s.degree(s.gcd(f1*x1,s.diff(f1*x1,w)),w)==0
q20,err=s.div(s.resultant(x.as_expr(),y.as_expr(),w),P**4,d)
assert err==0 and s.degree(q20,d)==20
prod=q20*P
assert s.degree(s.gcd(prod,s.diff(prod,d)),d)==0
print("orders, faces, squarefree P*Q over Q: OK")

prime=65521
assert s.isprime(prime)
ct=MC.get(["d","w"],prime)
dd,ww=ct.gens()
def fp(a):
    a=s.Rational(a)
    return int(a.p)*pow(int(a.q),-1,prime)%prime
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
Mm=fm*xm**13-11*ww**3*ym**13
Hm=13*ym*fm**2+2*ww*gm*xm**3
assert Mm.degrees()[1]==68 and Hm.degrees()[1]==17
R=project(Mm.resultant(Hm,1))
T,err=divmod(R,p3**232*q20m**13)
assert not err and R.degree()==1845 and T.degree()==889
assert T.gcd(T.derivative()).degree()==T.gcd(p3*q20m).degree()==0
print("p=65521 mu=11 lambda=13: deg(R,T)=1845,889; exact division; gcd(T,T'PQ)=1")
for tag,var,deg in zip(("g","f","x","y","w","J"),
                       (gm,fm,xm,ym,ww,jm),(446,664,434,465,87,484)):
    u=project(Mm.resultant(var,1))
    assert u.degree()==deg and T.gcd(u).degree()==0
    print(tag,"deg Res(M,guard)=",u.degree(),"gcd deg=0")

def test_source(dv,wv,av):
    # Independent polynomial long division in X and 27 actual differentiated columns.
    p=prime
    vals={A:av,d:av**2*dv,r:av**3*rr.subs({d:dv,w:wv}),c:av**4*cc.subs({d:dv,w:wv})}
    def val(z):
        return fp(z.subs(vals))
    t=val(-2*G)
    if not t or pow(t,(p-1)//2,p)!=1 or not val(Jperp)*val(X0)*val(Y0)*val(F):
        return False
    n=min(s.sqrt_mod(t,p,all_roots=True))
    X=Poly([0,1],p)
    Bp=X**8+av*X**6+val(d)*X**4+val(r)*X**2+val(c)
    Mp=sum(val(fi[i])*X**(12-2*i) for i in range(7))
    Np=n*X
    Qp,Rp=divmod(X**32,Mp)
    Vp=Qp-Bp*Mp
    rho=(int(Rp[8])+av*n*n)%p
    assert val(fi[7])==0 and Vp.degree()==4
    assert int(Vp[4])==val(X0) and int(Vp[2])==val(Y0)
    assert int(Rp[10])==2*val(G)%p
    assert Mp[7]==0 and int(Mp[10])==val(fi[1])
    # Recover gates 3,4,5,6, no division by h or q.
    Z=X**2
    def is_E(poly):
        return all(not poly[i] or i in (0,1,2,4) for i in range(poly.degree()+1))
    assert is_E(Bp-Z**2*(Z**2+av*Z))
    H0=Z**2+val(k)*Z
    m=val(m0)
    lam=int((Mp-Bp*(H0+m))[6])
    assert is_E(Mp-(Bp+lam*Z)*H0-m*Bp)
    out=(Mp+Np)*(Bp*(Mp-Np)+Vp)+rho*Bp
    assert is_E(out-X**32-val(F)*X**6-n*val(X0)*X**5-n*val(Y0)*X**3)
    L=[]
    def deriv(a=0,b=0,e=0,v=0,l=0):
        col=a*(Mp**2-Np**2+rho)+2*Bp*(Mp*b-Np*e)+v*(Mp+Np)+Vp*(b+e)+l*Bp
        L.append([int(col[i]) for i in [3]+list(range(5,31))])
    for i in (6,5,4,3,2,1,0):
        deriv(a=X**i,b={5:int(Mp[10])-2*av,3:1}.get(i,0)*X**7)
    for i in (10,9,8,6,5,4,3,2,1,0):
        deriv(b=X**i+(av*X**7 if i==9 else 0))
    deriv(e=Bp)
    for i in (4,2,1,0):
        deriv(e=X**i)
    for i in (4,2,1,0):
        deriv(v=X**i)
    deriv(l=1)
    det=int(nmod_mat(L,p).det())
    assert len(L)==27 and det
    print("direct B mod p: A,d,w,n =",av,dv,wv,n,"Jperp,det27 =",val(Jperp),det)
    return True

if "--cross" in sys.argv:
    # Smoke tests, not a degree bound or real witness.
    ok=0
    for a in (1,-2,3):
        for dv in range(10):
            if test_source(dv,1+dv,a):
                ok+=1
                break
    assert ok==3
print("PASS J44AS")
