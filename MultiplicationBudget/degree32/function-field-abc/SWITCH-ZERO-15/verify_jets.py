"""Verify all chart first jets against GLOBAL-MF-15/COMPACT-AUDIT (2)."""
from sympy import symbols, cancel, expand, Poly
from charts import x,y,z,M,N,O,T,U,V,W,j,b,Q,t,h,r,w,jet

if not __debug__:
    raise RuntimeError("Enable assertions")

a,B,q,H,e=symbols("a B q H e")
d,f=x-a,y-B
g=z-a*f-B*d
A0,B0,C0=x-2*a,y-2*B,z-2*a*y-2*B*x+6*a*B
mu=M-a*d
H6=N-B*f-d*mu
H5=O-a*g-f*mu
H3=T-g*mu-a*H5-B*H6
u,v,R=U-q*H6-j*A0,V-q*H5-j*B0,W-q*H3-j*C0
D=R-(y-3*B)*u-(x-3*a)*v
flag=(2*u*v,u*(2*v*A0+D),v*(2*u*B0+D),2*u*v*C0+R*D)
idx=(8,6,5,3)

def part(expr,i):
    return expand(expr).coeff(t,i)

def compare(expr,pol=None):
    pn,pd=cancel(expr).as_numer_denom()
    if pol is None:
        assert pn==0,pn
    else:
        assert not Poly(pn,w).rem(Poly(pol,w)),pn
        assert Poly(pd,w).gcd(Poly(pol,w)).degree()==0

def checkN(na,sub):
    for i,val in zip((7,9,10,12),(q*g,q*f,q*d,q)):
        expr=expand(val.xreplace(sub))
        assert expr.is_polynomial(t)
        compare(part(expr,0)+t*part(expr,1)-na[i])

def ordinary(name,sub,k):
    na,J,_,_=jet(name)
    checkN(na,sub)
    F=[expand(t**4*val.xreplace(sub)) for val in flag]
    assert all(val.is_polynomial(t) for val in F)
    assert part(F[k],0)!=0
    for i,val in zip(idx,F):
        residual=val*h-F[k]*J.get(i,0)
        compare(part(residual,0))
        compare(part(residual,1))
    print(name,"verified",flush=True)

def K1():
    na,J,_,_=jet("K1")
    delta=Q*(x*y-z)+j*y-V
    sub={q:t*Q,a:1/t,B:t*delta/(2*Q)+t*t*e}
    checkN(na,sub)
    F=[expand(t**2*val.xreplace(sub)) for val in flag[:2]]
    assert all(val.is_polynomial(t) for val in F)
    compare(part(F[0],0)-Q*delta)
    compare(part(F[1],0).diff(e)-2*Q**2)
    e0=(Q*delta*r/h-part(F[1],0).subs(e,0))/(2*Q**2)
    den=expand(t**2*u.xreplace(sub))
    bf=expand(t**2*(B0*u+D/2).xreplace(sub))
    cf=expand(t**2*(h*(C0*u-A0*R)+r*R).xreplace(sub))
    compare(part(den,0)+Q)
    assert all(val.is_polynomial(t) for val in (den,bf,cf))
    for i in (0,1):
        compare(part(h*bf-den*J[5],i))
        compare(part(cf-den*J[3],i).subs(e,e0))
    print("K1 verified",flush=True)

def center(p):
    na,J,_,_=jet("P"+str(p))
    sub={q:Q*t**(p+1)/H,a:1/t,B:H/t**p}
    F=[expand(t**(2*p+2)*val.xreplace(sub)) for val in flag]
    assert all(val.is_polynomial(t) for val in F)
    assert all(part(val,0)==0 for val in F[:3])
    H0,pol=(w*Q/j,3*w*w-2) if p==1 else (w*j/Q,w*w+3*w-6)
    checkN(na,{a:1/t,B:H0/t**p,q:Q*t**(p+1)/H0})
    guard=expand(h*F[3]-r*F[2])
    compare(part(guard,0).subs(H,H0),pol)
    hp=-part(guard,1)/part(guard,0).diff(H)
    for i,val in zip(idx[:3],F):
        res=expand(h*val-J.get(i,0)*F[2])
        compare(part(res,1).subs(H,H0),pol)
        compare((part(res,2)+hp*part(res,1).diff(H)).subs(H,H0),pol)
    print("P"+str(p),"verified",flush=True)

ordinary("L",{q:t*Q,a:b,B:1/t},3)
ordinary("K0",{q:t*Q,a:1/t,B:b},1)
K1()
center(1)
center(2)
