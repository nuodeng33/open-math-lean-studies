"""J44BL. Exact characteristic-zero jets in the A index jump.
Inputs: the seven-row and index conventions of ebd7f530..., not external files.
Requires sympy; --cross reconstructs the original seven equations with python-flint.
"""
import sys
from hashlib import sha256
import sympy as s
if not __debug__:
    raise RuntimeError("Do not run with -O")

x,y,j,I,J,p,t,h,w,L,r=s.symbols("x y j I J p t h w L r")
H=-4*j/3
A9,S7,S9,S10,S12,R7,R9,R10,R12=s.symbols("A9 S7 S9 S10 S12 R7 R9 R10 R12")
P=I*J
def eq(x,y=0):
    assert s.cancel(x-y)==0,(x,y)

def radical(first, second, third=0):
    a=[s.S.One]
    for i in range(1,12):
        a.append(s.expand(((first if i==1 else second if i==2 else third if i==3 else 0)
                            -sum(a[k]*a[i-k] for k in range(1,i)))/2))
    return a[-3:]

# Nine roots: four bounded alpha, one w of order 1, four w of order t^-1.
F,G,T=radical(0,-w*I,-w*J)
eq(F.coeff(w,4),-5*I**3*J/32)
F,G,T=radical(-w,-w*I*r,-w*J*r)
f,g,z=F.coeff(r,4),G.coeff(r,5),T.coeff(r,5)
eq(f,-5*I**3*w**4*(8*J+7*I*w)/256)
eq(g,-7*I**5*w**5/256)
eq((4*z/g-2*w+3*w/2).subs(w,-8*J/(7*I)))
F,G,T=radical(-w,-I*w)
cubic=715*r**3-4004*r*r+6160*r-2240
eq(F.subs(w,-I*r),I**9*r**5*(r-4)*cubic/65536)
assert s.Poly(cubic,r).count_roots(0,4)==3
assert s.gcd(cubic,s.diff(cubic,r))==1 and cubic.subs(r,4)!=0
eq(s.rem(22*T-19*w*G,F,w))
assert s.gcd(cubic,G.subs({w:-r,I:1}),r)==1
eq(G.subs(w,-4*I))
assert 3*(4*s.Rational(19,22)-2)**2 < 50
print("Z9: bounded / intermediate / cubic / perfect-square branch, exact initial terms")

# The two-sided increment polynomial when all compact guards hold.
for si in (-1,1):
    for sj in (-1,1):
        for sy in (-1,1):
            for sa in (-1,1):
                for sk in (-1,1):
                    sp=si*sj
                    for n in (0,2):
                        for e in range(-n,n+1,2):
                            dZ=sa-2*sp
                            d5=-2*sp
                            d6=2*sk*(sj*sy-si)
                            dG=-sk*(sj*sy-si)+e
                            assert 4*sa+d5+d6+2*dG+2*dZ==2*(3*(sa-sp)+e)
print("signed assembly: all sign choices")
# Example: P=1, p=0, j=-1, x=y=1, R7=19/32, S7=5/16, S9=S10=S12=R9=R10=R12=0.
Q64=1-3*w-15*w**2+18*w**3-10*w**4
assert s.Poly(Q64,w).count_roots(0,s.Rational(1,4))==s.Poly(Q64,w).count_roots(0,s.oo)==1
assert 15*s.Rational(1,4)**2/2<1
def example():
    # u^2=(v^2+1/3)/2 on the example. Compute BK(10) without expansion of BK(12).
    u,v=s.symbols("u v")
    a=s.Rational(1,4)+v/2;b=s.Rational(1,4)-v/2
    A=2*(a-u);B=2*(b-u)
    d=1-a;f=1-b;g=-s.Rational(1,4)-a*f-b*d
    c=-d;r1=-f-c*d;r2=-g-c*f
    p1=A+a-d;p2=B+b-f
    om=(p1*r2-p2*r1+u*(r1-r2))/(4*v)
    h=-a*g+a*d*f-om*p2-b*f+a*d*d-om*p1+c*g+A*r2+B*r1
    eq(s.rem(s.cancel(32*v*(h-s.Rational(19,32))+44*(u*u+s.Rational(1,3))),
             v*v-2*u*u+s.Rational(1,3),v))
    m=(1-w)/2
    n=(-s.Rational(1,4)-3*w/2)/2-m*m
    d=-m*m/2;e=-(m*m+2*m*d)/2;f=-m*n-m*d
    eq(32*(s.Rational(5,16)-19*w/32-2*m*(e+f)-2*d*n),Q64)
example()
print("Q positive roots: 1, Gamma<0; BK Z=t^2+1/3 gives no real angle")

def seven():
    # Algebraic reconstruction: no CAS solving, no external payload or source imports.
    from flint import fmpq_mpoly_ctx
    names=("K","u","w","l","g","b","a",*[f"S{i}" for i in range(15)],*[f"R{i}" for i in range(3,16)])
    C=fmpq_mpoly_ctx.get(names); X=C.gens()
    k,U,W,l,G,b,a=X[:7]
    o=C.constant(0);e=C.constant(1)
    S=list(X[7:22])+[o,e]; R=[o]*3+list(X[22:])
    q=[o,b,a,o,e]
    def mul(A,B):
        z=[o]*(len(A)+len(B)-1)
        for i,u in enumerate(A):
            for n,v in enumerate(B):
                z[i+n]=z[i+n]+u*v
        return z
    def rem(A,B):
        assert B[-1]==e
        q=[o]*(len(A)-len(B)+1)
        a=list(A)
        for i in range(len(q)-1,-1,-1):
            q[i]=a[i+len(B)-1]
            for n,u in enumerate(B):a[i+n]=a[i+n]-q[i]*u
        return q,a[:len(B)-1]
    Z,rb=rem(S,mul(q,q))
    D,rm=rem(S,q)
    T=rem(S,mul(q,mul(q,q)))[1][-1]
    B=rb[-1];M=rm[-1];A=rem(mul(q,R),S)[1][-1]
    for i in (0,1,2,4): D[i]=Z[i]=o
    v=S[14]-4*a;w=S[13]-4*b
    h=T*l-(k*B+R[15])/2
    N=[k*u for u in D]
    for i,z in enumerate(Z):N[i]=N[i]-l*z
    N[3]+=h+b*U+a*W;N[5]+=W;N[6]+=U
    J,H=rem(mul(N,N),S)
    A0=[k*u for u in N]; A0[4]+=G
    for i,f in ((1,b),(2,a)):A0[i]+=G*f+k**3*(S[i+12]-4*f)/8-(H[i+12]+k*R[i+12])/2
    V=[g/2 for g in J];V[0]+=G-k**3/8
    m,n,z=mul(A0,A0),mul(V,V),mul(S,V)
    d=[k**3*R[i]-2*k**2*z[i]-k*n[i]+m[i] for i in range(13)]
    def pi(i):return d[i]-D[i]*d[12]
    def pp(i):return pi(i)-Z[i]*pi(8)
    W0=(k*pi(8)+l*d[12])*(h-w*U-v*W)+2*U*W*d[12]
    def quo(y):
        assert y%k==0
        return y//k
    rows=[2*U*W-T*l*l+(k*B+R[15])*l-T*k**3/4-M*k*k+A*k,
          quo(pi(10)),quo(pi(9)),quo(pi(7)-2*b*pi(10)-2*a*pi(9)),
          quo(2*k*W*pp(6)-W0),2*(U*pp(5)-W*pp(6)),
          2*(U*pp(3)-(h+b*U+a*W)*pp(6))]
    contents=repr([sorted((tuple(m),str(c)) for m,c in row.to_dict().items()) for row in rows]).encode()
    fingerprint=sha256(contents).hexdigest()
    # Reference: a_shift_high.ee at ebd7f53001554bc0566b20fc881f3adabeaf2797
    assert fingerprint=="16ff06257e3b2d4097dd34f10e325051585cb4cf5b83bef0bfd9393f1bb08f58",fingerprint
    print("original seven rows:",fingerprint)
    return rows,C,X,s.symbols(" ".join(names)),(A,B,M)

def cross():
    rows,C,X,Z,long=seven()
    K,u,W,l,g,b,a=Z[:7]
    def as_expr(f):
        return sum(s.Rational(str(c))*s.prod(x**j for x,j in zip(Z,m) if j) for m,c in f.to_dict().items())
    yz={Z[21]:x,Z[20]:y,Z[18]:j+3*x*y/4,Z[34]:t,Z[33]:I,Z[32]:J,Z[30]:3*(x*J+y*I)/4-p}
    # J5: take w,l,g proportional to K. Clear the indicated pivots exactly.
    def get_low(f,n):
        wt=lambda r:r[0]+r[2]+r[3]+r[4]
        assert min(map(wt,f.monoms()))==n
        sel={m:c for m,c in f.to_dict().items() if wt(m)==n}
        return as_expr(C.from_dict(sel).subs({0:1}))
    ps=[get_low(f,e) for f,e in zip(rows,[1,1,1,1,2,2,2])]
    sub={b:(Z[20]+Z[34]/u)/3,g:(Z[21]-a)*u/2}
    ps=[s.cancel(e.subs(sub)) for e in ps]
    assert ps[1]==ps[2]==0
    for i,r in ((4,W),(5,l),(3,a)):
        m=ps[i].diff(r)
        assert m and not m.has(r)
        root=s.cancel(-ps[i].subs(r,0)/m)
        for z in (0,6,5,3):
            if ps[z].has(r):ps[z]=s.cancel(ps[z].subs(r,root))
    d=5*Z[34]+2*Z[20]*u
    N=s.Poly(s.cancel(ps[0]*12*Z[34]*u*d**2).subs(yz),u,t)
    M=s.Poly(s.cancel(ps[6]*108*Z[34]*d**3).subs(yz),u,t)
    D=-128*S12*y*y+192*S9*y+48*j*j-120*j*x*y+11*x*x*y*y
    def bottom(f,cs):
        assert f.degree(0)==len(cs)-1
        for i,v in enumerate(cs):
            c=[(m[1],z) for m,z in f.terms() if m[0]==i]
            if v is None: assert not c
            else:
                j,z=min(c)
                assert j==v[0]
                eq(z,v[1])
    bottom(N,[(4,125*I),(2,-60*J**2),(1,-30*J**2*y),(0,12*J**2*y*y),
              (1,-13*y*D/8),(0,-y*y*D/4)])
    bottom(M,[(7,625),(6,1500*y),(2,-1440*J**3),(1,-1440*J**3*y),(0,-432*J**3*y*y),
              (1,63*J*y*D),(0,9*J*y*y*D)])
    MW=s.Poly(M.as_expr()+36*J*u*N.as_expr(),t)
    eq(MW.nth(0));eq(MW.nth(1).diff(S7),-1728*u**6*y**3)
    print("J5: five roots and the shared finite-factor cancellation")

    # J6: derivatives at ell=1. Different pivots (S11 instead of b) are legitimate
    # because both residuals vanish everywhere on the zero-order family.
    X0=list(X)
    U,V=X[1:3]
    X0[3]=C.constant(1);X0[4]=-C.constant(1)/2
    X0[21]=3*U+4*X[6];X0[20]=3*V+4*X[5]
    X0[18]=12*X[6]*X[5]+9*X[6]*V+9*X[5]*U+6*U*V
    X0[34]=4*U*V
    X0[0]=C.constant(0)
    assert not any(f.compose(*X0) for f in rows)
    mat=s.Matrix([[as_expr(f.derivative(i).compose(*X0)) for i in (1,2,4,18,34,0)] for f in rows])
    eq(mat[:5,:5].det(),9*u*W/2)
    out=mat[5:,5]-mat[5:,:5]*mat[:5,:5].inv()*mat[:5,5]
    sub={a:(x-3*u)/4,b:(y-3*H/u)/4,W:H/u,**{Z[i]:4*H*yz.get(Z[i],Z[i])/t for i in range(22,34)}}
    F,G=[s.Poly(s.cancel(t*u**k*ff.subs(sub)),u,t) for k,ff in zip((3,4),out)]
    bottom(F,[(1,-100*j**3/27),None,(0,-32*I*j**2/9),None,(0,-8*J*j/3),(1,5*j/2),(1,25*y/64)])
    bottom(G,[None,(1,-25*j**3*x/27),(1,-5*j**3/3),(0,-8*I*j**2*x/9),
              (0,-32*I*j**2/9),(0,-2*j*(J*x-4*p)/3),(0,4*J*j/3),(1,5*(-32*j+15*x*y)/768),(1,5*y/256)])
    print("J6: small, finite and large initial forms")

    # G0 cuts: T=0; denote h=S14-4a, q=H/h.
    q=H/h
    a0=(x-h)/4;b0=(y-q)/4
    ab={**yz,a:a0,b:b0}
    A,B,Dm=[s.expand(as_expr(f).subs(ab)) for f in long]
    eq(A,-p-(J*h+I*q)/4+t*(-S12+h*x/4+3*x*x/4))
    def high(exp,pow,coeff):
        numer,den=s.together(exp).as_numer_denom()
        f0,f1=s.Poly(numer,h),s.Poly(den,h)
        assert f0.degree()-f1.degree()==pow
        eq(f0.LC(),coeff*f1.LC())
    high(B,3,-y/64);high(Dm,5,-y/2048)
    eq(s.limit(B*h**3,h,0),-4*j**3/27)
    eq(s.limit(Dm*h**4,h,0),0)
    cut=(X[20]-4*X[5])*rows[1]-(X[21]-4*X[6])*rows[2]
    sub={1:0,2:0,4:0}
    # Eliminate t, p on the N=0, K=-t/B graph before reading any coefficients.
    pp=s.expand((A+p).subs(t,-K*B)-K*Dm)
    def lift(f):
        z=as_expr(f.subs(sub)).subs(ab)
        return s.Poly(s.expand(z.subs(t,-K*B).subs(p,pp)),l,K)
    Cc,Yc=map(lift,(cut,rows[3]))
    def c(f,m,n): return f.coeff_monomial(l**m*K**n)
    v=(I*q-J*h)/4
    eq(c(Cc,2,1),2*h*B.diff(h))
    eq(c(Cc,1,1),4*v);eq(c(Yc,1,1),I*q+J*h);eq(c(Yc,3,0),2*H)
    eq(c(Cc,0,2).diff(R10),q)
    eq(c(Yc,0,2).diff(R7),1)
    # Infinity: after l=L/h^2, K~512 J/(y h^4), scale C by h/K.
    cm={(2,1):(3,-3*y/32),(1,2):(5,5*y/512),(1,1):(1,-J),
        (0,4):(3,-3*y/128),(0,3):(7,-5*y/16384),(0,2):(3,J/16)}
    assert set(cm)==set(Cc.monoms())
    pol=0
    for (i,n),(z,f) in cm.items():
        high(c(Cc,i,n),z,f)
        shift=z-2*i-4*n+5
        assert shift<=0
        if not shift:pol+=f*L**i*(512*J/y)**(n-1)
    eq(pol,-3*y*L*L/32+4*J*L-48*J*J/y)
    eq(s.discriminant(pol,L),-2*J**2)
    # The small root at A_0=0 reads exactly the BK angular mismatch at u=0.
    small=c(Yc,0,2)-c(Yc,1,1)*c(Cc,0,2)/(4*v)
    d=x-a0;f=y-b0;g0=j+3*x*y/4-a0*f-b0*d
    cc=R12-I*d;d1=R10-J*f-cc*d;d2=R9-I*g0-cc*f
    mu=S12-a0*d
    om=(-h*d2+q*d1)/(4*v)
    hh=I*(S9-a0*g0-mu*f+om*q)+J*(S10-b0*f-mu*d+om*h)+cc*g0+2*a0*d2+2*b0*d1
    eq(small+hh,R7)
    eq(v*v-((I*q+J*h)/4)**2,P*j/3)
    print("G0: A0 and B roots, empty infinity cut, exact J44BK matching")

if "--cross" in sys.argv:
    cross()
print("J44BL OK")
