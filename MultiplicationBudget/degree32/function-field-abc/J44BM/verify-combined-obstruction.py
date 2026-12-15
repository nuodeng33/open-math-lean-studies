"""J44BM. Exact signs and limiting degrees. No zero unsigned count claimed.
--cross rederives the endpoint and exceptional-axis forms from J44BL.
"""
import sys
from hashlib import sha256
from pathlib import Path
from functools import lru_cache
import sympy as s
from sympy import Rational as Q
if not __debug__: raise RuntimeError("run without -O")
S=list(map(Q,[-1,1,1,Q(47,64),-Q(1,2),-Q(1,8),-Q(9,16),Q(39,32),Q(7,8),
              -Q(39,16),-Q(9,32),-Q(3,4),-4,1,0,0,1]))
I=Q(9,32);J=Q(1);P=I*J;x,y,z=S[14],S[13],S[11]
j=z-3*x*y/4;p=-Q(43,160);Delta=p*p/9+P*j/3
T,w,v,u,d,h=s.symbols("T w v u d h")
R=[0]*16;R[14]=I;R[13]=J;R[11]=3*I/4-p
R[10]=T*27/100;R[9]=T;R[7]=2647*T/4000-Q(8776603603,7962624000)
def eq(a,b=0):assert s.cancel(a-b)==0,(a,b)
def radical(S,n):
    root=[s.S.One]
    for i in range(1,n+1):
        root.append(s.expand((S[i]-sum(root[k]*root[i-k] for k in range(1,i)))/2))
    return root
def no_BI_BK():
    f=radical([S[i]-w*R[i] if i<16 else S[i] for i in range(16,6,-1)],9)[9]
    pp=s.Poly(f.subs(T,1+T),w,T)
    assert len(pp.terms())==7 and all(c<0 for c in pp.coeffs())
    a=(p+v)/2;b=y/4+(p-v)/(2*I)
    A=2*(a-u*I);B=2*(b-u*J)
    d=x-a;m=y-b;g=z-a*m-b*d;mu=S[12]-a*d;c=R[12]-I*d
    f1=A+a-d;f2=B+b-m
    r1=R[10]-J*m-c*d;r2=R[9]-I*g-c*m
    omega=(f1*r2-f2*r1+u*(J*r1-I*r2))/(4*v)
    H=I*(S[9]-a*g-mu*m-omega*f2)+J*(S[10]-b*m-mu*d-omega*f1)+c*g+A*r2+B*r1
    t=P*u-2*p/3
    B1=-Q(28622821,16588800)
    C0=-T/25-Q(75474139,16588800)
    eq(s.rem(s.cancel(v*(H-R[7]-B1*t)-C0*(t*t-p*t-Delta)),v*v-2*t*t-Delta,v))
    assert Delta<-p*p/4 and all(c>0 for c in s.Poly(C0*C0-2*B1*B1,T).all_coeffs())
    D=s.Poly(s.expand(C0**2*(t*t-p*t-Delta)**2-(B1*t)**2*(2*t*t+Delta)).subs(T,100),u)
    assert D.LC()>0 and D.count_roots(-s.oo,s.oo)==0
    print("BI no positive alpha; BK no real angle, all T >= 100; I,J positive")
no_BI_BK()

def compact_rows(a,l,S):
    h=4*a-S[14]
    W=radical(list(S[::-1]),13)
    H=radical([1,2*l,l*l-h]+[0]*11,13)
    C=[sum(W[i]*H[10+j-i] for i in range(11+j)) for j in range(4)]
    k=S[14]/2
    return [-4*C[0],2*(C[1]+l*C[0]),
            4*(C[2]-l*C[1]+(k-3*h/2-2*l*l)*C[0]),
            4*(C[3]+3*l*C[2]+(5*h/4-7*l*l+k/2)*C[1]+(5*h*l/4-9*l**3+k*l/2)*C[0])]
def sig(iv):
    if iv[0]>0:return 1
    if iv[1]<0:return -1
    raise ValueError("tighten intervals")
def times(x,y):
    z=[a*b for a in x for b in y]
    return min(z),max(z)
def val(poly,iv):
    a=b=0
    for c in poly.all_coeffs():
        a,b=times((a,b),iv)
        a+=c;b+=c
    return a,b
def index51():
    a,l=s.symbols("a l")
    p,q,D,B=map(s.expand,compact_rows(a,l,S))
    assert s.Poly(p,a).LC()==112 and s.Poly(D,a).LC().is_number
    seq=s.subresultants(p,D,a)
    G=s.Poly(seq[-1],l,domain=s.QQ)
    aa,bb=[s.Poly(z,l,domain=s.QQ) for z in s.Poly(seq[-2],a).all_coeffs()]
    assert G.degree()==51 and G.gcd(G.diff()).degree()==0 and G.gcd(aa).degree()==0
    jac=p.diff(a)*D.diff(l)-p.diff(l)*D.diff(a)
    def sign(f,iv,xv):
        t=(0,0)
        for c in s.Poly(f,a).all_coeffs():
            y=val(s.Poly(c,l),iv);z=times(t,xv)
            t=(z[0]+y[0],z[1]+y[1])
        return sig(t)
    signs=[]
    for iv,m in G.intervals(eps=Q(1,10**27)):
        assert m==1 and sig(iv)
        lo,hi=val(aa,iv);assert lo*hi>0
        xv=times(val(bb,iv),(-1/lo,-1/hi))
        assert sign(q,iv,xv)
        signs.append(sign(jac,iv,xv)*sign(B,iv,xv))
    assert signs==[-1,1,1,1,1,1,1]
    print("L51:",G.degree(),"simple projected roots; real contributions",signs,"sum",sum(signs))
index51()

def strip(f):
    a,b=s.cancel(f).as_numer_denom()
    return s.Poly(a,h,domain=s.QQ),s.Poly(b,h,domain=s.QQ)
def value(f,iv):
    a,b=strip(f)
    return sig(val(a,iv))*sig(val(b,iv))
A=-(h-Q(9,20))*(h-Q(5,8))/(4*h)
eq(A,-p-(J*h+I/h)/4)
e=s.Symbol("X")
def residue(f,n):
    return s.rem(f,n,e).expand().coeff(e,s.degree(n,e)-1)
W=sum(v*e**i for i,v in enumerate(S))
L=e**4-h*e**2/4+(1-1/h)*e/4
B=s.cancel(residue(W,L*L));M=s.cancel(residue(W,L))
eq(B,-(h**6+4*h**5-18*h**4+h**3+21*h*h-4)/(64*h**3))
def boxes(f):
    g,_=strip(f)
    assert g.gcd(g.diff()).degree()==0
    return [iv for iv,m in g.intervals(eps=Q(1,10**115)) if m==1]
def cuts():
    bs,dbs=boxes(B),boxes(B.diff(h))
    assert len(bs)==6 and len(dbs)==4
    def table(roots,funs):return [tuple(value(f,iv) for f in funs) for iv in roots]
    z=table(bs,(A,M,B.diff(h),Q(27,100)-h*h))
    assert z==[(1,1,-1,-1),(1,1,1,-1),(1,1,-1,1),(1,1,-1,1),(-1,1,1,-1),(-1,1,-1,-1)]
    y0=table(dbs,(B,B.diff(h,2),A))
    assert y0==[(-1,1,1),(1,-1,1),(-1,1,-1),(1,-1,-1)]
    assert all(sum(v*w*a for v,w,a in y0 if v==i)==0 for i in (-1,1))
    abox=[(c,c) for c in (Q(9,20),Q(5,8))]
    assert table(abox,(B,B.diff(h),(I/h-J*h)/4))==[(1,-1,1),(-1,-1,-1)]
    print("G0: six real B roots, four real critical points; J*=0, K>0 on first four B cuts")
cuts()

def seven():
    from runpy import run_path
    from contextlib import redirect_stdout
    from io import StringIO
    base=Path(__file__).resolve().parent.parent
    src=base/"J44BL"/"verify-index-jump.py"
    if not src.exists(): src=base/"publishJ44BL"/"verify-index-jump.py"
    assert sha256(src.read_bytes()).hexdigest()=="deb2324dd22419064e53cd3e5de0330a4d19727a91db006352fe9699e0ccb2f6"
    args=sys.argv
    try:
        sys.argv=[str(src)]
        with redirect_stdout(StringIO()):lib=run_path(str(src))
    finally:sys.argv=args
    return lib["seven"]()
def as_expr(f,Z):
    return sum((Q(str(c))*s.prod(x**j for x,j in zip(Z,m) if j) for m,c in f.to_dict().items()),s.S.Zero)

def endpoint(rows,C,X,Z):
    # Regrade K as in a_linear_head; set the R amplitude to zero.
    one=C.constant(1);o=C.constant(0)
    args=list(X);args[1]-=one;args[2]-=2*X[3];args[5]=one
    def terms(f,D):
        ds={}
        for m,c in f.to_dict().items():
            if any(m[22:]):continue
            w=sum(m[:5])+m[4]-D
            assert w>=0
            ds[(w,)+m[1:]]=c
        f=C.from_dict(ds).compose(*args)
        grouped={}
        for m,c in f.to_dict().items():
            d=m[3]+2*m[6]+sum((23-i)*m[i] for i in range(7,22))
            if d>13:continue
            key=(d,m[1],m[2],m[4],m[0]);e=(0,0,0,m[3],0,0)+m[6:]
            grouped.setdefault(key,{})[e]=c
        return [(key,C.from_dict(entry)) for key,entry in grouped.items()]
    fs=[terms(f,D) for f,D in zip(rows,[2,3,3,3,5,5,5])]
    x=[[o]*14 for _ in range(4)]
    @lru_cache(None)
    def power(e,d):
        if not any(e):return o if d else one
        j=next(i for i,g in enumerate(e) if g)
        m=tuple(t-int(i==j) for i,t in enumerate(e))
        return sum((x[j][i]*power(m,d-i) for i in range(1,d+1)),o)
    def at(i,d):
        return sum((g*power(m[1:],d-m[0]) for m,g in fs[i] if m[0]<=d),o)
    out={}
    assert not any(at(i,0) for i in range(7))
    for d in range(1,14):
        a,b,c,k=[at(i,d) for i in range(4)]
        x[0][d]=c/2;x[1][d]=a/2;x[2][d]=b+k/4;x[3][d]=-2*b-k
        power.cache_clear()
        assert not any(at(i,d) for i in range(4))
        for i in range(4,7):
            f=at(i,d)
            if f:out[d,i]=f
    assert set(out)=={(10,4),(10,5),(12,6),(13,4),(13,5)}
    assert out[10,5]==-2*out[10,4]
    assert not any(x[3][:11]) and x[3][11]
    computed=[out[10,4],x[3][11],out[12,6],out[13,5]+2*out[13,4]]
    radical_rows=compact_rows(Z[6],Z[3],list(Z[7:22])+[0,1])
    for f,rr in zip(computed,radical_rows):eq(as_expr(f,Z),rr)
    print("all four Laurent-moment identities: unspecialized weighted elimination to 13")
def exceptional(rows,C,X,Z):
    rr=[]
    for f,A0,B0 in zip(rows,[3,5,5,5,8,8,8],[0,2,2,2,3,3,3]):
        part={}
        for m,c in f.to_dict().items():
            wt=m[0]+2*m[1]+m[2]+m[3]+3*m[4];tw=m[1]-m[2]+m[4]
            assert wt<=A0 and tw<=B0
            if wt==A0:part[(B0-tw,0)+m[2:]]=c
        rr.append(as_expr(C.from_dict(part),Z))
    k,_,r,l,g,b,a=Z[:7]
    init={b:Z[20]/3}
    rr=[f.subs(init) for f in rr]
    for i,key in ((3,k),(0,r),(1,g),(4,l)):
        coeff=s.cancel(rr[i].subs(init))
        assert coeff.diff(key) and coeff.diff(key,2)==0
        init[key]=s.cancel(-coeff.subs(key,0)/coeff.diff(key))
    val=s.solve(init[k]-d,a)
    assert len(val)==1
    pol=s.cancel(rr[5].subs(init).subs(a,val[0]))
    eq(pol.subs(dict(zip(Z[7:22],S))),-(37*d*d+71)/96)
    print("exceptional axis: -(37d^2+71)/96; chi=0")
if "--cross" in sys.argv:
    cert=seven()
    endpoint(*cert[:4])
    exceptional(*cert[:4])

def j5(rows,C,X,Z):
    K,u,w,l,g,b,a=Z[:7];tau=Z[34]
    def lowest(f,n):
        wt=lambda r:r[0]+r[2]+r[3]+r[4]
        assert min(map(wt,f.monoms()))==n
        return as_expr(C.from_dict({m:c for m,c in f.to_dict().items() if wt(m)==n}).subs({0:1}),Z)
    tag={**dict(zip(Z[7:22],S)),**dict(zip(Z[22:34],R[3:15]))}
    ps=[s.cancel(lowest(f,d).xreplace(tag)) for f,d in zip(rows,[1,1,1,1,2,2,2])]
    ps=[s.cancel(f.subs({b:(y+tau/u)/3,g:(x-a)*u/2})) for f in ps]
    assert ps[1]==ps[2]==0
    for i,key in ((4,w),(5,l),(3,a)):
        z=ps[i].diff(key)
        assert z and z.diff(key)==0
        root=s.cancel(-ps[i].subs(key,0)/z)
        ps=[s.cancel(f.subs(key,root)) if f.has(key) else f for f in ps]
    zz=5*tau+2*y*u
    n=s.cancel(ps[0]*12*tau*u*zz**2);m=s.cancel(ps[6]*108*tau*zz**3)
    eq(n.subs(tau,0),u**3*(12-71*u**2/4))
    lin=s.cancel((m+36*u*n)/tau)
    z0=s.rem(lin.subs(tau,0),u*u-Q(48,71),u)
    assert z0.diff(u)<0 and z0.diff(u)**2*Q(48,71)>z0.subs(u,0)**2
    print("J5 finite pair:",s.factor(z0),"hence both contributions -1")

def finite_cuts(rows,C,X,Z):
    K,uu,ww,l,g,b,a=Z[:7]
    tag={**dict(zip(Z[7:22],S)),**dict(zip(Z[22:],R[3:])),a:-h/4,b:(1-1/h)/4}
    def row(i):
        expr=as_expr(rows[i].subs({1:0,2:0,4:0}),Z)
        return s.Poly(expr.xreplace(tag),l)
    cc=row(1).as_expr()/h-h*row(2).as_expr()
    a2,a1,a0=[s.cancel(y.subs(K,A/M)) for y in s.Poly(cc,l).all_coeffs()]
    y3,y2,y1,y0=[s.cancel(y.subs(K,A/M)) for y in row(3).all_coeffs()]
    eq(a2,2*h*A/M*B.diff(h))
    eq(a0.diff(T),(Q(27,100)-h*h)/h*(A/M)**2)
    eq(y3,2)
    assert not (a2.has(T) or a1.has(T) or y2.has(T) or y1.has(T))
    assert not y0.diff(T,2)
    def reduced(f):
        n,d=s.cancel(f).as_numer_denom()
        assert not d.has(T)
        modulus=strip(B)[0].as_expr()
        return s.rem(n,modulus,h)*s.invert(d,modulus,h)
    def red(f):return s.rem(s.cancel(reduced(f)),strip(B)[0].as_expr(),h)
    a2,a1,a0,y3,y2,y1,y0=map(red,(a2,a1,a0,y3,y2,y1,y0))
    D=red(a1*a1-4*a2*a0)
    r=red(y1*a2*a2-y2*a1*a2+y3*(a1*a1-a0*a2))
    t=red(y0*a2*a2-y2*a0*a2+y3*a0*a1)
    V=red(a2*(a2*t*t-a1*r*t+a0*r*r))
    def coeff(f,iv):
        return tuple(sig(val(s.Poly(z,h),iv)) for z in s.Poly(f.subs(T,T+100),T).all_coeffs())
    for i,iv in enumerate(boxes(B)[:4]):
        sign=1 if i else -1
        assert coeff(D,iv)==coeff(r,iv)==(sign,)*2
        assert coeff(V,iv)==(-sign,)*4
    print("finite B cuts D,g,V signs (all coefficients in T-100): --+, then ++- three times")
if "--cross" in sys.argv:
    j5(*cert[:4])
    finite_cuts(*cert[:4])

for eps in (-1,1):
    z9=(1-eps)//2
    j_5=-eps-2
    j_6=-2+2
    chi=0
    g0=2+0-6
    twice=21-1+2*eps-5-6+2*chi+j_5+j_6+2*g0+2*z9
    assert twice==0
assert sum(abs(z) for z in S)**2<900
assert 16**22*10**(10*22) < 10**264
print("two limiting A indices zero. Not a count of all real inverses.")
print("J44BM OK")
