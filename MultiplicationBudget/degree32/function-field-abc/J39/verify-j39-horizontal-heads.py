"""J39: a horizontal B conormal leaves at most octic and quartic physical heads.
Only exact QQ / ZZ operations. --cross checks the two F=1 residual centres against
the pinned full-eleven-row model; no saturated reflection pencil counts are used.
"""
import sys
if not __debug__:raise RuntimeError('enable assertions')
def unit(y,z):
    gb=s.groebner(y,*z,order='grevlex',domain=s.QQ)
    assert list(gb)==[1]
def clear(z):return s.together(z).as_numer_denom()[0]
def exactint(z):
    assert int(z)==z
    return int(z)
import sympy as s
X,a,b,d,f,g,t,c=s.symbols('X a b d f g t c')
def phys(a,b,d,f,g,t,c):
    T=X**12+a*X**10+b*X**9+d*X**8+f*X**6+g*X**5+t*X**4
    V,Y0=s.div(X**32,T**2,X)
    P,R=s.div(Y0,T,X)
    W,L=s.div(T,V,X)
    A,B=V.coeff(X,6),V.coeff(X,5)
    k,l=W.coeff(X,2),W.coeff(X,1)
    h=V.coeff(X,3)-A*l-B*k+2*k*l
    J=L.coeff(X,3)-k*L.coeff(X,5)-l*L.coeff(X,6)
    N=(V.coeff(X,4)-A**2)*P.coeff(X,11)+B*P.coeff(X,10)+A*P.coeff(X,9)-P.coeff(X,7)
    def pi(pp,j):
        return pp.coeff(X,j)-V.coeff(X,j)*pp.coeff(X,8)
    rows=[11,10,9,7,6,5,3]
    pp=[s.factor(pi(P,i)) for i in rows]
    rr=[s.factor(pi(R,i)) for i in rows]
    return [s.factor(x) for x in [h,J,N,P.coeff(X,11)*J-h*N]],pp,rr,[s.factor(x-c*y) for x,y in zip(rr,pp)]
import sympy as s
X,a,b,d,f,g,t,c,j,r,N,h7,u,v=s.symbols('X a b d f g t c j r N h7 u v')
def odd(a,b,d,f,g,t,c,j,r,N,h7):
    import sympy as s
    h=s.Symbol('h')
    Te=X**12+a*X**10+d*X**8+f*X**6+t*X**4
    To=b*X**9+h7*X**7+g*X**5+j*X**3+r*X
    Ve,Y0=s.div(X**32,Te**2,X)
    Pe,Re=s.div(Y0,Te,X)
    Vo,Y1=s.div(N*X**29-2*Te*To*Ve,Te**2,X)
    Po,Ro=s.div(Y1-To*Pe,Te,X)
    We,Le=s.div(Te,Ve,X); Wo,Lo=s.div(To-We*Vo,Ve,X)
    A,B=Ve.coeff(X,6),Vo.coeff(X,5)
    k,l=We.coeff(X,2),Wo.coeff(X,1)
    h=Vo.coeff(X,3)-A*l-B*k+2*k*l
    J=Lo.coeff(X,3)-k*Lo.coeff(X,5)-l*Le.coeff(X,6)
    M=(Ve.coeff(X,4)-A**2)*Po.coeff(X,11)+B*Pe.coeff(X,10)+A*Po.coeff(X,9)-Po.coeff(X,7)
    def pi(pp,p,i):return pp.coeff(X,i)-p.coeff(X,8)*Vo.coeff(X,i)
    rows=[11,9,7,5,3]
    pp=[s.factor(pi(Po,Pe,i)) for i in rows];rr=[s.factor(pi(Ro,Re,i)) for i in rows]
    return [s.factor(x) for x in (A,B,k,l,h,J,M,Po.coeff(X,11),Lo.coeff(X,7))],pp,rr,[s.factor(x-c*y) for x,y in zip(rr,pp)]

def low_heads():
    assert s.expand(phys(a,0,d,f,g,t,c)[0][3]+18*a*a*g*g)==0
    hp,p0,r0,e0=phys(0,1,d,f,g,t,c)
    assert s.expand(hp[3]+6*(f+6)*(3*f-2))==0
    for z in (s.Rational(2,3),-6):
        for eq,vs in [(p0,(t,g,d)),(e0,(c,t,g,d))]:unit([q.subs(f,z) for q in eq],vs)
    _,p0,r0,e0=phys(0,0,d,f,1,t,c)
    unit(p0,(t,f,d));unit(e0,(c,t,f,d))
    print('Physical ninth and fifth: 6 unit ideals over Q; tenth implies an even leading form.')

def ten_early():
    hd,pp,rr,ee=phys(1,0,d,f,0,t,c)
    H,p0,r0,e0=odd(1,0,d,f,g,t,c,j,0,0,0)
    assert H[4]==0 and s.expand(H[5]-j+3*g)==0 and s.expand(H[7]+2*j-6*g)==0
    for eq,vs in [(pp+p0,(t,f,d)),(ee+e0,(c,t,f,d))]:
        unit([q.subs({g:1,j:3}) for q in eq],vs)
    print('Tenth: no earlier odd jet in either constant chart.')
low_heads();ten_early()
hd,pp,rr,ee=phys(1,0,d,f,0,t,c)
hh,p1,r1,e1=odd(1,b,d,f,g,t,c,j,(2-5*b)*t,1,1-2*b)

det0=s.factor(hh[4]*hh[6]-hh[5]*hh[7])

def corows():
    Te=X**12+X**10+d*X**8+f*X**6+t*X**4
    To=b*X**9+(1-2*b)*X**7+g*X**5+j*X**3+(2-5*b)*t*X
    Ve,Y0=s.div(X**32,Te**2,X)
    Vo,_=s.div(X**29-2*Te*To*Ve,Te**2,X)
    aa=s.factor(-Ve.coeff(X,2)/5)
    v=2-5*b
    gexpr=s.factor(Vo.coeff(X,1)-aa*(2-5*b)-(Ve.coeff(X,4)-aa)*v)
    gg=gexpr.coeff(g,0)/2
    je=s.factor(hh[7]-aa*hh[4])
    jj=s.factor(s.expand(je).coeff(j,0)/2).subs(g,gg)
    return aa,gg,jj,Ve,Vo
aa,gg,jj,Ve,Vo=corows()
def sub(Q):return s.factor(Q.subs(j,jj).subs(g,gg))
hl=sub(hh[6]-aa*hh[5]);of=[sub(q) for q in e1];pof=[sub(q) for q in p1]

assert s.expand(hh[7].subs(g,gg).subs(j,jj)-aa*hh[4])==0
assert s.expand(Vo.coeff(X,1).subs(g,gg)-Ve.coeff(X,4)*(2-5*b))==0
assert s.expand(hh[0]-hh[2])==-5 and hh[8]==0
assert s.expand(hh[1]-hh[3]-2+5*b)==0 and s.expand(Vo.coeff(X,3)+2*(2-5*b))==0
assert not s.expand(2*jj+10*b*f+15*b-4*f-5)
assert not s.expand(2*gg+4*b*d+9*b-2*d-3)
assert max(s.Poly(v,b,g,j).total_degree() for v in r1)==1
assert s.Poly(det0,b,g,j).total_degree()==2
unit([pp[1],pp[4],rr[1],rr[4]],(t,f,d))
unit(pp+p1+[det0],(b,g,j,t,f,d))
print('Tenth: the projective constant infinity case is empty.')

from flint import fmpz_mpoly_ctx,nmod_mpoly_ctx
def zring(m=0):
    global R,dd,ff,tt,cc,Q,P,Qe,Pe,Mix,delta
    R=nmod_mpoly_ctx.get(('d','f','t','c'),m) if m else fmpz_mpoly_ctx.get(('d','f','t','c'))
    dd,ff,tt,cc=R.gens()
    def cv(z):
        return R.from_dict({k:exactint(w) for k,w in s.Poly(z,d,f,t,c).terms()})
    Pe=[cv(pp[i]) for i in (1,4)];Qe=[cv(rr[i]) for i in (1,4)]
    def lin(rows):
        return [[cv(s.Poly(y,b,g,j).coeff_monomial(zz)) for zz in (b,g,j,1)]for y in rows]
    P=lin(p1);Q=lin(r1)
    Mix={(x,y):cv(s.Poly(det0,b,g,j).coeff_monomial(xx*yy)) for x,xx in enumerate((b,g,j,1)) for y,yy in enumerate((b,g,j,1)) if x<=y}
    delta=Qe[0]*Pe[1]-Qe[1]*Pe[0]
def detm(a):
    if len(a)==1:return a[0][0]
    return sum((1-2*(i%2))*q*detm([row[:i]+row[i+1:] for row in a[1:]]) for i,q in enumerate(a[0]))

def Urows():
    return [detm(Q[:i]+Q[i+1:]) for i in range(5)]
def mixed(idx):
    sub=[Q[i] for i in idx]
    cs=[(-1)**k*detm([r[:k]+r[k+1:] for r in sub]) for k in range(4)]
    return sum(x*cs[i]*cs[j] for (i,j),x in Mix.items())

zring()
mz=Urows()
u0=Qe[0].resultant(Qe[1],2)
u1=[u0.resultant(Qe[0].resultant(z,2),1) for z in mz[:2]]
g0=u1[0].gcd(u1[1])
assert [x.degrees()[0] for x in u1]==[617,586] and g0.degrees()[0]==58
mx=mixed([0,1,2]);g1=g0.gcd(u0.resultant(Qe[0].resultant(mx,2),1))
assert g1.is_constant() and g1
print('Tenth, c=0: 617,586 -> 58 -> constant, including the rank-drop locus.')

def table(Qs):
    return [[s.Poly(s.expand(q),t,c).coeff_monomial(z) for z in [1,t,t**2,t**3,c,c*t]] for q in Qs]
Q0=[ee[1],ee[4]]+of
mtab=table(Q0)

from flint import fmpz_mpoly_ctx,nmod_mpoly_ctx
def rmat(m=0):
    global R,dd,ff,LL,QQ,mt
    R=nmod_mpoly_ctx.get(('d','f'),m) if m else fmpz_mpoly_ctx.get(('d','f'))
    dd,ff=R.gens()
    def cv(x):return R.from_dict({k:exactint(v) for k,v in s.Poly(x,d,f).terms()})
    LL=cv(s.expand(hl*5).coeff(b))
    QQ=cv(-s.expand(hl*5).coeff(b,0))
    def ev(x):return cv(s.expand(x).coeff(b,0))*LL+cv(s.expand(x).coeff(b))*QQ
    mt=[[ev(z*2) for z in m]for m in mtab]
    return mt
def detm(a):
    if len(a)==1:return a[0][0]
    return sum((1-2*(i%2))*q*detm([row[:i]+row[i+1:] for row in a[1:]]) for i,q in enumerate(a[0]) if q)
def minors(mt):
    return [detm(mt[:i]+mt[i+1:]) for i in range(7)]

def cr(W,idx):
    sub=[W[j] for j in idx]
    return [(-1)**k*detm([r[:k]+r[k+1:] for r in sub]) for k in range(6)]

W=rmat()
assert s.degree(hl,b)==1 and all(s.degree(q,b)<=1 for q in Q0)
assert all(not s.expand(q-sum(y*v for y,v in zip(row,[1,t,t**2,t**3,c,c*t]))) for row,q in zip(mtab,Q0))
assert 8*QQ-3*LL==-35*(2*dd+ff-1)
df=25*dd**2-30*dd+27
assert LL.subs({1:0})==24*dd**2+338*dd-321
assert LL.compose(dd,1-2*dd)==-8*df
mis=minors(W)
mm=[]
for idx,x0 in enumerate(mis):
    y0=LL if idx in [0,1] else LL**2
    y1=x0//y0
    assert y0*y1==x0
    mm.append(y1)
a0,a1,a2,a3,a4,a5=cr(W,[0,1,2,3,4])
u0=a1*a1-a0*a2;crit=u0//(LL**4);assert crit*LL**4==u0
rs=[mm[6].resultant(q,1) for q in [mm[5],mm[4],crit]]
gd=rs[0].gcd(rs[1]);gt=gd.gcd(rs[2])
assert [x.degrees()[0] for x in rs[:2]]==[225,240]
assert gd.degrees()[0]==171 and gt.degrees()[0]==32
assert not gt%(df**16)
gf=mm[5].resultant(df,0).gcd(mm[6].resultant(df,0))
assert gf.degrees()[1]==8 and not gf%((25*ff**2+10*ff+73)**4)
assert mm[6].resultant(5*ff-10*dd+7,1).gcd(df).is_constant()
unit([clear(q.subs(f,1-2*d)) for q in Q0]+[25*d*d-30*d+27],(c,b,t,d))
print('Tenth, c nonzero: linearized 7x6 minors, quadratic cofactor relation, exceptional d,f and last unit ideal checked.')

def sixth():
    hs,pp,rr0,ee=phys(0,0,d,1,0,t,c)
    h0,p0,r0,e0=odd(0,b,d,1,g,t,c,j,r,N,0)
    assert h0[4]==0 and s.expand(h0[5]-N+3*b-j)==0 and s.expand(h0[7]+2*h0[5])==0
    assert s.expand(h0[6]+6*((2*b-N)*d+g))==0
    assert pp[1]==6*d and s.expand(pp[4]-6*(t-d*d))==0
    h,p1,r1,e1=odd(0,b,d,1,g,t,c,3*b-N,r,N,0)
    def Mco(eq):return s.Matrix([[s.expand(q).coeff(z,1) for z in (b,g,r,N)] for q in eq])
    L=Mco(e1)
    assert all(not s.expand(z) for z in L*s.Matrix([b,g,r,N])-s.Matrix(e1))
    assert L.subs({d:0,t:0})==s.Matrix([[-5,0,0,2],[0,0,2*c-3,0],[0,4-6*c,0,0],[5-15*c,0,0,6*c-2],[0,0,1-4*c,0]])
    assert Mco(p1).subs({d:0,t:0})==s.Matrix([[0,0,0,0],[0,0,-2,0],[0,6,0,0],[15,0,0,-6],[0,0,4,0]])
    x=s.symbols("x")
    D=-4+9*x-6*x**2+3*x**3
    C=(2*(-5+12*x-3*x**2)+4*D)/(6*D)
    Lr=L.subs(t,x*d**2)*s.diag(1,d,d**2,1)
    Lr=s.diag(1,d**-2,d**-1,1,d**-2)*Lr
    def rn(z):
        pol=s.Poly(s.expand(z),d)
        assert all(k[0]%3==0 for k,u in pol.terms())
        return s.cancel(D*sum(u*(2/D)**(k[0]//3) for k,u in pol.terms()).subs(c,C))
    m=Lr.applyfunc(rn)
    assert not s.expand((ee[1]*(d*d-t)+ee[4]*d).subs(t,x*d*d)-d**3*(d**3*D-2))
    assert not rn(ee[1].subs(t,x*d*d)/d)
    m=m.applyfunc(lambda z:s.cancel(z*D))
    di=[s.Poly(m[[j for j in range(5) if j!=i],:].det(method='berkowitz'),x,domain=s.QQ) for i in range(5)]
    gc=di[0]
    for z in di[1:]:gc=gc.gcd(z)
    gc=gc.monic()
    while gc.degree()>0:
        pt=gc.gcd(s.Poly(D,x,domain=s.QQ))
        if pt.degree()==0:break
        gc=gc.exquo(pt)
    q=15*x**4-60*x**3+102*x**2-106*x+39
    assert s.expand(15*gc.as_expr()-q)==0
    def modq(z):return s.rem(z,q,x,domain=s.QQ)
    km=[modq((-1)**j*m[0:3,[i for i in range(4) if i!=j]].det()) for j in range(4)]
    assert s.gcd(km[3],q,x)==1
    assert all(not modq(15*km[j]-km[3]*z) for j,z in enumerate([6,4,2*x,15]))
    print('Sixth: exact 5x4 cofactor test, quartic and kernel, homogeneous and projective pure heads checked.')
sixth()
def cross():
    from pathlib import Path
    from hashlib import sha256
    import reflection_free_sixth as A
    import reflection_free_sixth_layers as R
    import reflection_sixth_packet as Z
    for key,ref in [
        ('reflection_free_rows','e2daf5170368371fa396da1669237980c77972e7772c5dc06a85e74b72437ab7'),
        ('reflection_free_sixth','6ace3a1dadafcae78c0e8564fe5a7419e5992aac3cd35f1596a3c77c60ab0e79'),
        ('reflection_free_sixth_layers','cab81ef0cfd7b7d3a30c6f98209f9e01c4f0b49e0697b8bf585b74de16990499'),
        ('reflection_sixth_packet','a1bbc5134e06c7a94f4ecfeb8af5bdb0e80dd2f20bb530d9516690aaca13c404')]:
        assert sha256(Path(sys.modules[key].__file__).read_bytes()).hexdigest()==ref
    assert A.jet(A.eqs[1]).subs({0:0,1:0,2:0,4:0,5:0,6:0,8:0,9:0,10:0})==A.u
    # Fixed target: r^3 Y29 is NOT considered little-o(r^3).
    w=R.w;ct=R.ctx
    a,b,d,ss,g,x,t,u,c,r,y,n,m,p,*_=ct.gens()
    B=[R.S7/w,R.S6,R.S5/w,R.S3/w,R.r11/w,R.r10,R.r9/w,R.r7/w,R.r6,R.r5/w,R.r3/w,R.D[2]]
    B=[R.sub(pp,1,b+R.fmpq(2,5)) for pp in B]
    cut=[4,2,3,2,3,1,2,4,2,3,2,1]
    wt=R.orders(1)
    assert wt[15]==3 and wt[8]==0
    assert all(sum(z*k for z,k in zip(mo,wt))>=e for pp,e in zip(B,cut) for mo in pp.monoms())
    Q=[R.jet(pp,kk,wt).subs({8:0}) for pp,kk in zip(B,cut)]
    assert all(not pp.derivative(15) for pp in Q)
    assert Q[5]*27==-5*d-9*ss and Q[11]==d+ss
    for idx,var in [(1,7),(3,0),(2,1)]:
        coeff=Q[idx].derivative(var)
        assert coeff.is_constant() and coeff
        Q=[R.sub(pp,var,ct.gen(var)-Q[idx]/coeff) for pp in Q]
    Q[10]-=Q[8]/5
    Q=[pp.subs({2:0,3:0}) for pp in Q]
    assert 27*Q[6]==-x*x-9*r and 81*Q[10]==x*x+3*r
    Q=[pp.subs({5:0,9:0}) for pp in Q]
    assert 3*Q[0]==2*g and 243*Q[8]==36*t-4*y+2*n
    assert 4860*R.sub(Q[7].subs({4:0}),6,(2*y-n)/18)==-48*m-5*n*n-40*n*y+60*p+40*y*y
    print('Finite F=1 centre: actual D2 plus remainder 10 kill d,s; remainder 6 forces the independent high-label contradiction.')
    assert all(all(mon[4]%2==0 and mon[20]==0 for mon in pp.monoms()) for pp in Z.E)
    J=Z.initial(Z.E,Z.wt,[1,2,1,2,1,2,2,3,4,1,2],[(0,7),(4,6),(9,1),(2,0),(5,2),(6,9),(10,3),(7,8),(8,4)])
    e,w=Z.e,Z.w
    L=(8*Z.n-7*Z.y)/24
    assert J[1]==(5920*e**2+480*e*w+9*w**2)/360+L*w
    assert J[3]==(9200*e**2+1120*e*w+33*w**2)/600-L*w
    assert J[1]+J[3]==16*(55*e+3*w)*(65*e+3*w)/1800
    for den in [55,65]:assert 5920*9-480*3*den+9*den**2!=0
    print('Polar F=1 centre: full 11-row supports and transverse quadratics; ow=O(rho^6) contradicts the fixed nonzero Y29.')
if '--cross' in sys.argv:cross()
