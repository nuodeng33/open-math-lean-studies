"""J44AE. Conormal exclusion and exact changes of A variables.
Requires sympy, python-flint. Standalone. Optional --cross uses upstream
a_orientation.py and c_wall_duals.py at ebd7f53001554bc0566b20fc881f3adabeaf2797.
Never use -O. No network or writes.
"""
import sys
from flint import fmpq as QQ, fmpq_mpoly_ctx as CT, nmod_mat as MM
P=101
if not __debug__:raise RuntimeError('assertions required')
cross='--cross' in sys.argv
if cross:import c_wall_duals as old
def Ctest(m,k):
    """Direct solve with c0 last; exact 4 by 4 Sylvester determinant."""
    ids=[0,1,2,3,4,4+k] if k<4 else list(range(7))
    cols=[1,2,3,4,5,6]+([0] if k==4 else [])
    L=MM([[m[i+h] for h in cols] for i in ids],P)
    assert L.det()
    coeff=L.solve(MM([[-m[8+i],-m[i]] for i in ids],P))
    c,r=[0]*9,[0]*9
    c[8]=r[0]=1
    for row,h in enumerate(cols):
        c[h]=int(coeff[row,0]);r[h]=int(coeff[row,1])
    def val(f,g,i):
        return sum(fi*gj*m[i+a+b] for a,fi in enumerate(f) for b,gj in enumerate(g))%P
    if k==4:return (2*c[3]-c[6]*c[5])%P,val(c,c,0)
    p,q=[[val(c,c,h),2*val(c,r,h)%P,val(r,r,h)] for h in (0,k)]
    syl=MM([p+[0],[0]+p,q+[0],[0]+q],P)
    return int(syl.det()),(p[1]*q[2]-q[1]*p[2])%P

def certify(label,mat,tcol,nobs=0):
    assert mat.det()
    n=mat.ncols()
    jac=MM([[int(mat[j,i]) for j in range(n)] for i in range(n) if i!=tcol],P)
    N,dn=jac.nullspace()
    assert dn==1
    full=[int(N[j,0]) for j in range(n)]
    assert any(full[nobs:]) and all(not v for row in (jac*MM([[v] for v in full],P)).tolist() for v in row)
    m=full[nobs:]
    if len(m)==27:m=[0,0,0,m[0],0]+m[1:]
    assert len(m)==31 and m[3] and not any(m[k] for k in (0,1,2,4))
    checks=[Ctest(m,k) for k in (1,2,4)]
    for k,(r,s0) in zip([1,2,4],checks):
        if label=='C-'+str(k):assert r==0 and (s0!=0 if k<4 else s0==0)
        else:assert r!=0 if k<4 else (r,s0)!=(0,0)
        if cross:assert old.candidate(m,k)==(r,s0)
    print(label,'det',int(mat.det()),'m3',m[3],checks,flush=True)
    return m

def verifyC():
    """Exact rational Jacobian from the three reflected formulas."""
    import sympy as S
    vs=S.symbols('c0:31')
    X=S.Symbol('X')
    pt=[2,-2,3,10,1,-2,1,1,3,2,-3,2,1,2,4,-3,2,2,3,-5,0,4,3,-1,5,2,5,7,6,-2,1]
    cp=dict(zip(vs,pt))
    for k in (1,2,4):
        A,B,C,chi,F,G,H=vs[:7]
        L,M,W,z=vs[17:21]
        if k==4:chi=A*B/2+z*vs[3]
        D=X**8+A*X**6+B*X**5+C*X**4+chi*X**3+F*X**2+G*X+H
        T=X**12+sum(vs[i+7]*X**d for i,d in enumerate([10,9,8,6,5,4,3,2,1,0]))
        T+=X**7*(chi+A*vs[8]+B*vs[7]-2*A*B)
        rem=S.rem(T.xreplace(cp),D.xreplace(cp),X)
        assert rem.coeff(X,6)==7
        if k==4:assert (vs[7]-3*A/2).xreplace(cp)==-2
        e=X**k if k!=4 else X**4+(A*X**2+B*X)/2
        w=L*D+(M*X**4+W*X**(3-k) if k!=4 else M*X**2+W*X)
        V=vs[21]*D+vs[22]*X**4+vs[23]*X**2+vs[24]*X+vs[25]
        y=D*(T**2-2*e*w-z*w**2+V+(vs[3]*X**3 if k==4 else 0))+vs[26]*T
        y+=vs[27]*X**4+vs[28]*X**2+vs[29]*X+vs[30]
        cols=[S.expand(y.diff(u).xreplace(cp)) for u in vs]
        mat=MM([[mod(col.coeff(X,h)) for col in cols] for h in range(31)],P)
        assert int(mat.det())=={1:81,2:47,4:10}[k]
        m=certify('C-'+str(k),mat,20)
        if cross:assert old.normal(k)==m

def mod(e):
    if isinstance(e,int): return e%P
    return int(e.p)*pow(int(e.q),-1,P)%P
verifyC()

# A charts, direct Laurent expansions and exact Jacobians.
import sympy as s
a,b,x,y,z,q,j,m12,m10,m9,m7,n6,n5,n3,Q=s.symbols('a b x y z q j m12 m10 m9 m7 n6 n5 n3 Q')
A=x-2*a;B=y-2*b;C=z-2*a*y-2*b*x+6*a*b
d=x-a;f=y-b;g=z-a*f-b*d
mu=m12-a*d
H6=m10-b*f-d*mu
H5=m9-a*g-f*mu
H3=m7-g*mu-a*H5-b*H6
u=n6-q*H6-j*A;w=n5-q*H5-j*B
r=n3-q*H3-j*C
D=r-(y-3*b)*u-(x-3*a)*w
pA=2*w*A+D;pB=2*u*B+D;pC=2*u*w*C+r*D
t,lam,nu,eps=s.symbols("t lam nu eps")
def raw(v):
 return s.cancel(v.subs(q,t*Q).subs(a,1/t))
u0=raw(t*t*u); w0=raw(t*w); rr0=raw(t*t*r); D0=raw(t*t*D)
dc=[2*t*u0*w0,u0*raw(t*t*pA),t*w0*raw(t*t*pB),raw(t**4*pC)]
delta=Q*x*y-Q*z+j*y-n5
def cf0(v,tag):
 if not tag:return s.expand(v).coeff(t,0),s.expand(v).coeff(t,1)
 v0=s.expand(v.subs(b,t*delta/(2*Q)+t*t*eps))
 assert s.expand(v0.coeff(t,0))==0 and s.expand(v0.coeff(t,1))==0
 return s.factor(v0.coeff(t,2)),s.factor(v0.coeff(t,3))
def compact(tag):
    yt=s.symbols("m0:17");n4,n2,n1=s.symbols("n4 n2 n1")
    ma=list(yt[:15])+[s.S(0),s.S(1)]
    for i,p in [(14,x),(13,y),(11,z),(12,m12),(10,m10),(9,m9),(7,m7)]:ma[i]=p
    beta=t*delta/(2*Q)+t**2*eps if tag else b
    eb=s.expand((raw(q*g).subs(b,beta)))
    na=[0,n1,n2,n3,n4,n5,n6,eb,j,t*Q*(y-beta),Q*(t*x-1),0,Q*t]
    mc=[s.S(0)]*13
    for i,pi in zip([8,6,5,3],dc):
      q0,q1=cf0(pi,tag);mc[i]=q0+t*q1
    mm=[s.expand(sum(ma[i]*ma[k-i] for i in range(max(0,k-16),min(16,k)+1))) for k in range(31)]
    nn=[s.expand(sum(na[i]*na[k-i] for i in range(max(0,k-12),min(12,k)+1))) for k in range(31)]
    Y=[(mm[k]-nn[k]+(lam*na[k]+nu*mc[k] if k<=12 else 0)) for k in [3,*range(5,31)]]
    vs=ma[:15]+[Q,j,n6,n5,n4,n3,n2,n1,eps if tag else b,lam,nu,t]
    return Y,vs

def finite(kind):
    yt=s.symbols("m0:17");n4,n2,n1=s.symbols("n4 n2 n1");us,ws,hs,js=s.symbols("us ws hs js")
    ma=list(yt[:15])+[s.S(0),s.S(1)]
    for i,p in [(14,x),(13,y),(11,z),(12,m12),(10,m10),(9,m9),(7,m7)]:ma[i]=p
    if kind==0:
       us=t;h0=2*us*ws*js/hs;z0=js
       aux=[ws,hs,js]
    elif kind==1:
       ws=t;h0=2*us*ws*js/hs;z0=js
       aux=[us,hs,js]
    else:
       hs=t;h0=nu;z0=hs*h0/(2*us*ws)
       aux=[us,ws,nu]
    rw=hs+(y-3*b)*us+(x-3*a)*ws
    na=[0,n1,n2,q*H3+j*C+rw,n4,q*H5+j*B+ws,q*H6+j*A+us,q*g,j,q*f,q*d,0,q]
    mc=[0,0,0,h0*C+z0*rw,0,h0*B+z0*ws,h0*A+z0*us,0,h0,0,0,0,0]
    mm=[sum(ma[i]*ma[k-i] for i in range(max(0,k-16),min(16,k)+1)) for k in range(31)]
    nn=[sum(na[i]*na[k-i] for i in range(max(0,k-12),min(12,k)+1)) for k in range(31)]
    Y=[(mm[k]-nn[k]+(lam*na[k]+mc[k] if k<=12 else 0)) for k in [3,*range(5,31)]]
    vs=ma[:15]+[q,j,a,b,n4,n2,n1,lam,*aux,t]
    return Y,vs

def checkA():
    aa,bb,om=s.symbols('aa bb om')
    da,db=A+aa,B+bb
    dc0=g-da*f-db*d+2*da*db
    h0,h1,h2=H6-om*aa,H5-om*bb,H3-om*(dc0-C)
    assert s.expand(dc0-C-(y-3*b)*aa-(x-3*a)*bb-2*aa*bb)==0
    vv=j-q*om
    sub={n6:q*h0+j*da,n5:q*h1+j*db,n3:q*h2+j*dc0}
    for p0 in (u-vv*aa,w-vv*bb,r-vv*(dc0-C),D-2*aa*bb*vv):
        assert s.expand(p0.xreplace(sub))==0
    for e0 in [h0+om*(da+a)+b*f+(mu-om)*d-m10,h1+om*(db+b)+a*g+(mu-om)*f-m9,
               h2+om*dc0+a*(h1+om*db)+b*(h0+om*da)+(mu-om)*g-m7]:
        assert s.expand(e0)==0
    X,Y=s.symbols("X Y")
    assert s.expand(raw(mu)-(1+t*X)/t**2-m12+(x+X)/t)==0
    assert s.expand(raw(H6)+(m12-(x+X)/t)*raw(A)+(-1-2*t*X+t*t*Y)/t**3
                    -(m10-b*f+(-m12-x*X+Y)/t))==0
    def jet(p,values):
        h=s.expand(p)
        assert h.is_polynomial(t)
        for i,h0 in enumerate(values):assert s.expand(h.coeff(t,i)-h0)==0
    jet(u0,[-Q]);jet(w0,[Q*b,2*b*j-delta]);jet(rr0,[-Q*y+2*Q*b]);jet(D0,[2*Q*b])
    jet(dc[0],[0,-2*Q**2*b])
    jet(dc[1],[2*Q**2*b,-Q*(delta+6*Q*b*x+2*b*j)])
    jet(dc[2],[0]);jet(dc[3],[2*Q**2*b*(y-4*b)])
    jet(raw(t*(C*u0-rr0*A)),[-2*Q*b,Q*(2*b*x+x*y-z)])
    assert s.expand(cf0(dc[0],1)[0]-Q*delta)==0
    print('A shape, q shifts, leading and rescaled jets: exact')

def directA():
    from a_orientation import ordered,QQ as R
    # Start with original ordered A parameters and recover the new coordinates.
    for seed in (-4,1,6):
        vs=[R((i+1)**2+seed*(2*i-1)+6,5) for i in range(31)]
        D6,D5,D3,d0,f0,t6,t5,t3,a0,b0,omega,alpha=vs[:12]
        q0,j0=vs[20:22]
        Y,e0,N=ordered(vs)
        vs0=vs[:];vs0[20:]=[R(0)]*11
        sq=ordered(vs0)[0]
        M=[R(0)]*16+[R(1)]
        for i in reversed(range(16)):
            M[i]=(sq[16+i]-sum(M[k]*M[16+i-k] for k in range(i+1,16)))/2
        cp={v0:s.Rational(n0.numerator,n0.denominator) for v0,n0 in zip(
            [a,b,x,y,z,q,j,m12,m10,m9,m7,n6,n5,n3],
            [a0,b0,M[14],M[13],M[11],q0,j0,M[12],M[10],M[9],M[7],N[6],N[5],N[3]])}
        val=lambda f0:R(str(f0.xreplace(cp)))
        u1,w1,r1,D1=map(val,[u,w,r,D])
        V=2*u1*w1/D1
        assert V==j0-q0*omega and (j0-V)/q0==omega
        assert (val(A)+u1/V,val(B)+w1/V,val(C)+r1/V)==(D6,D5,D3)
        assert (val(H6)-omega*u1/V,val(H5)-omega*w1/V,val(H3)-omega*r1/V)==(t6,t5,t3)
        assert (val(d),val(f),val(mu)-omega)==(d0,f0,alpha)
        lam0=vs[25]/q0
        h=vs[26]-j0*lam0
        for k in [3,*range(5,33)]:
            res=sum(N[i]*N[k-i] for i in range(max(0,k-12),min(k,12)+1))
            assert Y[k]==sq[k]-res+(lam0*N[k] if k<=12 else 0)+h*{8:1,6:D6,5:D5,3:D3}.get(k,0)
    print("Upstream ordered A: three exact reconstructions; C formulas and conormals cross-checked")

def testA(kind,tag,expected):
    Y,vs=(finite if kind=='F' else compact)(tag)
    mtx=s.Matrix(Y).jacobian(vs)
    cp={v:(i+2)**2-5*i for i,v in enumerate(vs)}
    cp[t]=0;cp[Q]=-3
    mat=MM([[mod(e.xreplace(cp)) for e in ll] for ll in mtx.tolist()],P)
    assert int(mat.det())==expected
    certify('A-'+kind+str(tag),mat,26)
checkA()
if cross:directA()
for i0,d0 in enumerate((11,55)):testA('Q',i0,d0)
for i0,d0 in enumerate((26,29,15)):testA('F',i0,d0)

# B. Transverse chart block from J44AD verify-b-ends.py section V
# (SHA256 c9c9cfe3157ceb0d700ec6c3c59b011b7aa6a8a4fdac0c9e59596c41d783f0f9);
# certify the target conormal after quotienting the auxiliary equations.
names='A B C D E J k l W0 L0 L1 L2 L3 L4 F G chi al be e2 e1 t'.split()+['p'+str(i) for i in range(12)]+['r'+str(i) for i in [0,1,2,4,8]]+['x']
ct=CT.get(names,ordering='lex')
gg=ct.gens()
A,B,C,D,E,J,k,l,W0,L0,L1,L2,L3,L4,F,G,chi,al,be,e2,e1,t=gg[:22]
pp=gg[22:34];rr=gg[34:39]
x=gg[-1]
idx=[3,5,6,7,9,10,11]
free=[0,1,2,4,8]
U=x**4+(A-k)*x**2+(B-l)*x
W=x**4+k*x**2+l*x+W0
p=101
def cf(R,j):return ct.from_dict({e[:-1]+(0,):v for e,v in R.to_dict().items() if e[-1]==j})
def evalat(w,cap):
 return w(*[cap.get(s,0) for s in names])
def make(V,L,h,a,b,t0):
    K=V-U*W-h*x**3
    base=h*x**3*V-U*L
    if t0=='beta':
        rhs=a*base+a**2*U*K-a**3*U**2+(V-a*U)*(e2*x**2+e1*x)-(pp[6]*x**6+pp[5]*x**5+pp[3]*x**3)
    elif t0=='c':
        rhs=a*base+t*a**2*U*K-t**2*a**3*U**2+(V-t*a*U)*(e2*x**2+e1*x)-b*(L-t*a*h*x**3)
    else:
        rhs=t**2*base+t*U*K-U**2+t*(t*V-U)*((pp[10]*t+F)*x**2+(pp[9]*t+G-A*h)*x)-b*(L-pp[11]*x**3)
    return rhs-cf(rhs,8)*V
def charts(tag):
    hh=chi-A*l-B*k+2*k*l
    Ps=sum(pp[i]*x**i for i in free)
    Rs=sum(rr[i]*x**j for i,j in enumerate(free))
    if tag=='alpha':
        hh=t*pp[11]
        ch=hh+A*l+B*k-2*k*l
        L3s=k*G+l*F+t*((C-A**2)*pp[11]+B*pp[10]+A*pp[9]-pp[7])
        L=L0+L1*x+L2*x**2+L3s*x**3+L4*x**4+G*x**5+F*x**6
        co=['be','F','G']+['p'+str(i) for i in idx]
    elif tag=='beta':
        ch=chi
        L=L0+L1*x+L2*x**2+(t*pp[3]+al*hh)*x**3+L4*x**4+t*(pp[5]*x**5+pp[6]*x**6)
        co=['chi','al','e2','e1','p3','p5','p6']
    else:
        ch=chi
        L=-W0*E+L1*x+L2*x**2+L3*x**3+L4*x**4+G*x**5+F*x**6
        co=['chi','al','be','e2','e1','F','G','L3']
    V=x**8+A*x**6+B*x**5+C*x**4+ch*x**3+D*x**2+J*x+E
    P0=Ps+pp[8]*(V-x**8)
    R0=Rs+rr[-1]*(V-x**8)
    rhs=make(V,L,hh,al,be,tag)
    bq=rhs-sum(cf(rhs,j)*x**j for j in [0,1,2,4])
    obs=[]
    T=W*V+L
    if tag=='alpha':
        P0=sum(pp[i]*x**i for i in range(12))
        obs=[cf(rhs-t**3*(P0-pp[8]*V),j) for j in (6,5,3)]
    elif tag=='beta':P0+=bq
    else:R0+=bq;P0+=t*bq
    Y0=V*T**2+T*P0+R0
    variables=names[:12]+['L4','t']+['p'+str(i) for i in free]+['r'+str(i) for i in free]+co
    if tag=='c':variables.remove('L0')
    assert len(variables)==31+len(obs)
    return Y0,obs,variables
def test(tag):
    Y0,obs,vs=charts(tag)
    cap={ss:(i+1)**2+3*i+2 for i,ss in enumerate(names)}
    cap['t']=0
    if tag=="alpha":
        cap['be']=1
        uu=cap['A']-2*cap['k'];vv=cap['B']-2*cap['l']
        cap['F']=-uu;cap['G']=-vv;cap['p11']=2*uu*vv
        assert not any(evalat(pp0,cap) for pp0 in obs)
    def col(c,i):
        return int(evalat(c.derivative(names.index(i)),cap))%p
    rows=obs+[cf(Y0,j) for j in range(31)]
    mat=MM([[col(u,i) for i in vs] for u in rows],p)
    assert int(mat.det())=={"alpha":48,"c":66,"beta":17}[tag]
    certify('B-'+tag,mat,vs.index('t'),len(obs))
for tag in ['alpha','c','beta']:test(tag)

print('All J44AE local algebra checks passed.')
