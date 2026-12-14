"""J44AZ. Run with python-flint 0.9.0, Python 3, assertions enabled.
All arithmetic here is exact in F_101. Isolated witnesses are for generic
guards (not real solutions, not upper bounds on full real fibres).
--cross adds reverse AX and reduced potential probes.
"""
import sys
if not __debug__: raise RuntimeError("assertions must be on")
cross='--cross' in sys.argv

from flint import nmod_poly,nmod_mat,nmod
prime=101
def Q(t):return nmod(int(t),prime)
def pol(t):return nmod_poly(t,prime)
def mat(t):return nmod_mat(t,prime)
X=pol([0,1]);one=X**0;E=[X**4,X**2,X];L=[3]+list(range(5,31))
def comb(c,U):return sum([t*e for t,e in zip(c,U)],0*X)
def flag(a):
    A,B,chi,p,q,g,f,d=a[:8]
    H=X**8+A*X**6+B*X**5+chi*X**3
    T=X**12+p*X**10+q*X**9+(chi+A*q+B*p-2*A*B)*X**7+g*X**6+f*X**5+d*X**3
    return H,T
def info(a,key):
    H,T=flag(a); I=[H]+E
    if key=='A':
        P=T+comb(a[8:12],I);K=T+comb(a[12:16],I)
        e=X**4+a[16]*X**2+a[17]*X
        M=K*e+comb(a[18:22],I)+a[22]*P+a[23]
        N=a[24]*P
        Y=M*M-N*N+a[25]*T+a[26]*H
    elif key=='B':
        P=T+comb(a[8:12],I);Q0=P+a[12]
        D=H+comb(a[13:16],E)+a[16]
        N=comb(a[17:21],I)+a[21];K=P+N
        U=comb(a[22:25],E)+a[25]
        Y=Q0*(K*D+U)+a[26]*D
    else:
        D=H+comb(a[8:11],E)+a[11]
        M=T+comb(a[12:16],I)+a[16]
        N=comb(a[17:21],I)
        Y=D*(M*M-N*N+a[21]*H+comb(a[22:25],E)+a[25])+a[26]*M
    return locals()
def shift(a,i,t):
    b=a.copy();b[i]+=t;return b
def jac(a,key):
    rr=[]
    for i in range(len(a)):
        def f(t):return info(shift(a,i,t),key)['Y']
        d=(8*(f(1)-f(-1))-f(2)+f(-2))/12
        rr.append([d[j] for j in L])
    return mat(rr)
def normal(a,key):
    J=jac(a,key)
    K,n=J.nullspace()
    if n!=1 or not K[0,0]:return None
    c=[K[j,0]/K[0,0] for j in range(27)]
    return lambda P:sum([z*P[k] for z,k in zip(c,L)],Q(0))
def G(l,W):
    return mat([[l(x*y) for y in W] for x in W])
def bord(A,U):
    return mat([row+[x] for row,x in zip(A.tolist(),U)]+[U+[Q(0)]])
def hes(a,key,l):
    n=len(a);M=[[0]*n for _ in range(n)]
    def h(i,j=None):
        def f(t):
            aa=shift(a,i,t)
            if j is not None:aa=shift(aa,j,t)
            return l(info(aa,key)['Y'])
        return (-490*f(0)+270*(f(1)+f(-1))-27*(f(2)+f(-2))+2*(f(3)+f(-3)))/180
    for i in range(n):
        M[i][i]=h(i)
        for j in range(i):M[j][i]=M[i][j]=(h(i,j)-M[i][i]-M[j][j])/2
    return mat(M)

V8=[one,X,X**2,X**3,X**4,X**5,X**6,X**8]
def proj(x,l,W):
    g=G(l,W)
    cc=(g.inv()*mat([[l(t*x)] for t in W])).tolist()
    return x-comb([r[0] for r in cc],W)

def AQ(a,l):
    d=info(a,'A')
    e,P,K,H,M=[d[k] for k in ('e','P','K','H','M')]
    A,B,c,p,q=a[:5];i=a[12]-a[8]
    b=X**4+(p-A)*X**2+(q-B)*X
    G8=G(l,V8);W=proj(P*b,l,V8);Z=proj(P,l,V8)
    r0=proj(P*X**2,l,V8);r1=proj(H*X**2,l,V8)
    s0=proj(P*X,l,V8);s1=proj(H*X,l,V8)
    U=[Z,r0+i*r1,s0+i*s1]
    g=G(l,U)
    assert proj(W,l,U)==M
    def ip(v):
        out=0*X
        for j,t in enumerate(v):
            w=pol([1])
            for k in range(len(v)):
                if k!=j:w=w*(X-k)/(Q(j)-k)
            out+=t*w
        return out
    def u(t):return [Z,r0+t*r1,s0+t*s1]
    n=ip([G(l,u(t)+[W]).det() for t in range(5)])
    m=ip([G(l,u(t)).det() for t in range(5)])
    T=n.derivative()*m-n*m.derivative()
    assert not T(i)
    return g.det(),T.derivative()(i),m,n,T

def ac(a,l):
    d=info(a,'A');P,I,H=[d[k] for k in ['P','I','H']]
    A,B,chi,p,q=a[:5];U=q-2*B;V=p-2*A
    x=V-l(X**5);y=l(X**6)-U;z=-l(X**6)*x-l(X**5)*y
    j=x*X**6+y*X**5+z*X**3
    if not x*y:return [0]
    beta=l(P*X**3)-(l(P*X**5)-V*l(P*X**3))/(-x)
    assert not l(j) and not l(P*j)
    QP=G(l,I).inv()*mat([[l(t*j)] for t in I])
    j0=j-comb([r[0] for r in QP.tolist()],I)
    di=a[12]-a[8]
    tran=-di*l(j0*j0)+4*beta*x*y
    hp=chi-a[16]*B-a[17]*A+2*a[16]*a[17]
    return [x,y,di,beta,tran,hp]

def gram_orbits(l):
    arr=[]
    for J in ([5,6,8],[5,6,7,8,9,10,12]):
        Z=[X**i-l(X**i)*X**3 for i in J]
        arr.append(G(l,E+Z).det())
    return arr

def reflect(a,j):
    t=a[-1]
    A,B,c=a[:3]
    tau=0
    if j==4:
        tau=c;a=a.copy();a[2]=A*B/2+t*tau
    H,T=flag(a);I=[H]+E
    D=H+comb(a[8:11],E)+a[11]
    M=T+comb(a[12:16],I)+a[16]
    e=X**j if j<4 else X**4+(A*X**2+B*X)/2
    U=[D,X**4,X**(3-j)] if j<4 else [D,X**2,X]
    w=comb(a[17:20],U)
    Y=D*(M*M-2*e*w-t*w*w+tau*X**3+a[20]*D+comb(a[21:24],E)+a[24])+a[25]*M
    return locals()
def rj(a,j):
    rows=[]
    for k in range(len(a)):
        def f(t):return reflect(shift(a,k,t),j)['Y']
        d=(45*(f(1)-f(-1))-9*(f(2)-f(-2))+(f(3)-f(-3)))/60
        rows.append([d[i] for i in L])
    return mat(rows)
def rtest(a,j):
    full=rj(a,j);J=mat(full.tolist()[:-1]); G0,n=J.nullspace()
    if n!=1 or not G0[0,0]:return None
    c=[G0[k,0]/G0[0,0] for k in range(27)]
    l=lambda z:sum([t*z[k] for k,t in zip(L,c)],Q(0))
    z=reflect(a,j)
    H,T,D,M,e,I,U=[z[k] for k in ['H','T','D','M','e','I','U']]
    P,Q0=a[:2]
    W=[X**10+Q0*X**7,X**9+P*X**7,H,X**6,X**5,X**3]+E+[one]
    lD=lambda z:l(D*z)
    Jm=bord(G(lD,W),[l(Z) for Z in W]).det()
    vv=[X**i for i in range(7)] if j<4 else [X**i for i in [0,1,2,4]]+[X**6+Q0*X**3/2,X**5+P*X**3/2]
    C=[lD(Z) for Z in E+[one,D]+[e*uu for uu in U]+([X**3] if j==4 else [])]
    assert not any(C)
    Lf=[D*Z for Z in E+[one,D]+[e*uu for uu in U]+([X**3] if j==4 else [])]
    def grad(v):
        de=(v[6]*X**2+v[5]*X)/2 if j==4 else 0*X
        h=v*e+D*de
        return [l(v*Z) for Z in E+[one,2*D]]+[l(h*Z)+(l(D*e*v) if j0==0 else 0) for j0,Z in enumerate(U)]+([l(v*X**3)] if j==4 else [])
    mk=mat([grad(t) for t in vv])
    dm=mk.rank()
    dg=mat([[f[k] for f in Lf] for k in L[1:]]).rank()
    mg=G(lD,I)
    assert mg.rank()<=3 and not l(e**2)
    if cross:
        assert mtest(dict(z,key='reflection'),l)==Jm
        assert all(not l(D*e*u) for u in I)
        assert all(not l(D*u) for u in E+[one,D])
        assert all(not l((e**2-(D if j==4 else 0))*u) for u in [D])
        psi=mat([[l(t*v) for v in vv] for t in E+[one,D]])
        ker,dker=psi.nullspace()
        for col in range(dker):
            dD=comb([ker[row,col] for row in range(len(vv))],vv)
            assert not l(dD*e**2)
    Jv=mat([full.tolist()[-1]])*mat([[r] for r in c])
    return [full.det(),Jm,dm,dg,mg.rank(),Jv[0,0],G(l,E).det()]+gram_orbits(l)

def recover_ax(d):
    # Back to AX (1), modulo E, with the designated zero constant inputs.
    H,T,Y,key,a=[d[k] for k in ('H','T','Y','key','a')]
    def aff(x):return x-x[0]
    def v(x):
        assert x==x[12]*T+x[8]*H+x[4]*X**4+x[2]*X**2+x[1]*X+x[0]
    def check12(x):
        v(x)
        assert x[12]==1 and not x[0]
    if key=='A':
        M,P,K,e=[d[k] for k in ('M','P','K','e')]
        G0=M-a[24]*P-a[23]
        v(G0-K*e);check12(K);assert not G0[0]
        f=G0*(G0+2*(a[24]*P+a[23]))
    if key=='B':
        K,D,U,Q0=[d[k] for k in ('K','D','U','Q0')]
        check12(aff(K));check12(aff(Q0))
        V=aff(K*D+U-aff(K)*aff(D));v(V)
        f=Q0*(aff(K)*aff(D)+V)
    if key=='C':
        M,N,D=[d[k] for k in ('M','N','D')]
        K,P=aff(M+N),aff(M-N)
        check12(K);check12(P)
        V=aff(M*M-N*N+a[21]*H+comb(a[22:25],E)+a[25]-K*P)
        v(V);f=D*(K*P+V)
    v(Y-f)
    assert (Y[32],Y[31])==(1,0)
def mtest(d,l):
    H,D,M=[d[t] for t in ('H','D','M')]
    a=d['a'];A,B=a[:2]
    U=[X**10+B*X**7,X**9+A*X**7,H,X**6,X**5,X**3]+E+[one]
    R=bord(G(lambda z:l(D*z),U),[l(t) for t in U])
    assert R.det()
    if cross:
        base=X**12+(a[2]-2*A*B)*X**7
        w=R.inv()*mat([[-l(base*D*t)] for t in U]+[[-l(base)]])
        assert M==base+comb([w[i,0] for i in range(10)],U)
        assert 2*w[10,0]==d.get("beta",a[26] if d["key"]=="C" else a[25])
    return R.det()
def finite(a,key):
    d=info(a,key)
    H,T,I,Y=[d[k] for k in ('H','T','I','Y')]
    A,B,chi,p,q=a[:5]
    h=chi-A*(q-B)-B*(p-A)+2*(p-A)*(q-B)
    l=normal(a,key)
    assert l and not l(H) and not l(T)
    J=jac(a,key)
    U=mat([r[1:] for r in J.tolist()])
    ker,n=U.transpose().nullspace()
    assert n==1
    V=mat([[ker[i,0]] for i in range(27)])
    assert not any((V.transpose()*J).tolist()[0])
    Hess=hes(a,key,l);HH=Hess.det()
    fold=(V.transpose()*Hess*V)[0,0]
    leg=-U.transpose()*Hess.inv()*U
    base=[h,G(l,E).det()]+gram_orbits(l)+[HH,fold,leg.det()]
    assert all(base)
    if cross:
        cof=mat([[(-1)**i*mat(U.tolist()[:i]+U.tolist()[i+1:]).det()] for i in range(27)])
        assert (cof.transpose()*Hess*cof)[0,0]==HH*leg.det()
        recover_ax(d)
    if key!='C':
        P=d["P"]
        assert all(not l(P*e) for e in I+[P,one])
        dd=G(l,I).det()
        J3=[X**6,X**5,X**3]
        JH=mat([[l(t) for t in J3],[l(P*t) for t in J3],[q-2*B,p-2*A,1]]).det()
    if key=='A':
        assert not JH
        root,tg,den,num,crit=AQ(a,l)
        assert num(a[12]-a[8])==den(a[12]-a[8])*l(Y)
        assert L[0]==3 and crit.degree()==6
        guard=[dd,a[24],G(l,V8).det(),root,tg]+ac(a,l)
    if key=='B':
        P,D,F,N=[d[t] for t in ('P','D','Q0','N')]
        gt=G(lambda r:l(F*r),E)
        assert all(not l(F*D*x) for x in I+[one])
        assert l(Y)==l(P**2*D)
        guard=[dd,JH,gt.det(),l(D**2)]
        if cross:
            assert proj(H,lambda r:l(F*r),E)==D-D[0]
            # Shifted multipliers of the unreduced Lagrangian
            tau=a[16];u=d["U"];n0=N[0];ni=N-n0
            nn=n0+tau*N[8]
            uu=u+tau*(ni-N[8]*(D-tau)+n0)
            assert F*((P+N)*D+u)==F*(P*(D-tau)+(D-tau)*ni+tau*P+nn*(D-tau)+uu)
    if key=='C':
        M,D,N=[d[t] for t in ('M','D','N')]
        gt=G(lambda r:l(D*r),E)
        assert all(not l(D*t) for t in E+[one,H,M])
        assert all(not l(D*N*t) for t in I)
        assert not l(M)
        assert l(M**2)==l(N**2)
        assert l(Y)==l(D*M*M)
        guard=[a[17],l((D-D[0])**3),gt.det(),l(N**2),mtest(d,l)]
        if cross:
            assert proj(H,lambda r:l(D*r),E)*a[17]==N
    assert all(guard)
    print(key,'h,E,Q8,Q12,Hess,fold,Leg',base,'guard',guard)
    return l

FOLD=[[8,10,4,13,16,5,3,3,1,13,18,10,2,8,17,18,12,9,6,4,9,7,1,9,9,7,20],[3,11,20,5,10,4,17,17,1,3,8,20,9,20,1,2,1,16,5,7,12,8,12,10,13,20,20],[2,6,14,16,3,17,17,10,18,10,7,14,11,6,7,1,16,14,9,11,14,14,11,20,7,9,36]]
REFL=[[94,9,10,6,98,99,99,100,93,4,100,4,2,2,94,99,98,0,1,99,1,10,10,6,95,96,0],[7,99,96,91,10,93,94,9,0,91,93,99,97,2,2,8,4,9,94,10,94,8,8,10,10,1,0],[96,94,5,6,97,99,4,9,97,5,100,6,99,94,94,93,99,99,94,91,96,3,94,6,8,93,0]]
for name,c in zip("ABC",FOLD):
    finite(list(map(Q,c)),name)
for j,c in zip((1,2,4),REFL):
    out=rtest(list(map(Q,c)),j)
    assert out[0] and out[1] and out[5] and out[6] and out[8]
    assert out[2:5]==([7,8,3] if j<4 else [6,9,2])
    print("reflection",j,"full,M,gd,gl,spec,side,E,Q8,Q12",out)
print('cross' if cross else 'basic','ok')
