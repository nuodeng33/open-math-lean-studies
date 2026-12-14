"""MF-25 J44AA. Ordered-source real folds and simultaneous conormal guards."""
import sys
from flint import fmpq_mat as Mat, nmod_mat
from flint import fmpq as Q, fmpq_mpoly_ctx as CT
if not __debug__: raise RuntimeError('enable assertions')
tags=[3,*range(5,31)]
if '--cross' in sys.argv:
    import a_orientation as ao, tail_signs as old
def c(F,i):
    return ctx.from_dict({e[:-1]+(0,):v for e,v in F.to_dict().items() if e[-1]==i})
def cross(key,g,v):
    assert c(g,32)==1 and not c(g,31)
    if '--cross' not in sys.argv:return
    if key=='A':
        a=[ao.QQ(int(t.p),int(t.q)) for t in v]+[ao.QQ(0)]*4
        y=[Q(z.numerator,z.denominator) for z in ao.ordered(a)[0]]
    else:
        a=v+[Q(0)]*4
        y=old.b_output(a) if key=='B' else old.output(a,-1)
    assert len(y)==33 and all(c(g,i)(*v,Q(0))==y[i] for i in tags+[31,32])


ctx=CT.get(['s'+str(i) for i in range(27)]+['X'],ordering='lex')
vs=ctx.gens()
def vals(r):return r(*withs)
withs=[Q(i*i+2*i-3,37) for i in range(1,28)]+[Q(0)]
def J(xs):return Mat([[vals(r.derivative(i)) for i in range(27)] for r in xs])

def values(key,lst):
    X=vs[-1]
    def cut(u):return u
    if key=='A':
        A,B,chi,d,f,t6,t5,t3,al,be,o,gam,v8,v6,v5,v4,v3,v2,v1,v0,q,j,n4,n2,n1,r,s=lst
        D=X**8+A*X**6+B*X**5+chi*X**3
        T=X**12+d*X**10+f*X**9+cut(chi+A*f+B*d-2*A*B)*X**7+t6*X**6+t5*X**5+t3*X**3
        M=cut((T+cut(o*D))*(X**4+al*X**2+be*X)+gam*T)+v8*X**8+v6*X**6+v5*X**5+v4*X**4+v3*X**3+v2*X**2+v1*X+v0
        N=cut(q*T+j*D)+n4*X**4+n2*X**2+n1*X
        return cut(M**2-N**2+r*T+s*D),[D]
    v=lst
    A,B,c4,chi,c2,c1,c0,d,f=v[:9]
    D=X**8+A*X**6+B*X**5+c4*X**4+chi*X**3+c2*X**2+c1*X+c0
    M=X**12+d*X**10+f*X**9+cut(chi+A*f+B*d-2*A*B)*X**7
    M+=sum(k*X**i for k,i in zip(v[9:17],(8,6,5,4,3,2,1,0)))
    q,u4,u2,u1=v[17:21]
    U=cut(q*D)+u4*X**4+u2*X**2+u1*X
    V=v[22]*X**4+v[23]*X**2+v[24]*X+v[25]
    if key=='B':
        W=U+v[21]
        return cut(D*cut(M*M-W*W)+V*(M+W)+v[26]*D),[D]
    return cut(D*cut(M*M-U*U+v[21]*D+V)+v[26]*M),[D,M-cut(D*(X**4+(d-A)*X**2+(f-B)*X))]

from flint import fmpq_poly as P
def interp(ys):
    X=P([0,1])
    v=P([])
    for i,y in enumerate(ys):
        r=P([y])
        for j in range(len(ys)):
            if i!=j:r=r*(X-j)/(i-j)
        v+=r
    return v
def witness(key,nums):
    global withs
    Y,dirs=values(key,vs[:-1])
    k=25 if key=='C' else 26
    withs=[Q(i) for i in nums]+[Q(0)]
    ys=[c(Y,i) for i in tags]
    for i in (0,1):
        withs[k]=Q(i)
        cross(key,Y,withs[:-1])
    # The varied readout enters affinely; check that in the symbolic source.
    assert all(not r.derivative(k).derivative(k) for r in ys)
    withs[k]=0;B=J(ys)
    withs[k]=1;D=J(ys)-B
    assert D.rank()==3
    f=interp([(B+D*i).det() for i in range(4)])
    return B,D,f
def guardcheck(pr,pair,gram,X,V,L,top,yp,src):
    T,T1,Y27=top
    inv=lambda a:pow(int(a),-1,pr)
    v2=inv(2);j=(Y27*inv(3)-T*T1*inv(6))%pr
    m=[pair(X**i) for i in range(31)]
    assert m[3] and gram(V).det() and gram(L).det()
    def solve(H,r):
        Z=H.inv()*nmod_mat([[int(x)%pr] for x in r],pr)
        return [int(Z[k,0])for k in range(len(r))]
    def lin(W,r):
        return sum((w*int(z) for w,z in zip(W,r)),X*0)
    def proj(W,G):
        return G-lin(W,solve(gram(W),[pair(w,G)for w in W]))
    # A: recover square and half-difference in this same covector, even at B/C sources.
    assert m[8]
    Y=NP(yp,pr)
    M=X**16
    for i in [14,13,12,11,10,9,7]:
        M+=X**i*((int((Y-M*M)[16+i])*v2)%pr)
    M=proj(L,M)
    G0=M**2-Y
    q2=int(G0[24])
    assert q2
    R=X**12
    for i in reversed(range(1,11)):
        R+=X**i*((int((G0-q2*R*R)[12+i])*inv(2*q2))%pr)
    d,f,g=(int(R[i])for i in (10,9,7))
    al=(int(M[14])-d)%pr;be=(int(M[13])-f)%pr
    a0=(d-al)%pr;b0=(f-be)%pr
    M0=X**8+a0*X**6+b0*X**5+((g-al*b0-be*a0)%pr)*X**3
    delta=[(m[3]*pair(R*X**i)-m[i]*pair(R*X**3))%pr for i in (5,6)]
    print('joint A guards',m[8],q2,pair(M0),delta)
    assert pair(M0) and all(delta)
    if src is not None:
        assert M==src[0] and R==src[1]
    # Shared high flag guards. All finite-field interpolation is in ordinary powers.
    y5,y6,y8=[proj(V,X**i-X**3*(m[i]*inv(m[3])%pr))for i in (5,6,8)]
    def ip(vals):
        v=NP([],pr);g=NP([1],pr)
        for i,y in enumerate(vals):
            v+=g*((int(y)-int(v(i)))*inv(g(i))%pr)
            g*=X-i
        return v
    def copr(f,g):
        return f.gcd(g).degree()==0
    r=ip([pair((y6+t*y5)**2)for t in range(3)])
    e=ip([pair((y6+t*y5)**2*(X**2-t*X))for t in range(4)])
    assert int(r[0]) and r.degree()==2 and copr(r,e)
    ell=NP([2*m[5]-m[3]*T,5*m[3]],pr)
    rhs=NP([-2*(m[8]+j*m[3]),-2*m[6]+T1*m[3]],pr)
    assert copr(ell,rhs)
    G=gram(L)
    def ab(t):
        a=t
        b=int(rhs(t))*inv(ell(t))%pr
        d=(T-a)*v2%pr;f=(T1-b)*v2%pr
        chi=(j+(5*a*b-a*T1-b*T)*v2)%pr
        k,l=(d-a)%pr,(f-b)%pr
        u,v=(a-k)%pr,(b-l)%pr
        h=(chi-a*l-b*k+2*k*l)%pr
        T0=X**12+d*X**10+f*X**9+((j-a*b*v2)%pr)*X**7
        P0=proj(L,T0)
        P1=lin(L,solve(G,[0,0,0,1,0,-u,-v,2*u*v]))
        def UV(P):
            m3=pair(P*X**3);m7=pair(P*X**7)
            return ((pair(P*X**9)+2*u*m7-(u**3+v**2)*m3)%pr,
                    (pair(P*X**10)+2*v*m7+u*u*v*m3)%pr)
        a0,b0=UV(P0);a1,b1=UV(P1)
        H=pair(P0,P0)
        return [h*int(ell(t))%pr,H*int(ell(t))**2%pr,(a0*b1-a1*b0)*int(ell(t))**4%pr]
    assert all(int(ell(i))for i in range(12))
    h,H,disc=[ip(vs)for vs in zip(*(ab(i)for i in range(12)))]
    print("guards h,H,disc",h.degree(),H.degree(),disc.degree(),copr(h,H),copr(h,disc),copr(H,H.derivative()))
    assert h.degree()==2 and H.degree()==4 and disc.degree()<=9
    assert copr(h,H) and copr(h,disc) and copr(H,H.derivative())
    # Work with D and T scaled by ell; the fourth coefficient of S vanishes on r=0.
    def cm(t):
        D=(y8+t*y6)*int(ell(t))+y5*int(rhs(t))
        V0=V+[D]
        r=pair(D,D)
        S=ip([gram(V0,D+c).det()for c in range(5)])
        assert int(S[4])==(r*int(gram(V).det()))%pr
        S=NP([int(S[i])for i in range(4)],pr)
        K=ip([gram(V,D+c).det()for c in range(4)])
        def border(c):
            return nmod_mat([[pair(a*b,D+c)for a in L]+[pair(b)]for b in L]+[[pair(a)for a in L]+[0]],pr).det()
        B=ip([border(c)for c in range(8)])
        def res(F,G,n,m):
            rows=[[int((F*X**i)[k])for k in range(n+m)]for i in range(m)]+[[int((G*X**i)[k])for k in range(n+m)]for i in range(n)]
            return int(nmod_mat(rows,pr).det())
        U=y5*pair(D,y6)-y6*pair(D,y5)
        Bt=int(rhs(t));lt=int(ell(t))
        Tl=lt*X**12+((T-t)*lt*v2%pr)*X**10+((T1*lt-Bt)*v2%pr)*X**9+((lt*j-t*Bt*v2)%pr)*X**7
        Pc=proj(L,Tl)
        def end(k):
            F=Pc+k*U
            M=F*pair(D**3)-D*pair(D**2,F)
            z=D*M
            return pair(M**2,z-proj(V,z))
        pole=ip([end(i) for i in range(4)])
        mz=NP([pair(Pc**2),0,pair(U**2)],pr)
        return [r,pair(D**3),res(S,K,3,3),res(S,B,3,7),res(mz,pole,2,3)]
    r,cubic,sk,sb,pole=[ip(vs)for vs in zip(*(cm(i)for i in range(128)))]
    print('B pole guard',pole.degree(),copr(pole,r),copr(r,h))
    assert pole.degree()<=64 and copr(pole,r) and copr(r,h)
    print("guards r,c,sk,sb",r.degree(),cubic.degree(),sk.degree(),sb.degree(),*[copr(r,x)for x in (cubic,sk,sb)])
    assert r.degree()==4 and cubic.degree()<=6 and sk.degree()<=54 and sb.degree()<=126
    assert copr(r,cubic) and copr(r,sk) and copr(r,sb)
    return True

from flint import nmod_poly as NP
def chk(key,nums):
    B,D,g=witness(key,nums)
    _,pairs=g.factor()
    assert len(pairs)==1 and pairs[0][1]==1
    assert g.degree()==(3 if key=='A' else 2)
    if g.degree()==2:assert g[1]**2>4*g[2]*g[0]
    for pr in (65521,65539):
        red=NP([int(x)%pr for x in g],pr)
        if red.degree()!=g.degree():continue
        roots=sorted(int(x) for x,m in red.roots() if m==1)
        if roots:break
    else:raise ValueError
    s=roots[0]
    J0=nmod_mat([[int((B[i,j]+s*D[i,j]))%pr for j in range(27)]for i in range(27)],pr)
    l,n=J0.transpose().nullspace()
    v,n0=J0.nullspace()
    assert n==n0==1 and int(l[0,0])
    def pair(P,Q=1):
        R=P*Q
        return sum((int(l[i,0])*int(R[j]) for i,j in enumerate(tags)),0)%pr
    def gram(W,t=1):
        return nmod_mat([[pair(a*b,t) for a in W] for b in W],pr)
    X=NP([0,1],pr)
    p=[NP([int(a)%pr],pr) for a in nums]
    p[25 if key=='C' else 26]=NP([s],pr)
    A,B=p[:2]
    V=[X,X**2,X**4]
    L=[X**j for j in range(9) if j!=7]
    if key=='A':
        chi,d0,f,t6,t5,t3,al,be,o,gam=p[2:12]
        D0=X**8+A*X**6+B*X**5+chi*X**3
        T=X**12+d0*X**10+f*X**9+(chi+A*f+B*d0-2*A*B)*X**7+t6*X**6+t5*X**5+t3*X**3
        q,j,n4,n2,n1=p[20:25]
        P=T+(j*D0+n4*X**4+n2*X**2+n1*X)*pow(int(q[0]),-1,pr)
    else:
        c4,chi,c2,c1,c0,d0,f=p[2:9]
        D0=X**8+A*X**6+B*X**5+chi*X**3
        DD=D0+c4*X**4+c2*X**2+c1*X+c0
        M=X**12+d0*X**10+f*X**9+(chi+A*f+B*d0-2*A*B)*X**7
        M+=sum(k*X**i for k,i in zip(p[9:17],(8,6,5,4,3,2,1,0)))
        q,u4,u2,u1=p[17:21]
        U=q*DD+u4*X**4+u2*X**2+u1*X
        P=(M+U+p[21]) if key=='B' else DD
        N=(DD-c0) if key=='B' else (U*pow(int(q[0]),-1,pr)-c0)
    if key=='A':
        MM=(T+o*D0)*(X**4+al*X**2+be*X)+gam*T+sum(k*X**i for k,i in zip(p[12:20],(8,6,5,4,3,2,1,0)))
    if key=='B':
        ZZ=[X**0]+V+[DD]+[DD*Z for Z in V]+[DD**2]
        Dg=nmod_mat([[pair(a,b) for a in L] for b in ZZ],pr)
        assert Dg.rank()==8
    W=V+[D0]
    assert not any(pair(P,Z)for Z in W) and pair(P)==pair(P,P)==0
    if key!='A':
        assert not pair(P,N*N) and not any(pair(P,N*Z) for Z in V)
    print(key,'critical degree',g.degree(),'prime',pr,'root',s,'lambda3,5',int(l[0,0]),int(l[1,0]))
    Y,_=values(key,vs[:-1])
    a=[Q(int(k[0])) for k in p]+[Q(0)]
    F=sum(int(l[i,0])*c(Y,j) for i,j in enumerate(tags))
    Hess=nmod_mat([[int(F.derivative(i).derivative(j)(*a))%pr for j in range(27)]for i in range(27)],pr)
    fold=(v.transpose()*Hess*v)[0,0]
    assert int(fold) and int(Hess.det())
    print("Hessian rank,det,fold",Hess.rank(),Hess.det(),fold)
    guardcheck(pr,pair,gram,X,V,L,[int(c(Y,i)(*a))%pr for i in (30,29,27)],[int(c(Y,i)(*a))%pr for i in range(33)],(MM,P) if key=="A" else None)
for key in 'ABC':chk(key,[i*i%13-5 for i in range(1,28)])
print('PASS: three real folds, simultaneous guards; neither exposed contact nor coverage asserted.')
