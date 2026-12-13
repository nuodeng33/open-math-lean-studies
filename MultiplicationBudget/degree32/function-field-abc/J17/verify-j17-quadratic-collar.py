from flint import fmpz_poly as P,fmpq as Q,fmpz as Z,fmpz_mat as Mat
from flint import arb_mat, ctx
ctx.prec=240
from math import comb
from pathlib import Path
from flint import fmpq_poly as RP, fmpq_mpoly_ctx as CT
import sys
if not __debug__:raise RuntimeError('enable assertions')
W=Z(10)**24
TAGS=[3]+list(range(5,31))
def conv(F,G):
    A=[0*F[0] for _ in range(len(F)+len(G)-1)]
    for i,x in enumerate(F):
        if x:
            for j,y in enumerate(G):
                if y:A[i+j]+=x*y
    return A
def scale(x,A):
    return [x*y for y in A]
def add(A,k,B):
    for i,x in enumerate(B):A[k+i]+=x
def gate(V,jac=False):
    # C has denominator W; M,U have W^2. Return W^5*Y, W^4*F'.
    A,B,c4,chi,c2,c1,c0,d,f=V[:9]
    C=[c0,c1,c2,chi,c4,B,A,A*0,A*0+W]
    M=[p*W for p in V[9:17][::-1]]
    M=M[:7]+[chi*W+A*f+B*d-2*A*B,M[7],f*W,d*W,d*0,d*0+W**2]
    q,u4,u2,u1,a,v4,v2,v1,v0,beta=V[17:]
    U=scale(q,C)
    U[4]+=W*u4;U[2]+=W*u2;U[1]+=W*u1
    G=conv(M,M);add(G,0,scale(-1,conv(U,U)))
    add(G,0,scale(a*W**2,C))
    add(G,0,scale(W**3,[v0,v1,v2,0*v2,v4]))
    Y=conv(C,G);add(Y,0,scale(beta*W**2,M))
    Y0=[Y[i] for i in TAGS]
    if not jac:return Y0
    CM=scale(2,conv(C,M));CM[0]+=beta*W**2
    CU=scale(-2,conv(C,U))
    HC=G[:]
    add(HC,0,scale(a*W**2,C));add(HC,0,scale(q,CU))
    HM=scale(W,CM);HU=scale(W,CU)
    def at(A,i):
        return A[i] if i>=0 and i<len(A) else 0*A[0]
    def col(F,k):
        return [at(F,i-k) for i in TAGS]
    J=[col(HC,i) for i in (6,5,4,3,2,1,0)]
    J+=[col(HM,i) for i in (10,9,8,6,5,4,3,2,1,0)]
    for j,t in ((0,f-2*B),(1,d-2*A),(3,W),(7,B),(8,A)):
        add(J[j],0,scale(t,col(CM,7)))
    J+=[col(conv(C,CU),0)]+[col(HU,i) for i in (4,2,1)]
    J+=[col(scale(W**2,conv(C,C)),0)]+[col(scale(W**3,C),i) for i in (4,2,1,0)]
    J+=[col(scale(W**2,M),0)]
    return Y0,J
def target_curve(a,b,path):
    t=P([a,b])
    if path==-1:u,v=t,t-b
    elif path==1:u,v=2*t,P([b])
    elif path==2:u,v=t+b,t
    else:raise ValueError
    d=Z(32*b)
    Y=[(i-31)*comb(32,i)*(-u)**(32-i)*d**i+32*comb(30,i)*v*(-u)**(30-i)*d**(i+1) for i in TAGS]
    return d**32,Y
def matrix(J,k):
    return Mat([[p[k] for p in row] for row in J]).transpose()
def rmat(p):
    return Mat([[k] for k in p])
def fv(v,k):
    return [p[k] for p in v]
def bound(M):
    return max(sum(map(abs,r)) for r in M.tolist())
def maxc(Ps):
    return [max(map(abs,fv(Ps,k))) for k in range(1+max(p.degree() for p in Ps))]
def evalp(Ps,h):
    z=Q(0)
    for x in reversed(Ps):z=z*h+x
    return z
def mags(P):
    return list(map(abs,P.coeffs()))
def inv0(M):
    R=arb_mat(M).inv()*W**5
    return Mat([[z.mid().floor().unique_fmpz() for z in row] for row in R.tolist()])

def fillseed(seed,Y,D):
    # Eleven decimal seed coordinates only. Rebuild a proposal with no real-root assumptions.
    A,B,c4,c2,c1,c0,q,u4,u2,u1,beta=[Q(t,10**11) for t in seed]
    y=RP([0]*32+[1])
    for i,t in zip(TAGS,Y):y[i]=Q(t[0],D)
    d=(y[30]-A)/2;f=(y[29]-B)/2
    chi=(y[27]+4*A*B-4*A*f-4*B*d-2*d*f)/3
    C=RP([c0,c1,c2,chi,c4,B,A,0,1])
    U=q*C+RP([0,u1,u2,0,u4])
    M=RP([0]*12+[1])
    X=RP([0,1])
    for i in range(10,-1,-1):
        M[i]=(y-C*(M*M-U*U))[20+i]/2
    assert M[10]==d and M[9]==f and M[7]==chi+A*f+B*d-2*A*B
    res=y-C*(M*M-U*U)-beta*M
    sol=[A,B,c4,chi,c2,c1,c0]+[M[i] for i in (10,9,8,6,5,4,3,2,1,0)]+[q,u4,u2,u1]
    for i,V in ((16,C*C),(12,C*X**4),(10,C*X**2),(9,C*X),(8,C)):
        sol.append(res[i])
        res-=res[i]*V
    return [P([v.p*W//v.q]) for v in sol+[beta]]
def universal():
    C=CT.get(['v'+str(i) for i in range(27)],ordering='lex')
    F,J=gate([t*W for t in C.gens()],True)
    F=[f//(W**5) for f in F]
    assert all(J[j][i]==f.derivative(j)*W**4 for i,f in enumerate(F) for j in range(27))
    assert max(sum(m) for f in F for m in f.monoms())==5
    assert max(sum(abs(c)*sum(m)*(sum(m)-1) for m,c in f.to_dict().items()) for f in F)==2136
    assert sum(len(f) for f in F)==1212
    # Unshifted guard and low coordinate.
    A,B,_,chi,_,_,_,d,f=C.gens()[:9]
    assert chi+2*d*f-3*A*f-3*B*d+4*A*B==chi-A*(f-B)-B*(d-A)+2*(d-A)*(f-B)
    # Verify each normalized target curve identically and under recentering t=a/b+x.
    R=CT.get(['X','t'],ordering='lex')
    X,t=R.gens()
    for path,(u,v) in [(-1,(t,t-1)),(2,(t+1,t)),(1,(2*t,R.constant(1)))]:
        L=X-u/32
        F=L**32+u*L**31+v*L**30
        d,yy=target_curve(0,1,path)
        for i,p in zip(TAGS,yy):
            old=P([])
            for (k,l),c in F.to_dict().items():
                if k==i:
                    assert (d*c).q==1
                    old[int(l)]=(d*c).p
            assert old==p
    assert Q(16,15)**30<7
    print('C: 1212 monomials, 27 symbolic columns, Hessian coefficient 2136, translation <7')
def cross(V,F,J):
    v=[Q(z[0],W) for z in V]
    def val(u):
        y=old.output(u+[Q(0)]*4,-1)
        return [y[i] for i in TAGS]
    assert val(v)==[Q(z[0],W**5) for z in F]
    for i in range(27):
        ans=[Q(0)]*27
        for k,wt in ((1,45),(2,-9),(3,1)):
            p=v[:];q=v[:]
            p[i]+=k;q[i]-=k
            ans=[a+wt*(x-y) for a,x,y in zip(ans,val(p),val(q))]
        assert ans==[Q(60*z[0],W**4) for z in J[i]]
def taylor(path,a,b,seed,h,n=12):
    D,Y=target_curve(a,b,path)
    V=fillseed(seed,Y,D)
    for _ in range(2):
        F,J=gate(V,True)
        E=rmat(fv(F,0))*D-rmat(fv(Y,0))*W**5
        H=inv0(matrix(J,0))*E
        for i in range(27):V[i][0]-=H[i,0]//(D*W**5)
    J0=matrix(gate(V,True)[1],0)
    N0=inv0(J0)
    for k in range(1,n+1):
        F=gate(V)
        E=rmat(fv(Y,k))*W**5-rmat(fv(F,k))*D
        H=N0*E
        for i in range(27):V[i][k]=H[i,0]//(W**5*D)
    F,J=gate(V,True)
    if '--cross' in sys.argv:cross(V,F,J)
    R=[x*D-y*W**5 for x,y in zip(F,Y)]
    Jall=[matrix(J,k) for k in range(1+max(p.degree() for row in J for p in row))]
    T=Mat([[int(i==j) for j in range(27)] for i in range(27)])*W**5
    Bm=[N0];diff=[bound(N0*J0-T)]
    for k in range(1,n+1):
        G=sum((Bm[i]*Jall[k-i] for i in range(k)),Mat(27,27))
        Bk=Mat([[-x//(W**5) for x in u] for u in (G*N0).tolist()])
        Bm.append(Bk)
        diff.append(bound(G+Bk*J0))
    nB=[bound(m) for m in Bm]
    nJ=[bound(m) for m in Jall]
    nR=maxc(R);nV=maxc(V)
    A,B,c4,chi,c2,c1,c0,d,f=V[:9]
    hguard=chi*W+2*d*f-3*A*f-3*B*d+4*A*B
    hs=[(mags(hguard),W**2),(mags(V[17]),W)]
    Bnorm=evalp(nB,h)/W
    X=evalp(nV,h)/W+Q(1,10**6)
    er=Bnorm*(evalp(nR,h)/(W**5*D)+Q(1,10**18))
    gain=evalp(diff,h)/W**5
    # Bounds for the preconditioned linear tail after order n.
    tail=sum(evalp(nJ[n+1-i:],h)*u for i,u in enumerate(nB))*h**(n+1)/W**5
    H=Bnorm*2136*max(1,X)**3
    r=3*er+Q(1,10**19)
    keep=min((2*c[0]-evalp(c,h))/den for c,den in hs)
    assert keep>(1+24*X)*r and r<Q(1,10**6)
    assert gain+tail+r*H<Q(1,2),(path,a,h)
    return gain+tail+r*H,r,keep-(1+24*X)*r

def run(data):
    universal()
    b=65536
    boxes={-1:[],1:[],2:[]}
    for row in data.splitlines():
        path,a,n,*seed=map(int,row.split())
        assert path in boxes and n>0 and len(seed)==11
        boxes[path].append((a,n,seed))
    for path in (-1,2,1):
        stop=0;results=[]
        for a,n,seed in boxes[path]:
            assert stop==a and a+n<=b
            results.append(taylor(path,a,b,seed,Q(n,b)))
            stop=a+n
        assert stop==b
        full=max(t[0] for t in results)
        rad=max(t[1] for t in results)
        guard=min(t[2] for t in results)
        print('path',path,'closed boxes',len(results),'max gain*1e7 <',int(full*10**7)+1,
              'max radius*1e12 <',int(rad*10**12)+1,'guard*1e9 >=',int(guard*10**9),flush=True)
    if '--cross' in sys.argv:print('all raw C outputs and',sum(map(len,boxes.values()))*27,'original derivative columns match')
if '--cross' in sys.argv: import tail_signs as old
run(Path(__file__).with_name('curve-seeds.txt').read_text(encoding='ascii'))
