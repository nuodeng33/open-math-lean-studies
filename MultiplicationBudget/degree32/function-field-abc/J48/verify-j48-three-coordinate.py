"""J48. Weighted angular regularity in (S6,S5,R8). Offline rational verification.
--cross also compares the full upstream Jacobian symbolically.
--geometry-only is not a proof of inverse existence.
"""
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
def gate(V,jac=False,major=False):
    # C has denominator W; M,U have W^2. Return W^5*Y, W^4*F'.
    A,B,c4,chi,c2,c1,c0,d,f=V[:9]
    C=[c0,c1,c2,chi,c4,B,A,A*0,A*0+W]
    M=[p*W for p in V[9:17][::-1]]
    M=M[:7]+[chi*W+A*f+B*d+(2 if major else -2)*A*B,M[7],f*W,d*W,d*0,d*0+W**2]
    q,u4,u2,u1,a,v4,v2,v1,v0,beta=V[17:]
    U=scale(q,C)
    U[4]+=W*u4;U[2]+=W*u2;U[1]+=W*u1
    G=conv(M,M);add(G,0,scale(1 if major else -1,conv(U,U)))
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
def matrix(J,k):
    return Mat([[p[k] for p in row] for row in J]).transpose()
def rmat(p):
    return Mat([[k] for k in p])
def fv(v,k):
    return [p[k] for p in v]
def bound(M):
    return max(sum(map(abs,r)) for r in M.tolist())
def evalp(Ps,h):
    z=Q(0)
    for x in reversed(Ps):z=z*h+x
    return z
def inv0(M):
    R=arb_mat(M).inv()*W**5
    return Mat([[z.mid().floor().unique_fmpz() for z in row] for row in R.tolist()])

def fillseed(seed,Y,D):
    # Eleven decimal seed coordinates only. Rebuild a proposal with no real-root assumptions.
    A,B,c4,c2,c1,c0,q,u4,u2,u1,beta=[Q(t,10**9) for t in seed]
    y=RP([0]*32+[1])
    for i,t in zip(TAGS,Y):y[i]=Q(t[0,0],D)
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
    return [R2.constant(v.p*W//v.q) for v in sol+[beta]]

from flint import fmpz_mpoly_ctx
R2=fmpz_mpoly_ctx.get(['u','v'],ordering='lex')
def triangle(a,b,d,sg,tau):
    hu,hv=R2.gens()
    x=sg*(a+d*hu);y=b+d*hv
    nums={22:2*d*x,21:2*d*y,12:x*x,11:2*x*y,10:y*y,8:tau*d*(d-sg*x-y)}
    return Z(d*d),[nums.get(i,0*x) for i in TAGS]
def ids(k):return [(i,k-i) for i in range(k+1)]
def norms(Ps,n):
    a=[Z(0)]*(n+1)
    for p in Ps:
        for (i,j),x in p.to_dict().items():
            c=abs(x)//comb(i+j,i)+1
            if c>a[i+j]:a[i+j]=c
    return a
def normsJ(J,n):
    arr=[{} for _ in range(27)]
    for col in J:
        for i,p in enumerate(col):
            if p:
                vals=arr[i]
                for (j,k),x in p.to_dict().items():
                   vals[(j,k)]=vals.get((j,k),0)+abs(x)
    a=[Z(0)]*(n+1)
    for v in arr:
        for (i,j),x in v.items():
            c=x//comb(i+j,i)+1
            if c>a[i+j]:a[i+j]=c
    return a
def jet(sg,tau,a,b,d,seed,n=10,m=6):
    D,Y=triangle(a,b,d,sg,tau)
    V=fillseed(seed,Y,D)
    zero=(0,0)
    W5=W**5
    for _ in range(2):
        F,J=gate(V,True)
        E=rmat(fv(F,zero))*D-rmat(fv(Y,zero))*W5
        T=inv0(matrix(J,zero))*E
        for i in range(27):V[i][zero]-=T[i,0]//(D*W5)
    J0=matrix(gate(V,True)[1],zero)
    N0=inv0(J0)
    for k in range(1,n+1):
        F=gate(V)
        for l in ids(k):
            E=rmat(fv(Y,l))*W5-rmat(fv(F,l))*D
            T=N0*E
            for i in range(27):V[i][l]=T[i,0]//(W5*D)
    F,J=gate(V,True)
    R=[x*D-y*W5 for x,y in zip(F,Y)]
    E=Mat([[int(i==j) for j in range(27)] for i in range(27)])*W5
    B={zero:N0};loss=[bound(N0*J0-E)];nB=[bound(N0)]
    JJ={ij:matrix(J,ij) for k in range(m+1) for ij in ids(k)}
    for k in range(1,m+1):
        ln=0;bn=0
        for i,j in ids(k):
            G=sum((B[u,v]*JJ[i-u,j-v] for u in range(i+1) for v in range(j+1) if u+v<k),Mat(27,27))
            H=Mat([[-x//W5 for x in row] for row in (G*N0).tolist()])
            B[i,j]=H
            ln=max(ln,1+bound(G+H*J0)//comb(k,i));bn=max(bn,1+bound(H)//comb(k,i))
        loss.append(ln);nB.append(bn)
    nJ=normsJ(J,4*n);nR=norms(R,5*n);nV=norms(V,n)
    nU=[norms([p],n) for p in V]
    A,B,c4,chi,c2,c1,c0,d0,f=V[:9]
    hp=chi*W+2*d0*f-3*A*f-3*B*d0+4*A*B
    hs=[(norms([u],2*n),abs(u[0,0]),den) for u,den in [(hp,W**2),(V[17],W),(V[1],W)]]
    def check(h):
        bnd=evalp(nB,h)/W
        X=evalp(nV,h)/W+Q(1,10**4)
        er=bnd*(evalp(nR,h)/(W5*D)+Q(1,10**18))
        gain=evalp(loss,h)/W5
        tail=sum(evalp(nJ[m+1-i:],h)*u for i,u in enumerate(nB))*h**(m+1)/W5
        upper=[P([int(evalp(z,h))+1+W//10000,W]) for z in nU]
        L=bnd*max(2*p[2] for p in gate(upper,major=True))/W**5
        keep=min((c0-evalp(c[1:],h)*h)/den for c,c0,den in hs)
        r=3*er
        g=gain+tail+r*L
        return g,r,keep-(1+24*X)*r
    return check

def gaps(cells,D):
    # Work in (u=positive x+y,w=positive x-y); boxes become axis-parallel.
    box=[(a+b-h,a+b+h,a-b-h,a-b+h) for a,b,h,*_ in cells]
    cuts=sorted({0,D}|{t for b in box for t in b[:2] if 0<t<D})
    for l,r in zip(cuts,cuts[1:]):
        use=sorted((z,w) for L,H,z,w in box if L<=l and H>=r)
        high=-r
        for z,w in use+[(r,r)]:
            if z>high and high<r:yield l,r,high,min(z,r)
            high=max(high,w)

def universal():
    C=CT.get(['v'+str(i) for i in range(27)],ordering='lex')
    U=list(C.gens())
    F,J=gate([t*W for t in U],True)
    F=[f//W**5 for f in F]
    H=gate([t*W for t in U],major=True)
    H=[h//W**5 for h in H]
    assert all(J[j][i]==f.derivative(j)*W**4 for i,f in enumerate(F) for j in range(27))
    assert max(sum(m) for f in F for m in f.monoms())==5
    assert sum(len(f) for f in F)==1212
    weights=[2,3,4,5,6,7,8,2,3,4,6,7,8,9,10,11,12,4,8,10,11,16,20,22,23,24,20]
    for f,h,i in zip(F,H,TAGS):
        h0=h.to_dict()
        assert all(v>=0 for v in h0.values())
        for m,c in f.to_dict().items():
            assert h0[m]>=abs(c) and sum(a*b for a,b in zip(m,weights))==32-i
    A,B,c4,chi,c2,c1,c0,d,f=U[:9]
    assert chi+2*d*f-3*A*f-3*B*d+4*A*B==chi-A*(f-B)-B*(d-A)+2*(d-A)*(f-B)
    # Direct gate readout, cleared by hp.
    Cx=CT.get(['v'+str(i) for i in range(27)]+['X'],ordering='lex')
    s=list(Cx.gens());X=s.pop()
    A,B,c4,chi,c2,c1,c0,d,f=s[:9]
    C=X**8+A*X**6+B*X**5+c4*X**4+chi*X**3+c2*X**2+c1*X+c0
    M=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7
    M+=sum(u*X**i for u,i in zip(s[9:17],(8,6,5,4,3,2,1,0)))
    E={0,1,2,4}
    a=A*B/4-chi/2
    g=(X**4+(A/2+1)*X**2+(B/2+a)*X)*(X**4+(A/2-1)*X**2+(B/2-a)*X)
    assert {m[-1] for m in (g-C).monoms()}<=E
    k=d-A;l=f-B
    L=X**4+k*X**2+l*X+s[9]-c4-A*k
    T=M-C*L
    assert {m[-1] for m in T.monoms()}<=set(range(7))
    def coef(f,i):return Cx.from_dict({m[:-1]+(0,):c for m,c in f.to_dict().items() if m[-1]==i})
    u,v,w=[coef(T,i) for i in (6,5,3)]
    hp=chi-A*l-B*k+2*k*l
    p4=l*u+k*v-w
    p2=hp*u-(k-A)*p4;p1=hp*v-(l-B)*p4
    g=(hp*C+p4*X**4+p2*X**2+p1*X)*L-p4*C-hp*M
    assert {m[-1] for m in g.monoms()}<=E
    for sg in (1,-1):
        for tau in (1,-1):
            a,b,d=1025,479,16384
            D,Y=triangle(a,b,d,sg,tau)
            u,v=R2.gens()
            x=sg*(a+d*u);y=b+d*v
            p=[R2.constant(0)]*13;p[12]=R2.constant(d);p[2]=x;p[1]=y
            h=conv(p,p);h[0]+=tau*d*(d-sg*x-y)
            assert Y==[h[i-8] if i>=8 else 0*x for i in TAGS]
    print('C: 1212 monomials, all derivatives, weights, coefficient majorant, gates and four angular formulas checked.')
    if '--cross' in sys.argv:
        import tail_signs as old
        V=old.output(U+[0]*4,-1)
        assert F==[V[i] for i in TAGS]
        assert all(J[j][i]==V[k].derivative(j)*W**4 for i,k in enumerate(TAGS) for j in range(27))
        print('Cross: un-specialized upstream full C output and all 729 partial derivatives match.')

def run(data):
    universal()
    d=16384
    cells={(sg,tau):[] for sg in (1,-1) for tau in (-1,1)}
    for line in data.strip().splitlines():
        sg,tau,a,b,h,*seed=map(int,line.split())
        assert sg in (-1,1) and tau in (-1,1) and h>0 and len(seed)==11
        cells[sg,tau].append((a,b,h,seed))
    for key,boxes in cells.items():
        assert not list(gaps(boxes,d))
        print('Closed triangle',key,'covered by',len(boxes),'diamonds.',flush=True)
    if '--geometry-only' in sys.argv:
        print('Partial check only. The inverse inequalities were NOT run.');return
    count=0
    for (sg,tau),boxes in cells.items():
        gg=[];rr=[];mm=[]
        for a,b,h,seed in boxes:
            v=jet(sg,tau,a,b,d,seed)
            g,r,margin=v(Q(h,d))
            assert margin>0 and r<Q(1,10**4) and g<Q(1,2),(sg,tau,a,b,h)
            gg.append(g);rr.append(r);mm.append(margin)
            count+=1
            if count%25==0:print('Verified',count,'inverse boxes.',flush=True)
        print('Wedge',sg,tau,'gain*1e9 <',int(max(gg)*10**9)+1,
              'rad*1e12 <',int(max(rr)*10**12)+1,'guard*1e9 >=',int(min(mm)*10**9),flush=True)
    print('All',count,'diamonds pass, with +/-1e-18 perturbations of all 27 ordinary labels.')

if __name__=='__main__':
    run(Path(__file__).with_name('three-coordinate-diamonds.txt').read_text(encoding='ascii'))
