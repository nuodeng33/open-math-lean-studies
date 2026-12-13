"""J42. The common real B/C seam, six marked transverse folds, and a global 12:8 collar.
Default: exact offline script. --cross requires the pinned upstream tail_signs module."""
import sys
from pathlib import Path
from flint import fmpq as Q, fmpq_mpoly_ctx as CT, fmpq_mat as Mat
if not __debug__: raise RuntimeError('enable assertions')
tags=[i for i in range(31) if i not in (0,1,2,4)]
def bcmap(key):
    ctx=CT.get(['s'+str(i) for i in range(27)]+['X'],ordering='lex')
    s=ctx.gens()
    X=s[27]
    A,B,c4,chi,c2,c1,c0,d,f=s[:9]
    C=X**8+A*X**6+B*X**5+c4*X**4+chi*X**3+c2*X**2+c1*X+c0
    M=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7
    M+=sum(t*X**i for t,i in zip(s[9:17],(8,6,5,4,3,2,1,0)))
    q,u4,u2,u1=s[17:21]
    U=q*C+u4*X**4+u2*X**2+u1*X
    V=s[22]*X**4+s[23]*X**2+s[24]*X+s[25]
    if key=='B':
        U+=s[21]
        Y=C*(M*M-U*U)+V*(M+U)+s[26]*C
    else:
        assert key=='C'
        Y=C*(M*M-U*U+s[21]*C+V)+s[26]*M
    hp=chi-A*(f-B)-B*(d-A)+2*(d-A)*(f-B)
    rx=CT.get(['s'+str(i) for i in range(27)],ordering='lex')
    def coeff(P,i=0):
        return rx.from_dict({m[:-1]:v for m,v in P.to_dict().items() if m[-1]==i})
    assert not coeff(Y,31) and coeff(Y,32)==1
    return [coeff(Y,i) for i in tags],[coeff(g) for g in (hp,q,B)]


from flint import nmod_poly
def raw(cu,v,w,k):
    c=cu[:17];q,u,r,s,a=cu[17:22]
    if k==0: return c+[q,u,r,s,-2*a*q,-2*a*u,-2*a*r,-2*a*s,w-a*a,v]
    return c+[k*e for e in [q,u,r,s,a]]+[0,0,0,v,w-k*q*v]
FB,GB=bcmap('B')
DC,GC=bcmap('C')
JB=[[p.derivative(j) for j in range(27)] for p in FB]
JC=[[p.derivative(j) for j in range(27)] for p in DC]
def mat(cu,v,w,k):
    x=raw(cu,v,w,k)
    J=JB if k else JC
    return [[int(p(*x)) for p in row] for row in J]

from flint import fmpq_poly as QQP, fmpz_mat
def detgrid(cu,k):
    def M(v,w): return fmpz_mat(mat(cu,v,w,k))
    D0=M(0,0);Db=M(1,0)-D0;Dw=M(0,1)-D0
    assert M(3,4)==D0+3*Db+4*Dw
    return D0,Db,Dw
c0=[2,-2,3,10,1,-2,1, 1,3,2,-3,2,1,2,4,-3,2,2,5,-7,3,4]
def conv1(v):
    n=len(v)
    return QQP([x[0] for x in Mat([[i**j for j in range(n)] for i in range(n)]).solve(Mat([[t] for t in v])).tolist()])
def curves(cu,k):
    D,Db,Dw=detgrid(cu,k)
    b,r=5,2
    rows=[conv1([int((D+v*Db+w*Dw).det()) for v in range(b+1)]) for w in range(r+1)]
    rt=[conv1([rows[j][i] for j in range(r+1)]) for i in range(b+1)]
    c=[QQP([q[i] for q in rt]) for i in range(r+1)]
    return c
def res(A,B):
    e,f,g=A;h,i,j=B
    x=g*h-e*j;y=g*i-f*j
    n=g*x*x-f*x*y+e*y*y
    assert n%g==0
    return n//g
pc,pp,pm=[curves(c0,k) for k in (0,1,-1)]

p=1009
def mod(f):
    assert all(q.q==1 for q in f.coeffs())
    return nmod_poly([int(q) for q in f.coeffs()],p)
def unit(a,P):
    d,u,v=a.xgcd(P)
    assert d==1
    return u%P
def kernel(H,P):
    # First coordinate one; delete row and column zero.
    n=len(H)
    G=[list(r[1:])+[-r[0]] for r in H[1:]]
    for j in range(n-1):
        for i in range(j,n-1):
            if G[i][j].gcd(P)==1:
                G[i],G[j]=G[j],G[i];break
        else:raise ArithmeticError(('no pivot',j))
        u=unit(G[j][j],P)
        row=[(x*u)%P for x in G[j]]
        G[j]=row
        for i in range(n-1):
            if i==j:continue
            a=G[i][j]
            if a:
                G[i]=[(x-y*a)%P for x,y in zip(G[i],row)]
    z=[nmod_poly([1],p)]+[r[-1] for r in G]
    assert all(sum(a*b for a,b in zip(z,r))%P==0 for r in H)
    return z
def fold(k,P,x,w):
    M,N,H=detgrid(c0,k)
    J=[[(int(M[i,j])+x*int(N[i,j])+w*int(H[i,j]))%P for j in range(27)] for i in range(27)]
    r=kernel(J,P);l=kernel(list(zip(*J)),P)
    s=raw(c0,x,w,k)
    f=FB if k else DC
    def ev(t):
        coeffs=[v+t*a for v,a in zip(s,r)]
        z=0
        for g,b in zip(f,l):
            for m,u in g.to_dict().items():
                assert u.q==1 and sum(m)<=5
                a=int(u)*b
                for j,kj in enumerate(m):
                    if kj:a*=coeffs[j]**int(kj)
                z+=a
        return z%P
    d=(-ev(-2)-ev(2)+16*(ev(1)+ev(-1))-30*ev(0))%P
    assert d.gcd(P)==1
    return int(d[0]),l
def pair(k,j,lo):
    A=curv[k];B=curv[j]
    R=res(A,B)
    x=nmod_poly([0,1],p)
    P=mod(R); y=mod(A[2]*B[1]-A[1]*B[2])
    assert P.degree()==R.degree()==(10 if not k else 12)
    assert P.gcd(P.derivative())==P.gcd(y)==P.gcd(mod(A[2]))==1
    assert R(lo)*R(lo+1)<0
    w=-(mod(A[2]*B[0]-A[0]*B[2])*unit(y,P))%P
    ck,L=fold(k,P,x,w)
    cj,Rt=fold(j,P,x,w)
    zz=[0,1,2,3,4,tags.index(12)]
    pairs=[(i,m) for i in zz for m in zz if i<m]
    good=[(i,m) for i,m in pairs if (L[i]*Rt[m]-Rt[i]*L[m]).gcd(P)==1]
    assert len(good)==len(pairs)
    print((k,j),'degrees',P.degree(),'bracket',lo,lo+1,'two fold constants',ck,cj,'normal pairs',len(good))
curv={0:pc,1:pp,-1:pm}
for arg in ((0,1,-585),(0,-1,6781),(1,-1,1255)):pair(*arg)

def seam_checks():
    X=CT.get(['t'+str(i) for i in range(24)],ordering='lex')
    f=list(X.gens());flags=f[:22];v,w=f[22:]
    A,B,_,chi,_,_,_,d,g=f[:9]
    u=A+2*d;h=B+2*g;n=3*chi+4*A*g+4*B*d-4*A*B+2*d*g
    TG=[tags.index(i) for i in (30,29,27)]
    # Shared seam in the full non-free coefficient map.
    for k in (0,1,-1):
        F=FB if k else DC
        ij=[e+X.constant(0) for e in raw(flags,v,w,k)]
        z=[t.compose(*ij) for t in F]
        assert [z[i] for i in TG]==[u,h,n]
        if k==0:base=z
        else: assert z==base
    for j in (0,1):
        # A or B tangent, Y30,Y29,Y27 fixed
        J=7+j
        r=2*B-g if not j else 2*A-d
        def dv(p):return 2*p.derivative(j)-p.derivative(J)+2*r*p.derivative(3)
        assert not any(dv(p) for p in (u,h,n))
        assert not dv(chi+A*g+B*d-2*A*B)-A*dv(g)-B*dv(d)
    # Full 23D high derivative, not a 23D selection from unrelated charts.
    cw=c0+[0,0]
    high=[tags.index(i) for i in [*range(9,31),7]]
    assert all(not z[i].derivative(23) for i in high)
    D=fmpz_mat([[int(z[i].derivative(j)(*cw)) for j in range(23)] for i in high])
    assert int(D.det())%p==935
    assert all(g(*raw(c0,0,0,0)) for g in GC)
    assert all(g(*raw(c0,0,0,1)) for g in GB)
    assert mod(res(pc,pp)).gcd(mod(res(pc,pm)))==1
    assert pc[2].degree()==0 and int(pc[2][0])%p==374
    print('Three unshifted seam identities, high tangent, 23D minor = 935, resultant gcd = 1.')
    if '--cross' not in sys.argv:return
    import tail_signs as old
    for k in (0,1,-1):
        F=FB if k else DC
        for v,w in ((0,0),(1,0),(0,1)):
            x=raw(c0,v,w,k)
            J=mat(c0,v,w,k)
            def R(a):
                b=a+[0]*4
                r=old.b_output(b) if k else old.output(b,-1)
                return [r[i] for i in tags]
            assert R(x)==[g(*x) for g in F]
            for i in range(27):
                ans=[0]*27
                for j,r in ((1,45),(2,-9),(3,1)):
                    z=x[:];y=x[:]
                    z[i]+=j;y[i]-=j
                    ans=[a+r*(b-c) for a,b,c in zip(ans,R(z),R(y))]
                assert all(a==60*J[j][i] for j,a in enumerate(ans))
    print('Three seam pencils: 9 raw outputs and 243 derivative columns OK.')
seam_checks()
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
    z=P([a,b]);w=b-z
    beta=z if path>0 else -z
    if abs(path)==2:w=-w
    return Z(b),[beta if i==12 else w if i==8 else P([]) for i in TAGS]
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
    for path in (-2,-1,1,2):
        for a,b in ((0,1),(785,65536)):
            D,yy=target_curve(a,b,path)
            for i,q in zip(TAGS,yy):
                val=P([a,b])*(1 if path>0 else -1) if i==12 else P([b-a,-b])*(1 if abs(path)==1 else -1) if i==8 else P([])
                assert q==val
    print('C: 1212 monomials, 27 symbolic columns, Hessian coefficient 2136, four 12:8 edges pass')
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
    ranges={p:(0,b) for p in (1,2,-1,-2)}
    boxes={p:[] for p in ranges}
    for row in data.splitlines():
        path,a,n,*seed=map(int,row.split())
        assert path in boxes and n>0 and len(seed)==11
        boxes[path].append((a,n,seed))
    for path,(start,end) in ranges.items():
        stop=start;results=[]
        for a,n,seed in boxes[path]:
            assert stop==a and a+n<=b
            results.append(taylor(path,a,b,seed,Q(n,b)))
            stop=a+n
        assert stop==end
        full=max(t[0] for t in results)
        rad=max(t[1] for t in results)
        guard=min(t[2] for t in results)
        print('path',path,'closed boxes',len(results),'max gain*1e7 <',int(full*10**7)+1,
              'max radius*1e12 <',int(rad*10**12)+1,'guard*1e9 >=',int(guard*10**9),flush=True)
    if '--cross' in sys.argv:print('all raw C outputs and',sum(map(len,boxes.values()))*27,'original derivative columns match')
if '--cross' in sys.argv: import tail_signs as old

run('''1 0 4916 -72928280623 20338165421 -94334856356 67510728194 18586245579 17264364141 35216670865 50249967355 -42362652185 -2127273001 9839567505
1 4916 2635 -73220989704 20330391868 -93627771908 67161541902 18657916603 16879358276 34964869279 53203241564 -39352068792 -3907229171 11952864061
1 7551 1696 -73667930278 20349409176 -93693298951 67242516603 18835756917 17143606598 34868962468 56073751165 -37485561896 -5469167274 11967750175
1 9247 10000 181054594990 27247324638 101491097604 -38855303260 89317943326 -72740060254 -26082171189 100862070874 -83729351378 28224246817 125031365628
1 19247 8297 175196687234 26380736476 94700569195 -36365076505 81010140735 -65143276388 -24309551171 90518319107 -73020914158 21258846099 102005861983
1 27544 6753 -79430497465 21218763418 -98644413024 71145809212 22317949220 24635846445 34400814312 75402203233 -34603615912 -19100934381 -3485886345
1 34297 9204 -80123386130 21430787698 -98461194670 71206051430 22891793810 25169704854 34059557287 76282597116 -34790399016 -21067768960 -3402362091
1 43501 10000 -80799533778 21698025282 -97742283027 70944273672 23524578336 25385669292 33535327985 76473507573 -34969868889 -23249827297 -1719512509
1 53501 10000 -81323746046 21981985983 -96502792243 70342127013 24103133194 25152190880 32892636185 75807376080 -35069855085 -25250080171 1491419577
1 63501 2035 -81706257767 22277929965 -94831267968 69471028409 24623601254 24513297826 32166726358 74430050418 -35082299276 -27028264220 5767021948
2 0 10000 -5950926256 62784496216 -50455092978 -14595286497 -74715723141 17959018724 -94979168147 -67264925824 2453494180 -77405202501 4530881785
2 10000 10000 -5509328889 63303294716 -49867234865 -14084018542 -71425864055 17755962855 -93153272682 -64726230574 3215547824 -73268526002 7781419220
2 20000 10000 -4979924148 64110735000 -49199433459 -13444554806 -67628708603 17588299348 -90844827453 -61850295151 4211150922 -68386635703 10532647307
2 30000 7797 -4305529858 65471253058 -48409306404 -12581101458 -63071629056 17483682771 -87682374942 -58463882947 5620086367 -62314545159 12522094051
2 37797 4870 -3593667294 67373916133 -47671836506 -11573805513 -58696127001 17459427210 -84011430582 -55246188772 7314948146 -56131488369 13212509245
2 42667 2968 -2986133823 69440144173 -47152259080 -10554196450 -55403132883 17442876968 -80529667266 -52788779458 8994364310 -51067538702 13026313748
2 45635 4066 22817786308 91026989394 55529149248 25195546721 34531901260 37875844891 -6098040359 58036492799 27798495758 67890475798 20312549151
2 49701 3273 20655546454 89926865215 55421440624 28626213724 30082569850 36755545257 -6225059241 58664809657 26623655467 65788816970 23130365859
2 52974 2489 19399402052 90691404401 53937515373 32761767641 25667105285 37407438039 -6149718701 58903326623 26276165847 67091249218 24415788111
2 55463 3602 35983943946 71808487748 53189309455 30746564177 12857456952 49667053733 4999963326 -48363686939 -32805790692 -64769808532 31759958106
2 59065 2586 41846217178 -87250173358 12718307405 31738528521 3790376648 57976747430 -11408018254 37483724853 11057578132 -26465265108 38661288034
2 61651 2476 40884761758 -89978236210 10031087562 30765075602 3929435210 57944679640 -11572809553 37475103668 9897538763 -21059773018 39076211566
2 64127 1409 39492752159 -93544026947 7699352168 30623302844 4350689703 58288871147 -11359815167 37536721566 9620504419 -16685764553 39274461336
-1 0 10000 -21787310353 -169496993308 10725589189 96243949793 446454538 -70485464506 24088562744 5108286959 -13386994545 7927796097 55308846115
-1 10000 10000 -21839402708 -166062609322 9177592648 93238359661 2366409325 -67582668858 23619278853 107986212 -13328954054 2438375707 44446307644
-1 20000 10000 -21879880600 -162517302845 7286729872 90173352346 4547871337 -64674627137 23202433069 -5568847518 -13857382369 -3575902729 34066781643
-1 30000 10000 -21907855092 -159032121769 4924339082 87232367068 7103298775 -61931192632 22919142733 -12145254971 -15347567464 -10154243613 24587848155
-1 40000 10000 -21924001001 -155975262019 1968184034 84797802375 10152337477 -59661427278 22893227995 -19697611040 -18241277793 -17033284340 16635668636
-1 50000 10000 -21958291739 -153784378741 -1539940181 83333210594 13693849536 -58232895801 23200629217 -27773462085 -22559762408 -23400294731 10651223148
-1 60000 5536 -22091979702 -152562839859 -5280165164 82952873550 17477792657 -57830475462 23733893742 -35467058415 -27524617389 -28377771331 6298487968
-2 0 10000 -5950926256 62784496216 -50455092978 -14595286497 -74715723141 17959018724 -94979168147 -67264925824 2453494180 -77405202501 4530881785
-2 10000 10000 -6266136851 59667519292 -48246953946 -13877269646 -70912559029 16238307110 -91439897155 -62523547616 1434395154 -69939004551 -276547907
-2 20000 9735 -6771974148 55745649822 -45512646745 -12959900497 -66502628759 14249490963 -86875141538 -57022870122 375449707 -61160620341 -5691080668
-2 29735 6753 -7696102908 50756594724 -42076429764 -11689235618 -61392716955 11945454712 -80617325096 -50667366356 -568618019 -50551949501 -12064456550
-2 36488 4944 -8978083349 46487679927 -39057540242 -10353406098 -57253159244 10018500531 -74331874199 -45562539362 -927109894 -41259727029 -17647097283
-2 41432 4117 -10696243692 43277046094 -36414571698 -8967301433 -53927198724 8300817104 -68210629315 -41469769312 -796083135 -33112712069 -22537959044
-2 45549 3843 -13012905002 41166179380 -33759004081 -7534071343 -50957284917 6523250866 -62153312417 -37779969386 -341873784 -25500458451 -27012291491
-2 49392 3677 -16136160930 40185827705 -30545966106 -6133465542 -47748133957 4466834140 -55972884658 -33922721443 273367516 -17799139674 -31376614434
-2 53069 1978 -22181067126 -140486171234 -13255531502 72528465686 22699351886 -49584730524 22568109452 -42380924161 -30408092525 -25922937974 -2507071345
-2 55047 2837 -22070355765 -142848521176 -11920883703 74551878597 21992408180 -50934062932 22900920938 -41825379093 -30448703492 -27202049675 -1155928444
-2 57884 4042 -22037747495 -145774141381 -10343434656 77122643798 21145366859 -52883182788 23274911612 -41049192898 -30395361533 -28470718923 470821740
-2 61926 3610 -22113263834 -149374921544 -8563218548 80408226442 20195550220 -55632760963 23709258655 -40062353459 -30277014967 -29675460804 2533481199''')
