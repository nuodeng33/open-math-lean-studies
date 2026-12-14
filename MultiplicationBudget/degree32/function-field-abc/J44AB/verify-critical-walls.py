"""MF-25 J44AB. Geometric irreducibility, separation, and critical inverse counts."""
from pathlib import Path
import hashlib,random,runpy
from flint import fmpq as Q, fmpz_mat as ZM, fmpq_poly as FP, nmod_poly as NP, nmod_mat
if not __debug__: raise RuntimeError("enable assertions")
base=Path(__file__).resolve().parent.parent
src=next(p for p in (base/"J44AA"/"verify-joint-polar.py",base/"publishJ44AA"/"verify-joint-polar.py") if p.is_file())
assert hashlib.sha256(src.read_bytes()).hexdigest()=="802268872384a39c9c636bf90928fc66a7209ab6cba06e8b7d91712c6a6e8fee"
Z=runpy.run_path(str(src))
values,vs,c,tags,witness=(Z[k]for k in ("values","vs","c","tags","witness"))
X=FP([0,1])
def eff(key,seed=29):
    g,_=values(key,vs[:-1])
    W=[2,3,5,2,3,6,7,9,2,3,4,4,8,10,11,12,13,14,15,16,4,8,12,14,15,20,24] if key=='A' else [2,3,4,5,6,7,8,2,3,4,6,7,8,9,10,11,12,4,8,10,11]+([12,16,18,19,20,24] if key=='B' else [16,20,22,23,24,20])
    for i in tags:
        G=c(g,i)
        assert all(sum(a*b for a,b in zip(e,W))==32-i for e in G.to_dict())
    J=[[c(g,i).derivative(k) for k in range(27)] for i in tags]
    d=sum(32-i for i in tags)-sum(W)
    r=random.Random(seed)
    A=[r.randint(-20,20)for _ in W];B=[r.randint(-12,12)for _ in W]
    assert d=={'A':160,'B':157,'C':141}[key]
    z=FP([]);L=FP([1])
    for i in range(d+1):
        pt=[Q(a+b*i**w)for a,b,w in zip(A,B,W)]+[Q(0)]
        val=ZM([[int(x(*pt)) for x in row] for row in J]).det()
        z+=((val-z(i))/L(i))*L
        L*=X-i
    assert z.degree()==d and z.denom()==1
    return z

def irred(key):
    f=eff(key)
    d=f.degree()
    left=set(range(d+1))
    for p in {"A":(107,131),"B":(101,107,109),"C":(101,113)}[key]:
        g=NP([int(a)%p for a in f],p)
        assert g.degree()==d and g.gcd(g.derivative()).degree()==0
        x=NP([0,1],p);h=x
        parts=[]
        for k in range(1,d+1):
            h=pow(h,p,g)
            a=g.gcd(h-x).degree()-sum(i for i in parts if not k%i)
            assert a>=0 and a%k==0
            parts.extend([k]*(a//k))
            if sum(parts)==d:break
        assert sum(parts)==d
        ds={0}
        for b in parts:ds|={i+b for i in ds}
        left&=ds
        print(key,'weight',d,'prime',p,'factor degrees',parts)
    assert left=={0,d}

def audit(key):
    pr,s0={"A":(65521,547),"B":(65539,15023),"C":(65521,42182)}[key]
    nums=[i*i%13-5 for i in range(1,28)]
    J0,J1,f=witness(key,nums)
    nums[25 if key=="C"else 26]=s0
    J=nmod_mat([[int(J0[i,j]+s0*J1[i,j])%pr for j in range(27)]for i in range(27)],pr)
    l,n=J.transpose().nullspace()
    assert n==1 and int(l[0,0])
    X=NP([0,1],pr)
    V=[X,X**2,X**4]
    L=[X**i for i in range(9)if i!=7]
    v=[Q(i)for i in nums]+[Q(0)]
    Y0=values(key,vs[:-1])[0]
    Y=NP([int(c(Y0,i)(*v))%pr for i in range(33)],pr)
    def pair(a,b=1):
        g=a*b
        return sum(int(l[i,0])*int(g[k])for i,k in enumerate(tags))%pr
    def gram(W,t=1):return nmod_mat([[pair(a*b,t)for a in W]for b in W],pr)
    T,T1,Y27=[int(Y[i]) for i in (30,29,27)]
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

    # Test the A wall using its common covector and F = Y-M^2+N^2.
    M=X**16
    for i in (14,13,12,11,10,9,7):M+=X**i*((int((Y-M*M)[16+i])*v2)%pr)
    M=proj(L,M)
    A0=M**2-Y;q2=int(A0[24]);R=X**12
    for i in reversed(range(1,11)):R+=X**i*((int((A0-q2*R*R)[12+i])*inv(2*q2))%pr)
    E=A0-q2*R*R
    if key=="A":assert pair(R)==0 and int(E[8]-E[12]*R[8])
    else:assert pair(R)
    print(key,'A normal test',pair(R),'D factor',int(E[8]-E[12]*R[8]))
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

    # Test C via its independent seven-slot remainder.
    def cm(t):
        lt=int(ell(t));assert lt
        D=(y8+t*y6)*lt+y5*int(rhs(t))
        S=ip([gram(V+[D],D+z).det()for z in range(5)])
        S=NP([int(S[i])for i in range(4)],pr)
        I=ip([(int((Y%(D+z))[7])*pow(lt,12,pr))%pr for z in range(4)])
        rows=[[int((f*X**i)[k])for k in range(6)]for f in [S,I]for i in range(3)]
        return pair(D,D),int(nmod_mat(rows,pr).det()),S.gcd(I).degree()
    r0,e0,_=zip(*(cm(i)for i in range(109)))
    rp=ip(r0);ep=ip(e0)
    assert rp.degree()==4
    a0=nums[0]%pr
    if key=="C":
        assert rp.gcd(ep)==X-a0 and cm(a0)[2]==1
    else:assert rp.gcd(ep).degree()==0
    print(key,'C high gcd',rp.gcd(ep))
    if key!='B':return
    # B. Use dual affine coordinates in the plane perpendicular to d.
    Z3=[y5,y6,y8]
    zd=[lin(Z3,solve(gram(Z3),[int(i==j)for i in range(3)]))for j in range(3)]
    def mono(h):
        return [(i,k-i)for k in range(h+1)for i in range(k+1)]
    mon=mono(5)
    Phi=nmod_mat([[pow(x,i,pr)*pow(y,j,pr)%pr for i,j in mon]for x,y in mon],pr).inv()
    def point(t):
        a=t;b=int(rhs(t))*inv(ell(t))%pr
        d=(T-a)*v2%pr;f=(T1-b)*v2%pr
        T0=X**12+d*X**10+f*X**9+((j-a*b*v2)%pr)*X**7
        P0=proj(L,T0)
        D=y8+a*y6+b*y5
        r=pair(D,D)
        U=zd[0]-b*zd[2];W=zd[1]-a*zd[2]
        ls=[]
        for k,n in mon:
            P=P0+k*U+n*W
            R=Y//P;C=R//P;g=pair(R,D)
            ls.append([pair(P,P),pair(R)]+[(r*pair(R,x)-g*pair(C,x))%pr for x in V])
        M=Phi*nmod_mat(ls,pr)
        return [{alpha:int(M[i,k])for i,alpha in enumerate(mon) if int(M[i,k])}for k in range(5)]
    def mats(t,h=5,wts=(2,3,4,4,4)):
        M=point(t)
        mm=mono(h);im={m:i for i,m in enumerate(mm)}
        rs=[]
        for j,pj in enumerate(M):
            for x,y in mono(h-wts[j]):
                row=[0]*len(mm)
                for (e,f),v in pj.items():
                    row[im[x+e,y+f]]=v
                rs.append(row)
        return nmod_mat(rs,pr)

    def wpoly(t):
        D=(y8+t*y6)*int(ell(t))+y5*int(rhs(t))
        return pair((y6*pair(y5,D)-y5*pair(y6,D))**2)
    wp=ip([wpoly(i)for i in range(5)])
    assert wp.degree()==4 and copr(wp,rp) and copr(wp,wp.derivative()) and copr(rp,rp.derivative())
    assert copr(ell,rp*wp) and int((ell*rp*wp)(a0))
    # Three 21x21 minors after fixed row combinations; clear ell row by row.
    rng=random.Random(277)
    blends=[nmod_mat([[rng.randrange(pr)for _ in range(25)]for _ in range(21)],pr)for _ in range(3)]
    ds=[]
    for t in range(431):
        bx=int(ell(t));assert bx
        M=mats(t)
        C=nmod_mat([[int(M[i,j])*pow(bx,2 if i<10 else 10 if i<16 else 15,pr)%pr for j in range(21)]for i in range(25)],pr)
        ds.append([int((L*C).det())for L in blends])
    pols=[ip(lst)for lst in zip(*ds)]
    gcd=pols[0].gcd(pols[1]).gcd(pols[2])
    le=ell*inv(ell[1])
    assert gcd==le**88*(wp*inv(wp[4]))*(rp*inv(rp[4]))*(X-a0)
    M=mats(a0);assert M.rank()==20
    N,k=M.nullspace()
    assert k==1 and int(N[0,0])
    x,y=(int(N[i,0])*inv(N[0,0])%pr for i in (2,1))
    a,b=a0,nums[1]%pr
    d=(T-a)*v2%pr;f=(T1-b)*v2%pr
    T0=X**12+d*X**10+f*X**9+((j-a*b*v2)%pr)*X**7
    P=proj(L,T0)+x*(zd[0]-b*zd[2])+y*(zd[1]-a*zd[2])
    D=y8+a*y6+b*y5
    P+=pair(Y//P,D)*inv(pair(D,D))%pr
    rank=nmod_mat([[pair(P*t,u)for t in [X**0]+V]for u in L],pr).rank()
    assert rank==4
    print('B minors degrees',[p.degree() for p in pols],'gcd 1+88+4+4; ranks',M.rank(),rank)

for k in 'ABC':
    irred(k);audit(k)
print('PASS: distinct critical walls; generic critical counts A/B/C = 2/1/2 in ordered sources.')
