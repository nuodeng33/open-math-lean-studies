"""MF25 joint low-slot certificate J01. Python 3.11+, python-flint 0.9.0.
No downloads or solver calls. Exact integers and rational quadratic fields.
Conventions match ebd7f53001554bc0566b20fc881f3adabeaf2797:
MultiplicationBudget/degree32/synthesis/{abc-real-signs,a-exterior}.md.
"""
from fractions import Fraction as Q
from math import isqrt, lcm
from flint import fmpz_mat, nmod_mat
if not __debug__: raise RuntimeError('assertions must be enabled')


def basis(i):
    return [0]*i+[1]


def lin(*terms):
    vals=[0]*max(len(f) for c,f in terms)
    for c,f in terms:
        for i,v in enumerate(f): vals[i]+=c*v
    return vals


def mul(f,g):
    out=[0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        if x:
            for j,y in enumerate(g): out[i+j]+=x*y
    return out


def root(f,n):
    # polynomial part of sqrt(f), with f monic of degree 2n
    assert len(f)==2*n+1 and f[-1]==1
    r=[Q(1)]
    for i in range(1,n+1):
        r.append((Q(f[-1-i])-sum(r[j]*r[i-j] for j in range(1,i)))/2)
    return r[::-1]


ct=[2,-2,3,10,1,-2,1, 1,3,2,-3,2,1,2,4,-3,2]
k,j=Q(219145,96),Q(1563233,96)
h=Q(2)


def flag(v):
    C=basis(8); M=basis(12)
    for i,t in zip((6,5,4,3,2,1,0),v[:7]): C[i]=t
    for i,t in zip((10,9,8,6,5,4,3,2,1,0),v[7:17]): M[i]=t
    M[7]=C[3]+C[6]*M[9]+C[5]*M[10]-2*C[6]*C[5]
    return C,M


def high(v,K,J):
    C,M=flag(v)
    L=[0,0,Q(C[6],2),0,1]
    Y=mul(C,lin((1,mul(M,M)),(-K,mul(L,L)),(-2*J,[0]+L)))
    S=root(Y,16)
    R=lin((1,Y),(-1,mul(S,S)))
    assert not any(R[16:]) and not S[15]
    return S,R


def sigma(K,J):
    # Two affine conditions of ac-transverse-signs.md, with h fixed.
    S,R=high(ct,K,J)
    p,r=S[14],S[13]
    H=p*r-4*S[11]/3
    i=R[15]/(2*H)
    kk=H/h
    a,b=(p-h)/4,(r-kk)/4
    e=[0,b,a,0,1]
    e2=mul(e,e);e3=mul(e2,e)
    B=lin((1,S),(-1,mul(e3,lin((1,e),(1,[0,kk,h])))))
    Z=lin((1,B),(-B[12],e3))
    om=((2*b+kk)*Z[10]+(2*a+h)*Z[9]-Z[7])/(2*H)
    U=[0,Z[9]-kk*om,Z[10]-h*om]
    g=[10*a*a-S[12]-p*(5*a-p),5*b-r,5*a-p,0,1]
    F=lin((1,mul(e2,e3)),(Q(5,2),mul(e3,U)),(-1,mul(S,g)))
    assert F[15]==2*H
    P=lin((1,R),(-i,F))
    return P[13]-kk*P[14]/h,P[11]-(S[11]-12*a*b)*P[14]/h


def red(x,p=101):
    x=Q(x)
    return x.numerator*pow(x.denominator,-1,p)%p


def pr(v):
    S,R=high(v[:17],*v[17:])
    return S[3:15]+[R[i] for i in (11,13,14,15)]


assert sigma(k,j)==(0,0)
x,y=sigma(0,0)
t1,t2=sigma(1,0); u1,u2=sigma(0,1)
assert (t1-x)*(u2-y)-(t2-y)*(u1-x)==192
theta=ct+[k,j]
r0=pr(theta)
rows=[]
for i in range(19):
    z=theta[:]; z[i]+=101
    rows.append([red((a-b)/101) for a,b in zip(pr(z),r0)])
assert nmod_mat(rows,101).rank()==16
S,R=high(ct,k,j)
half=root(S,8)
guards=(S[13],S[11]-3*S[13]*S[14]/4,mul(half,half)[7]-S[7],R[15])
assert guards==(2,27,-3,1008)
print('Sigma: two rows zero, determinant 192; projection rank 16; guards 2,27,-3,1008')

C,M=flag(ct)
mult=lcm(Q(C[6],2).denominator,(j/k).denominator)
u=[0,Q(mult)*j/k,Q(mult)*C[6]/2,0,mult]
assert all(x==int(x) for x in u)
u=list(map(int,u))
# Vary q=mult*i first, then reduce at q^2=k. U=i*u, S_low=beta.
# Source: C,M ; U in C,E ; S_low in E ; w ; R_low in E.
def coeffs():
    matrices=[[] for _ in range(5)]
    dirs=[C,basis(4),basis(2),basis(1),basis(0)]
    for n in range(31):
        v=ct+[0]*14;v[n]+=1
        c,m=flag(v)
        dc=lin((1,c),(-1,C)); dm=lin((1,m),(-1,M))
        du=dirs[n-17] if 17<=n<22 else [0]
        ds=dirs[n-21] if 22<=n<26 else [0]
        dr=dirs[n-26] if 27<=n<31 else [0]
        one=lin((1,mul(dc,mul(M,M))),(2,mul(mul(C,M),dm)),(1,mul(ds,M)),(int(n==26),C),(1,dr))
        first=lin((-2,mul(mul(C,u),du)),(1,mul(ds,u)))
        second=lin((-1,mul(dc,mul(u,u))))
        for mat,vv in zip(matrices,[one,first,second,lin((1,dm),(1,du)),dc]):
            assert not any(vv[31:])
            mat.append((vv+[0]*31)[:31])
    return [fmpz_mat(x) for x in matrices]


J0,J1,J2,Jb,Jw=coeffs()
nq=sum(max([0]+[d for d,L in enumerate((J1,J2),1) if any(L.tolist()[i])]) for i in range(31))
nb,nw=Jb.rank(),Jw.rank()
assert (nq,nb,nw)==(23,11,7)
assert red(k)==45**2%101 and isqrt(k.numerator*k.denominator)**2!=k.numerator*k.denominator
# Arithmetic over K=Q(q).
def addq(a,b): return a[0]+b[0],a[1]+b[1]
def negq(a): return -a[0],-a[1]
def mulq(a,b): return a[0]*b[0]+k*a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def norm(a): return a[0]**2-k*a[1]**2
def invq(a): return a[0]/norm(a),-a[1]/norm(a)
def numq(x): return Q(x),Q(0)
def redq(a): return (red(a[0])+45*red(a[1]))%101
def sign(a,side):
    x,y=a[0],side*a[1]
    if norm(a)>0: return 1 if x>0 else -1
    assert norm(a)<0
    return 1 if y>0 else -1


lag=[]
for i in range(nq+1):
    f=numq(1)
    for v in range(nq+1):
        if i!=v: f=mulq(f,(Q(-v,i-v),Q(1,mult*(i-v))))
    lag.append(f)


def detcoeff(beta):
    values=[]
    for i in range(nq+1):
        B=J0+i*J1+i*i*J2+beta*Jb
        col=[int((B+w*Jw).det()) for w in range(nw+1)]
        d2=Q(col[2]-2*col[1]+col[0],2)
        d1=col[1]-col[0]-d2
        assert all(x==col[0]+w*d1+w*w*d2 for w,x in enumerate(col))
        values.append((col[0],d1,d2))
    return [tuple(sum(z[jj]*v[d] for z,v in zip(lag,values)) for jj in range(2)) for d in range(3)]


def diffs(col):
    ds=[]
    while any(x or y for x,y in col):
        ds.append(col[0])
        col=[addq(x,negq(y)) for x,y in zip(col[1:],col[:-1])]
    return ds


def ev(f,t):
    m=numq(1);res=numq(0)
    for i,v in enumerate(f):
        res=addq(res,mulq(m,v))
        m=mulq(m,mulq(addq(t,numq(-i)),numq(Q(1,i+1))))
    return res


grid=[detcoeff(i) for i in range(nb+1)]
pol=[diffs(list(col)) for col in zip(*grid)]
assert [len(f)-1 for f in pol]==[3,2,1]
assert [[redq(x) for x in f] for f in pol]==[[63,90,43,100],[10,90,48],[94,46]]
D0,D1,D2=grid[1]
assert [redq(u) for u in grid[1]]==[52,100,39]
disc=addq(mulq(D1,D1),mulq(numq(-4),mulq(D0,D2)))
assert red(norm(disc),7)==6
assert disc[0]>0 and norm(disc)>0
print('B determinant: entry bounds 23,11,7; w-coefficient degrees 3,2,1; discriminant norm 6 mod 7')

star=mulq(negq(pol[2][0]),invq(pol[2][1]))
assert not any(ev(pol[2],star))
assert norm(ev(pol[1],star))!=0
for side,lo in ((1,-389086),(-1,1076235)):
    assert sign(addq(star,numq(-lo)),side)==1
    assert sign(addq(star,numq(-lo-1)),side)==-1
print('Finite beta pole: (-389086,-389085) or (1076235,1076236); linear w-coefficient nonzero')
