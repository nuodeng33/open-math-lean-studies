"""MF25 J07: C level degree crossing in an A zero-index strip.
Python 3.11+, python-flint 0.9.0. Default mode checks C and the six-root A strip guards.
--cross also checks the full A base index from pinned synthesis sources.
"""
import sys
from itertools import combinations
if not __debug__: raise RuntimeError('assertions must be enabled')
from flint import fmpq as Q,fmpq_poly as P,fmpq_mat as Mat
x0=list(map(Q,[-1,-2,-2,2,-1,-2,1,1,2,2,Q(-73,4),-2,1,2,-2,0,0,1,-2,Q(-184841,54),-3298,Q(-28463,18),0,0,0]))

def values(x):
    C=P(x[:7]+[0,1])
    L=P(x[7:10]+[0,1])
    T=P(x[10:13]+[x[24],x[13],x[23],x[22]])
    U=x[14]*C+P([0,x[15],x[16],0,x[17]])
    V=x[18]*C+P([0,x[19],x[20],0,x[21]])
    M=C*L+T
    assert M[7]==C[3]+C[6]*M[9]+C[5]*M[10]-2*C[6]*C[5]
    return C,L,T,U,V,M


def gate(x):
    C,L,T,U,V,M=values(x)
    return C*(M*M-U*U+V)


def six_products(x,w,b):
    C,L,T,U,V,M=values(x)
    k,l=L[2],L[1]
    A,B,chi=C[6],C[5],C[3]
    h=chi-A*l-B*k+2*k*l
    assert h and U[8]
    X=P([0,1])
    X2=X*X
    X4=X2*X2
    z=A*B/4-chi/2
    V3=(X4+(A/2+1)*X2+(B/2+z)*X)*(X4+(A/2-1)*X2+(B/2-z)*X)
    def epart(F):
        assert F.degree()<=4 and not F[3]
        return F[0]+F[1]*X+F[2]*X2+F[4]*X4
    assert C==V3+epart(C-V3)
    p4=(l*T[6]+k*T[5]-T[3])/h
    p2,p1=T[6]-(k-A)*p4,T[5]-(l-B)*p4
    V4=(C+p4*X4+p2*X2+p1*X)*L
    assert M==V4-p4*C+epart(M-V4+p4*C)
    V5=(M+U)*(M-U)
    V6=C*(V5+V+w-b*L)
    assert V6+b*M==gate(x)+w*C+b*T


assert x0[3]-x0[6]*x0[8]-x0[5]*x0[9]+2*x0[8]*x0[9]==12
assert x0[14]==-2 and not any(x0[22:])
for direction in ((0,0,0),(1,0,0),(0,1,0),(0,0,1),(3,-7,8)):
    six_products(x0[:22]+list(direction),Q(-13,7),Q(23,11))
print('h=12, q=-2; raw gates tested on all three coordinate axes and theta=0')


def pd(v):
    # Extract coefficients z,z^2 of a polynomial of degree <=5.
    y=[gate([c+i*d for c,d in zip(x0,v)]) for i in range(-3,4)]
    d=(45*(y[4]-y[2])-9*(y[5]-y[1])+y[6]-y[0])/60
    a=(16*(y[4]+y[2])-y[5]-y[1]-30*y[3])/24
    return d,a

# Rows are input directions. The last output column is the Y_7 label.
G=list(range(9,31))+[7]
rows=[pd([int(i==j) for i in range(25)])[0] for j in range(25)]
J=Mat([[r[i] for i in G] for r in rows])
A=Mat([r[:22] for r in J.tolist()[:22]])
M=Mat([r[:22] for r in J.tolist()[22:]])
b=Mat([[r[22]] for r in J.tolist()[:22]])
print('H0',[gate(x0)[i] for i in G])
print('det',A.det(),'rank',J.rank())
assert A.det()==-1966067417088 and J.rank()==22
L=Mat((-A.inv()*b).tolist()+[[1]])
assert J*L==Mat(25,1)
assert L[18,0]==9766
print('conormal at Y27',L[18,0])
K=[k+[int(i==j) for j in range(3)] for i,k in enumerate((-M*A.inv()).tolist())]
assert Mat(K)*J==Mat(3,23)
# Kernel is normalized by its three theta coordinates.
def normal(v):
    dx,quadratic=pd(v)
    assert not any(dx[i] for i in G)
    return sum(L[j,0]*quadratic[i] for j,i in enumerate(G))
Q0=[normal(v) for v in K]
S=[[Q0[i] if i==j else 0 for j in range(3)] for i in range(3)]
for i,j in combinations(range(3),2):
    S[i][j]=S[j][i]=(normal([a+b for a,b in zip(K[i],K[j])])-Q0[i]-Q0[j])/2
expected=[Q(33050722221371,274344910848),Q(4422531882595373663,6399918080262144),
          Q(12412535386889495733047,1382382305336623104)]
for k in range(1,4):
    det=Mat([r[:k] for r in S[:k]]).det()
    print('minor',k,det)
    assert det==expected[k-1] and det>0


if '--cross' in sys.argv:
    import tail_signs as old
    # Rebuild the upstream ordered chart, not the gate() routine.
    def chart(x,w=0,beta=0):
        c=list(x[:7])+[0,1]
        ell=list(x[7:10])+[0,1]
        t=[x[10],x[11],x[12],x[24],x[13],x[23],x[22]]
        m=old.add(old.mul(c,ell),t)
        flag=c[6::-1]+[m[i] for i in (10,9,8,6,5,4,3,2,1,0)]
        v=flag+[x[14],x[17],x[16],x[15],x[18],x[21]-beta,x[20]-beta*x[9],
                x[19]-beta*x[8],w-beta*x[7],beta,0,0,0,0]
        return P(old.output(v,-1))
    directions=[[int(i==j) for i in range(25)] for j in range(25)]+K
    directions+=[[s+t for s,t in zip(K[i],K[j])] for i,j in combinations(range(3),2)]
    interp=Mat([[i**j for j in range(6)] for i in range(6)]).inv()
    for v in directions:
        fs=[chart([a+i*b for a,b in zip(x0,v)]) for i in range(6)]
        for j,dy in enumerate(pd(v),1):
            assert sum((interp[j,i]*fs[i] for i in range(6)),P([]))==dy
    for theta in ((0,0,0),(0,1,2),(1,-3,8)):
        x=x0[:22]+list(theta)
        c,_,t,_,_,_=values(x)
        assert chart(x,-3,7)==gate(x)-3*c+7*t
    print('upstream ordered C: 31 directions, both derivatives and shifted readouts match')


# S^2+R at the C centre, then change Y8/(4*tau), -Y6/(2*tau), -Y5/(2*tau)
# by a=-8000, x in [33750,33760], y=-5800, respectively.
Y0=gate(x0)
X=P([0,1])
s=[Q(1)]
for i in range(1,17):
    s.append((Y0[32-i]-sum(s[j]*s[i-j] for j in range(1,i)))/2)
S=P(s[::-1])
R=Y0-S*S
tau=R[15]
assert R.degree()==15 and R[14]<0 and tau==Q(26925,1024) and Y0[7]==Q(-71687,54)
r=R-32000*tau*X**8
h=[P([1])]
for i in range(1,12):
    h.append((S[16-i]-X*r[16-i]/tau-sum((h[j]*h[i-j] for j in range(1,i)),P([])))/2)
f,g=h[9],h[10]
u=h[11]-X*g/2-5800*X
assert (S[13],S[11]-3*S[13]*S[14]/4,f[0])==(-1,Q(9,8),Q(-441,256))
seq=[f,f.derivative()]
while seq[-1]:
    seq.append(-(seq[-2]%seq[-1]))
seq=seq[:-1]
def var(v):
    b=[t for t in v if t]
    return sum(t*s<0 for t,s in zip(b,b[1:]))
assert f.degree()==9 and not seq[-1].degree()
assert var([t[0] for t in seq])-var([t.leading_coefficient() for t in seq])==6
def iv(p,l,r):
    return (sum(c*(l if c>0 else r)**i for i,c in enumerate(p)),
            sum(c*(r if c>0 else l)**i for i,c in enumerate(p)))
def sq(l,r):
    return (0 if l<=0<=r else min(l*l,r*r),max(l*l,r*r))
sigs=[-1,1,-1,-1,-1,1]
edges=[0,Q(1,10),1,15,50,80,90]
for i,(lo,hi,sg) in enumerate(zip(edges,edges[1:],sigs)):
    lo,hi=Q(lo),Q(hi)
    assert f(lo)*f(hi)<0
    for j in range(96):
        mid=(lo+hi)/2
        assert f(mid)
        if f(mid)*f(lo)<0:hi=mid
        else:lo=mid
    assert iv((-1)**i*f.derivative(),lo,hi)[0]>0
    l,r0=iv(g,lo,hi)
    a,b=sq(*iv(u,lo,hi))
    c,d=sq(l+33750*lo,r0+33760*hi)
    if sg>0:assert 48*a>50*hi**2*d
    else:assert 48*b<50*lo**2*c
    if i==5:assert 33754*hi < -r0 and -l < 33755*lo
assert sum((-1)**i*s for i,s in enumerate(sigs))==-4
print('Six simple positive roots; D9 signs for 33750 <= x <= 33760:',sigs)
print('Z9=-4; the h10=0 strip centre x# is strictly between 33754 and 33755')

zs=[P([1])]
for i in range(1,14):
 zs.append(P([S[16-i]])-sum(h[j]*zs[i-j] for j in range(1,min(i,8)+1)))
d1,d2,d3,d4,d5=zs[9:14]
hanks=[d1,d1*d3-d2**2,d1*d3*d5+2*d2*d3*d4-d1*d4*d4-d2*d2*d5-d3**3]
assert not (d1+2*X*f.derivative())%f
assert all(p.gcd(f).degree()==0 for p in hanks)
print('Hankel: all three Delta_i nonzero on every f-root')


if '--cross' in sys.argv:
    import a_index_zero as az
    r1=r-2*tau*33750*X**6+2*tau*5800*X**5
    pt=dict(enumerate([S[i] for i in range(15)]+[r1[i] for i in range(3,16)],7))
    terms=[1,5,6,0,-1,4,-2,-4,-4]
    assert az.total(pt)==(0,terms)
    assert az.ray.signed([pt[i] for i in range(7,22)],az.pp,az.dd,az.bb,az.qq,51)==(3,4,1,5)
    assert az.intervals(pt)==terms
    ar=az.setup(pt)
    gg=[ar[5],ar[7],ar[8]]
    assert [p.degree() for p in gg]==[6,6,9]
    assert all(p[0] and not p.gcd(p.derivative()).degree() for p in gg)
    for p in az.gparts(pt,ar):assert not ar[8].gcd(p).degree()
    assert not ar[8].gcd(ar[5]).degree()
    n,m,f1,g1,e,y=[b0(pt,ar[0]) for b0 in az.build]
    assert [p.degree() for p in (n,m,f1,e)]==[5,6,6,2]
    assert all(p[0] and not p.gcd(p.derivative()).degree() for p in (n,f1,e))
    for i in (22,23,24,25):
        assert all(az.names[i] not in p.free_symbols for p in [az.N,az.M,az.F,az.G,az.E,az.Y])
        assert not any(p.derivative(i) for p in [*az.gg.eqs,az.pp,az.qq,az.dd,az.bb,az.Mer,az.Aer,az.Ber])
    print('A terms from source and independent intervals:',terms)
    print('I*=4 and I_A=0 on the common generic open near the strip')
