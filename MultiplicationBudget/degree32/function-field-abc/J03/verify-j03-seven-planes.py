"""MF-25 J03: exact 25-dimensional C flag and low-slot incidence jets.
Python 3.11+, python-flint 0.9.0. Default mode imports no repository code.
Optional --cross compares to the pinned upstream synthesis tail_signs.py.
Rows = input variables; all shape indices in code are zero-based.
"""
import sys
if not __debug__: raise RuntimeError('assertions must be enabled')
from flint import nmod_poly as Poly,nmod_mat as Mat
from itertools import combinations,combinations_with_replacement,permutations
p=65521
assert all(p%i for i in range(2,257))
N=66  # modulo t^66, hence valid differentiated rows 0,...,64
def P(a):
    return Poly(a,p)
def cut(x):
    return x.truncate(N) if hasattr(x,'truncate') else P([x])
def mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): out[i+j]+=x*y
    return list(map(cut,out))
def comb(*terms):
    out=[0]*max(len(a) for c,a in terms)
    for c,a in terms:
        for i,x in enumerate(a): out[i]+=c*x
    return list(map(cut,out))
def E(x):
    return list(map(cut,[0,x[2],x[1],0,x[0]]))
# Return (H,u,v), (g,a,d) and both derivatives along the given tangent.
def obs(x,v):
    c=list(map(cut,[x[6],x[5],x[4],x[3],x[2],x[1],x[0],0,1]))
    dc=list(map(cut,[v[6],v[5],v[4],v[3],v[2],v[1],v[0],0,0]))
    m7=x[3]+x[0]*x[8]+x[1]*x[7]-2*x[0]*x[1]
    dm7=v[3]+v[0]*x[8]+x[0]*v[8]+v[1]*x[7]+x[1]*v[7]-2*(v[0]*x[1]+x[0]*v[1])
    m=list(map(cut,x[10:17][::-1]+[m7,x[9],x[8],x[7],0,1]))
    dm=list(map(cut,v[10:17][::-1]+[dm7,v[9],v[8],v[7],0,0]))
    u,w=[comb((x[i],c),(1,E(x[i+1:i+4]))) for i in (17,21)]
    du,dw=[comb((x[i],dc),(v[i],c),(1,E(v[i+1:i+4]))) for i in (17,21)]
    f=comb((1,mul(m,m)),(-1,mul(u,u)),(1,w))
    df=comb((2,mul(m,dm)),(-2,mul(u,du)),(1,dw))
    y=mul(c,f); dy=comb((1,mul(c,df)),(1,mul(dc,f)))
    K,L=x[7]-x[0],x[8]-x[1]
    dK,dL=v[7]-v[0],v[8]-v[1]
    R=x[9]-x[2]-K*x[0];dR=v[9]-v[2]-dK*x[0]-K*v[0]
    B=[R,L,K,0,1]; dB=[dR,dL,dK,0,0]
    T=comb((1,m),(-1,mul(c,B)))
    dT=comb((1,dm),(-1,mul(dc,B)),(-1,mul(c,dB)))
    assert not any(T[7:]) and not any(dT[7:])
    lo=[8,6,5,3]
    def extract(y,c,t,x):
        return ([y[i] for i in list(range(9,31))+[7]]+[x[i] for i in chart],
                [[v[i] for i in lo] for v in (y,c,t)])
    return *extract(y,c,T,x),*extract(dy,dc,dT,v)

chart=[0,24]
x0=[2,-2,3,10,1,-2,1,1,3,2,-3,2,1,2,4,-3,2,2,5,-7,3,4,-6,2,8]
e=[[P([int(i==j)]) for j in range(25)] for i in range(25)]
x=[P([v]) for v in x0]
J=Mat([[int(h[0]) for h in obs(x,v)[2]] for v in e],p)
print('rank',J.rank(), 'det',J.det())
assert int(J.det())==4915
# x(t) varies u only. The transverse shape vector solves D(H,u,v) v=e_25.
def fix(h,n,tang=False):
    c=Mat([[(int(i==24) if n==0 else int(i==23 and n==1 and not tang))-int(f[n]) for i,f in enumerate(h)]],p)
    return [P([0]*n+[int(z)]) for z in (c*INV).tolist()[0]]
INV=J.inv()
v=fix([P([])]*25,0)
for n in range(1,N):
    h,_,_,_=obs(x,v)
    x=comb((1,x),(1,fix(h,n)))
    _,_,dh,_=obs(x,v)
    v=comb((1,v),(1,fix(dh,n,True)))
h,V,dh,dV=obs(x,v)
assert all(f.degree()<=0 for f in h[:23]) and not any(dh[:23])
assert h[23]-h[23][0]==P([0,1]) and h[24].degree()<=0
assert dh[23]==0 and dh[24]==1
# u-direction is differentiation with respect to t. Do not use degree 65.
dU=[[z.derivative() for z in y] for y in V]
g,a,d=V
def det(v):
    r=0
    for perm in permutations(range(4)):
        z=1
        for i in range(4):
            z=z*v[i][perm[i]]*(-1)**sum(perm[j]>perm[i] for j in range(i))
        r+=z
    return cut(r)
def wedge(x,y):
    return [cut(x[i]*y[j]-x[j]*y[i]) for i,j in combinations(range(5),2)]
# W,mu,nu are linear forms in the ordered ten coordinates of omega.
g0=[P([1])]+g; a0=[P([0])]+a; d0=[P([0])]+d
R=[wedge(a0,d0),wedge(d0,g0),wedge(g0,a0)]
q=[[det([a,d,dU[i],dV[j]]) for j in range(3)] for i in range(3)]
def pair(i,j):
    return cut(sum(q[k][l]*R[k][i]*R[l][j] for k in range(3) for l in range(3)))
Q=[pair(i,j)+(pair(j,i) if i!=j else 0) for i,j in combinations_with_replacement(range(10),2)]
def coeffmat(ps):
    return Mat([[int(f[i]) for f in ps] for i in range(N-1)],p)
print("wedge",coeffmat(R[0]).rank(),"quad",coeffmat(Q).rank())

def minor(M):
    def pivots(F):
        D,r=F.rref()
        return [next(k for k in range(F.ncols()) if D[i,k]) for i in range(r)]
    cols=pivots(M)
    rows=pivots(M.transpose())
    S=Mat([[int(M[i,j]) for j in cols] for i in rows],p)
    return len(cols),int(S.det())
print('wedge-minor',minor(coeffmat(R[0])), 'quad-minor',minor(coeffmat(Q)))
assert minor(coeffmat(R[0]))==(6,28856)
assert minor(coeffmat(Q))==(50,45845)
# Five independent relations on off-diagonal terms, one per four-set.
pairs=list(combinations(range(5),2))
coeff=list(combinations_with_replacement(range(10),2))
def term(i,j,k,l):
    ij,kl=pairs.index((i,j)),pairs.index((k,l))
    return Q[coeff.index(tuple(sorted((ij,kl))))]
for i,j,k,l in combinations(range(5),4):
    assert term(i,j,k,l)-term(i,k,j,l)+term(i,l,j,k)==0
print("5 Pluecker linear relations ok")

if '--cross' in sys.argv:
    import tail_signs as old
    def upstream(x,w,b):
        k=x[7]-x[0];l=x[8]-x[1]
        h=x[9]-x[2]-x[0]*k
        u=x[:22]+[x[22]-b,x[23]-b*k,x[24]-b*l,w-b*h,b,0,0,0,0]
        return [cut(z) for z in old.output(u,-1)]
    def draw(x,v,w,b):
        y0=[]
        for i,a1 in [(1,45),(2,-9),(3,1)]:
            for e0 in (1,-1):
                y0.append((e0*a1*pow(60,-1,p),upstream(comb((1,x),(i*e0,v)),w,b)))
        return comb(*y0)
    z=[P([v]) for v in x0]
    M=[]
    for vv in e:
        y=draw(z,vv,0,0)
        M.append([int(y[i][0]) for i in list(range(9,31))+[7]]+[int(vv[i][0]) for i in chart])
    assert J==Mat(M,p)
    for w,b0 in ((0,0),(1,0),(0,1),(103,-1231)):
        up=upstream(x,w,b0)
        du=draw(x,v,w,b0)
        assert [up[i] for i in list(range(9,31))+[7]]==h[:23]
        assert not any(du[i] for i in list(range(9,31))+[7])
        for m0,i in enumerate((8,6,5,3)):
            assert up[i]==g[m0]+w*a[m0]+b0*d[m0]
            assert du[i]==dV[0][m0]+w*dV[1][m0]+b0*dV[2][m0]
    print('upstream C chart: 25 x 25 Jacobian and four high/low series checks pass')
