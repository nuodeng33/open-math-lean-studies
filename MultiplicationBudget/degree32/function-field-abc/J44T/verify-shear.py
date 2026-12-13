"""J44T. Three charts, one shear, complementary directions. python-flint 0.9.0."""
from flint import fmpq as Q, fmpq_poly as P, fmpq_mat as Mat, fmpq_mpoly_ctx as Ctx
import sys
if not __debug__: raise RuntimeError("assertions required")
if '--cross' in sys.argv:
    import a_orientation as ao, tail_signs as old

def pair(u,v):
    return u[0]*v[3]-u[1]*v[2]-u[2]*v[1]+u[3]*v[0]

def Ux(x,y,z,u):
    a,b,c,d=u
    return (a,b,c,(d+y*b+x*c-z*a/3)/4)
def Vx(x,y,z,u):
    a,b,c,d=u
    return (a,x*a-b,y*a-c,d-y*b-x*c+(2*x*y-z)*a)
def Vy(x,y,z,u):
    a,b,c,d=u
    return (4*a,b+x*a,c+y*a,d+z*a/3)

def symbols():
    ctx=Ctx.get("x y z a b A B t g e j c r s k l m n".split())
    x,y,z,a,b,A,B,t,g,e,j,c,r,s,k,l,m,n=ctx.gens()
    o=ctx.constant(1); zero=ctx.constant(0)
    assert pair(Ux(x,y,z,(t,g,e,j)),Vy(x,y,z,(k,l,m,n)))==pair((t,g,e,j),(k,l,m,n))
    # All charts: the two 4-slot flags are paired. B/C: rank one in Ux.
    for bc in [False,True]:
        if bc:
            C=10*a*b-2*a*y-2*b*x+2*z/3
            kap=C-2*a*b
            G=C+2*a*(y-b)+2*b*(x-a)-8*a*b
            assert G==2*z/3-2*a*b
        else:
            kap=zero;G=z-a*y-b*x+2*a*b
        u=(o,a,b,kap/2); v=Vx(x,y,z,(o,x-a,y-b,G))
        assert v==(o,a,b,2*a*b-kap/2) and not pair(u,v)
        if bc:assert Ux(x,y,z,u)==(o,a,b,a*b)
    # Square loss t^2 (1,2a,2b,2ab) and the only compatible shear on the raw family.
    assert 2*a*b+kap==C
    assert 2*a*b+c*kap-C==(c-1)*kap and kap
    # dV* on the four A motions; the pairing matrix is symmetric.
    h=x-2*a;hh=y-2*b;ch=z-2*a*y-2*b*x+6*a*b
    def aa(r,s,t):return Vx(x,y,z,(r,h*r+s,hh*r+t,ch*r+hh*s+h*t))
    assert aa(r,s,t)==(r,2*a*r-s,2*b*r-t,6*a*b*r-2*b*s-2*a*t)
    assert pair((r,s,t,zero),aa(l,m,n))==pair((l,m,n,zero),aa(r,s,t))
    # Mixed plane: singular value is exactly the U-radius.
    assert (r*k+s*l)**2+(r*l-s*k)**2==(r*r+s*s)*(k*k+l*l)
    print('Symbolic: dual pairing, forced scalar shear, rank one, skew rank and uniform mixed transverse factor.')

X=P([0,1]); E=(0,1,2,4); low=(3,*range(5,16)); alltags=(3,*range(5,31))
def vec(f,tags):return [f[k] for k in tags]
def proj(f,tags):return sum((f[k]*X**k for k in tags),P([]))
def eq(f):assert all(not f[k] for k in alltags)
def sqrtpart(f):
    assert f[32]==1 and f[31]==0
    s=X**16
    for k in range(14,-1,-1):s+=(f-s*s)[16+k]*X**k/2
    return s
def block(f):
    S=sqrtpart(f);R=f-S*S; x,y,z=vec(S,[14,13,11])
    U=Ux(x,y,z,(*vec(S,[4,2,1]),R[15]/2))
    V=Vy(x,y,z,Vx(x,y,z,vec(R,[12,10,9,7])))
    return list(U)+vec(R,[14,13,11])+list(V)+[S[0]]+vec(R,[8,6,5])+[R[3]-R[15]*S[4]]
high=[*range(21,31),19]
def Yt(f):
    low0=block(X**32+proj(f,high))
    return vec(f,high)+[u-v for u,v in zip(block(f),low0)]
def diff(f,g):return [u-v for u,v in zip(Yt(f),Yt(g))]
def om(u,v):return pair(u[11:15],v[18:22])-pair(v[11:15],u[18:22])
def check(key,base,n,fun,args):
    d=[diff(fun([int(i==j) for i in range(n)]),base) for j in range(n)]
    assert all(not any(row[:11]) for row in d)
    assert all(diff(fun(a),base)==[sum(a[i]*d[i][j] for i in range(n)) for j in range(27)] for a in args)
    assert Mat([[om(u,v) for v in d] for u in d]).rank()<=2
    if key=='A':
        assert all(not any(r[15:18]) for r in d)
    else:
        assert Mat([row[11:15] for row in d]).rank()<=1
        assert all(not(r[11]*r[14]-r[12]*r[13]) for r in d)
    return Mat(d).rank()

def cross(key,f,v):
    if '--cross' not in sys.argv:return
    if key=='A':
        w=[ao.QQ(int(t.p),int(t.q)) for t in v]+[ao.QQ(0)]*4
        y=[Q(z.numerator,z.denominator) for z in ao.ordered(w)[0]]
    else:
        w=v+[Q(0)]*4;y=old.b_output(w) if key=='B' else old.output(w,-1)
    assert vec(f,alltags)==[y[i] for i in alltags]

def verify(key,v):
    if key=='A':
        A,B,C,d,f,t6,t5,t3,a,b,o,c=v[:12]
        q,j,n4,n2,n1,r,s=v[20:]
        D=X**8+A*X**6+B*X**5+C*X**3
        T=X**12+d*X**10+f*X**9+(C+A*f+B*d-2*A*B)*X**7+t6*X**6+t5*X**5+t3*X**3
        e=X**4+a*X**2+b*X
        M=(T+o*D)*e+c*T+sum(t*X**i for t,i in zip(v[12:20],(8,6,5,4,3,2,1,0)))
        N=q*T+j*D+n4*X**4+n2*X**2+n1*X
        Y=M*M-N*N+r*T+s*D
        cross(key,Y,v)
        S=sqrtpart(Y);R=Y-S*S; x,y,z=vec(S,[14,13,11]);K=q*q
        F=2*(M-S)
        assert vec(F,[8,6,5,3])==[K*t for t in (1,x-2*a,y-2*b,z-2*a*y-2*b*x+6*a*b)]
        eq(F*(e+c)-K*T-(2*q*j-K*o)*D-R[15]*X**3)
        assert d==x-a and f==y-b and T[7]==z-a*y-b*x+2*a*b
        def fun(par):
            h=sum(t*X**i for t,i in zip(par[:4],(4,2,1,0)))
            return Y+2*M*h+h*h+par[4]*T+par[5]*D
        ds=diff(fun([1,a,b,c,-K,-(2*q*j-K*o)]),Y)
        assert not any(ds[15:22]+ds[23:]) and ds[22]==c
        assert not om(ds,diff(Y+T,Y))
        n=6
    else:
        A,B,d4,C,d2,d1,d0,d,f=v[:9]
        D=X**8+A*X**6+B*X**5+d4*X**4+C*X**3+d2*X**2+d1*X+d0
        M=X**12+d*X**10+f*X**9+(C+A*f+B*d-2*A*B)*X**7
        M+=sum(t*X**i for t,i in zip(v[9:17],(8,6,5,4,3,2,1,0)))
        q,u4,u2,u1=v[17:21]
        N=q*D+u4*X**4+u2*X**2+u1*X
        V=v[22]*X**4+v[23]*X**2+v[24]*X+v[25]
        if key=='B':
            N+=v[21]
            Y=D*(M*M-N*N)+V*(M+N)+v[26]*D
        else:
            Y=D*(M*M-N*N+v[21]*D+V)+v[26]*M
        cross(key,Y,v)
        T=M+N-(M+N)[0]
        S=sqrtpart(Y);x,y,z=vec(S,[14,13,11])
        a,b=A/2,B/2; kap=C-2*a*b
        assert C==10*a*b-2*a*y-2*b*x+2*z/3
        assert d==x-a and f==y-b and M[7]==2*z/3-2*a*b
        G=(D*T)//S
        assert G-G[0]==X**4+a*X**2+b*X
        assert 2*(D*T-S*G)[15]==kap
        eq(G*G+kap*X**3-D)
        extra=[T*X**i for i in (4,2,1)] if key=='B' else [D*D,D*X**4,D*X**2,D*X]
        def fun(par):
            t,r,s=par[:3]
            return Y+2*t*D*T+r*T+(s+t*t)*D+sum(t*d for t,d in zip(par[3:],extra))
        n=3+len(extra)
        ds=diff(fun([1]+[0]*(n-1)),Y)
        assert ds[11:15]==[1,a,b,a*b] and not om(ds,diff(Y+T,Y))
    args=[v[:n],v[-n:],[-2*v[k-12]+k for k in range(n)]]
    return check(key,Y,n,fun,args)

def poles():
    ctx=Ctx.get("u w H x y d t K rho Z".split())
    u,w,H,x,y,d,t,K,r,Z=ctx.gens()
    A=(1+t)*u*y+(1-t)*w*x-d*H;B=u*y-w*x
    # u is rho*x: det d(A,B,u)/d(u,w,H) = -x*d.
    assert -A.derivative(2)*B.derivative(1)==-x*d
    C=(u*u+w*w)*Z-d*(u*x+w*y)
    assert C.compose(r*x,r*y,H,x,y,d,t,K,r,Z)==r*(x*x+y*y)*(r*Z-d)
    print('Companion: oriented polar Jacobian and exact R3 residue.')

symbols();poles()
for key in 'ABC':
    ranks=[]
    for i in range(1,10):
        v=[Q(((k+1)*(i+3)+k*k*i+2*i*i)%19-8,7+i) for k in range(27)]
        if i==1:v[20 if key=='A' else 17]=Q(0)
        ranks.append(verify(key,v))
    assert max(ranks)==(7 if key=='C' else 6)
    print(key+': 9 exact original rows, affine mixed shifts, paired columns, skew and projection tests; max rank',max(ranks))
if '--cross' in sys.argv:print('27 pinned upstream comparisons x all 27 output slots passed.')
