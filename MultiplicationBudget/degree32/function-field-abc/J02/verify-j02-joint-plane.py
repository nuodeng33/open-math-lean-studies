"""MF-25 J02. Complete two-dimensional low plane; no repository imports.
Python 3.11+, python-flint 0.9.0; do not use -O.
"""
from fractions import Fraction as Q
from flint import fmpz_mat, fmpq_poly as P
if not __debug__: raise RuntimeError('assertions must be enabled')


def mon(n):
    return [0]*n+[1]


def lin(*terms):
    out=[0]*max(len(p) for c,p in terms)
    for c,p in terms:
        for i,x in enumerate(p): out[i]+=c*x
    return out


def mul(p,q):
    out=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        if x:
            for j,y in enumerate(q): out[i+j]+=x*y
    return out


def root(f,n):
    assert len(f)==2*n+1 and f[-1]==1
    r=[Q(1)]
    for i in range(1,n+1):
        r.append((Q(f[-1-i])-sum(r[j]*r[i-j] for j in range(1,i)))/2)
    return r[::-1]


def flag(v):
    c=mon(8); m=mon(12)
    for i,t in zip((6,5,4,3,2,1,0),v[:7]): c[i]=t
    for i,t in zip((10,9,8,6,5,4,3,2,1,0),v[7:17]): m[i]=t
    m[7]=c[3]+c[6]*m[9]+c[5]*m[10]-2*c[6]*c[5]
    return c,m


def E(x):
    a,b,c,d=x
    return [d,c,b,0,a]


def W(c,x):
    return lin((x[0],c),(1,E(x[1:])))


def gate(v,eps):
    # Full ordered charts. C uses the real coordinate U_C=sqrt(2)*Uhat.
    assert len(v)==31
    c,m=flag(v)
    if eps:
        u=W(c,v[17:22])
        s=E(v[22:26])
        g=lin((1,mul(m,m)),(-1,mul(u,u)),(v[26],[1]))
        return lin((1,mul(c,g)),(1,mul(s,lin((1,m),(1,u)))),(1,E(v[27:])))
    uh=W(c,v[17:21]+[0])
    g=lin((1,mul(m,m)),(-2,mul(uh,uh)),(1,W(c,v[21:26])))
    return lin((1,mul(c,g)),(v[26],m),(1,E(v[27:])))


ct=[2,-2,3,10,1,-2,1, 1,3,2,-3,2,1,2,4,-3,2]
C,M=flag(ct)
L=[1,5,-1,0,1]
T=lin((1,M),(-1,mul(C,L)))
U=[0,300,-60,0,60]
Uh=[0,120,0,0,60]
dv=lin((2,mul(Uh,Uh)),(-1,mul(U,U)),(-3600,C))
assert T[:7]==[1,-6,14,-15,-52,1,7] and not any(T[7:])
assert dv==[-3600,7200,-64800,0,-14400,0,0,0,0]
k,l=L[2],L[1]
assert C[3]-C[6]*l-C[5]*k+2*k*l==-12
Y0=mul(C,lin((1,mul(M,M)),(-1,mul(U,U))))
S=root(Y0,16)
R=lin((1,Y0),(-1,mul(S,S)))
assert not any(R[16:]) and not S[15]
H=root(S,8)
guards=(S[13],S[11]-3*S[13]*S[14]/4,mul(H,H)[7]-S[7],R[15])
assert guards==(2,27,-3,1008)
print('T6,T5,T3 = 7,1,-15; h=-12; A guards = 2,27,-3,1008')


def point(r,w,eps):
    b=120*r
    if eps:
        x=[eps*z for z in [60,-60,300,r]]
        v=ct+[0]+x+[0,0,0,b,w-b+r*r]+[-b*z for z in x]
    else:
        v=ct+[0,60,0,120,3600]+[dv[i]-b*L[i]+w*int(i==0) for i in (4,2,1,0)]+[b,0,0,0,0]
    assert gate(v,eps)==lin((1,Y0),(b,T),(w,C))
    return v


def jac(r,w,eps):
    # Every univariate source degree is <=5. Exact central derivative.
    v=point(r,w,eps)
    rows=[]
    for n in range(31):
        row=[0]*33
        for a,b in ((1,45),(2,-9),(3,1)):
            for sign in (-1,1):
                x=v[:]; x[n]+=sign*a
                y=gate(x,eps)
                for i,z in enumerate(y): row[i]+=sign*b*z
        assert not any(row[31:]) and all(x%60==0 for x in row)
        rows.append([x//60 for x in row[:31]])
    return fmpz_mat(rows)


def interp(values):
    f,g=P([]),P([1])
    for i,x in enumerate(values):
        f+=g*((x-f(i))/g(i))
        g*=P([-i,1])
    return f


def detpoly(eps):
    m=jac(0,0,eps)
    p=jac(1,0,eps)-m
    q=jac(0,1,eps)-m
    assert m+7*p-3*q==jac(7,-3,eps)
    assert m+305*p+11*q==jac(305,11,eps)
    rows=[]
    for r in range(p.rank()+1):
        f=interp([int((m+r*p+w*q).det()) for w in range(q.rank()+1)])
        assert f.degree()<=2
        rows.append([f[i] for i in range(3)])
    polys=[interp(v) for v in zip(*rows)]
    ds=[f.degree() for f in polys]
    print('chart',('C','B+','B-')[eps], 'r,w ranks',p.rank(),q.rank(),'coefficient degrees',ds)
    assert ds==([5,4,3] if eps else [2,1,0])
    return polys


a,b,c=detpoly(0)
plus,minus=detpoly(1),detpoly(-1)
assert c.degree()==0 and c[0]!=0


def elim(polys):
    e,f,g=polys
    x,y=c*e-a*g,c*f-b*g
    return c*x*x-b*x*y+a*y*y


zp,zm=elim(plus),elim(minus)
assert zp.degree()==zm.degree()==10
assert zp.gcd(zm)==P([-305,1])**2
assert all(f(305)==0 for f in plus+minus)
disc=b*b-4*a*c
assert disc(305)<0 and disc(0)>0
print('two eliminants: degrees 10,10; monic gcd=(r-305)^2; Delta_C(305)<0<Delta_C(0)')
print('joint regular inverse on the full real plane: b=120*r, w free')

# Optional exact comparison with the pinned synthesis checkout.
import sys
if '--cross' in sys.argv:
    import abc_real_signs as original
    import tail_signs as tail
    def old_c(v):
        # Independent differentiation of tail_signs.output(v,-2).
        # Per-coordinate degree <=3: M_7 is affine in each single input.
        rows=[]
        for i in range(31):
            vals=[]
            for t in (-2,-1,1,2):
                x=v[:]; x[i]+=t
                vals.append(tail.output(x,-2))
            ds=[sum(c*tail.coef(f,n) for c,f in zip((1,-8,8,-1),vals)) for n in range(31)]
            assert all(d%12==0 for d in ds)
            rows.append([int(d//12) for d in ds])
        return fmpz_mat(rows)
    for eps in (0,1,-1):
        for r,w in ((0,0),(1,0),(0,1),(7,-3),(305,11)):
            v=point(r,w,eps)
            f=tail.b_output(v) if eps else tail.output(v,-2)
            assert [tail.coef(f,i) for i in range(33)]==gate(v,eps)
            m=original.jacauto(v) if eps else old_c(v)
            assert m==jac(r,w,eps)
    print('pinned source: 15 outputs and 14415 exact derivative entries match')
