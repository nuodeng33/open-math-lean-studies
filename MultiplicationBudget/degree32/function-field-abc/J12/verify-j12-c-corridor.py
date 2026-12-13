"""J12: exact C-fold corridor, with the end t=0 compactified. No floating point."""
from flint import fmpq as Q, fmpq_poly as P, fmpq_mpoly_ctx, fmpq_mat as Mat
from itertools import combinations
import sys

R=fmpq_mpoly_ctx.get(['X','Z'],ordering='lex')
X,Z=R.gens()
zero,one=P([]),P([1])
z=P([0,1])
def lift(a):
    return R.from_dict({(0,i):v for i,v in enumerate(a.coeffs()) if v})
def row(F):
    a={}
    for (i,j),v in F.to_dict().items():
        a.setdefault(i,P([]))[j]=v
    return a
def at(F,i):
    return row(F).get(i,zero)
def exact(a,b):
    c,r=divmod(a,b)
    assert not r
    return c
def detadj(A,inv=False):
    # Fraction-free elimination. No pivot is used in the final guard.
    m=len(A)
    B=[r[:] + ([one*int(i==j) for j in range(m)] if inv else []) for i,r in enumerate(A)]
    prev=one
    sign=1
    for i in range(m):
        k=next((j for j in range(i,m) if B[j][i]),None)
        if k is None:
            assert not inv
            return zero
        if k!=i:
            B[i],B[k]=B[k],B[i]; sign=-sign
        piv=B[i][i]
        for j in range(i+1,m):
            for k in range(i+1,len(B[j])):
                B[j][k]=exact(piv*B[j][k]-B[j][i]*B[i][k],prev)
            B[j][i]=zero
        prev=piv
    d=sign*prev
    if not inv:
        return d
    Y=[[zero]*m for i in range(m)]
    for i in reversed(range(m)):
        for j in range(m):
            Y[i][j]=exact(d*B[i][j+m]-sum((B[i][k]*Y[k][j] for k in range(i+1,m)),zero),B[i][i])
    assert all(dot(A[i],v)==d*int(i==j) for i in range(m) for j,v in enumerate(zip(*Y)))
    return d,Y
def dot(a,b):
    return sum((u*v for u,v in zip(a,b)),zero)

A,B=Q(-1,4),Q(7,8)
k,l,r=Q(3,8),Q(-5,16),Q(449,2688)
Q0=Q(861409,2408448)
C=X**8+A*X**6+B*X**5+Q(127,672)*X**4+Q(13,64)*X**3+Q(1147,3584)*X**2-Q(1203,7168)*X+Z
L=X**4+k*X**2+l*X+r
T=Q(43263860665,19421724672)+Q(35431345,38535168)*X+Q(15331577,19267584)*X**2+Q(1869659,2408448)*X**4-Q(3,2)*Z*L
M=C*L+T
h=Q(13,64)-A*l-B*k+2*k*l
assert h==Q(-7,16) and Q0>0
S=X**16+X**13+X**12/3+Q(3,4)*X**11+Q(3,8)*X**10+X**8-X**7/32+X**6+X**5+2*X**4+X**3/2
Y=C*(M*M-Q0*C*C)
for i in (2,1,0):
    S+=lift(at(Y-S*S,16+i))*X**i/2
assert (Y-S*S).degrees()[0]<=15
K=Q(12545839939,38843449344)
assert at(Y-S*S,15)==one*K
assert at(-2*C*C*X+4*C*C,15)==one
d6=at(T*L,6)-A*at(T,4)
print('h, Q, tau(j=0), slope:',h,Q0,K,1)

# Directions: C[0:7], r,l,k, t0,t1,t2,t4, Q,j,b,a,v8, theta6,theta5,theta3.
free=[6,5,19]
dep=[i for i in range(22) if i not in free]
rows=[*range(22,4,-1),3]
m=len(rows)
assert m==len(dep)==19
def parts(v):
    c=sum((lift(v[i])*X**i for i in range(7)),R.constant(0))
    N=lift(v[7])+X*lift(v[8])+X**2*lift(v[9])
    E=sum((lift(v[i])*X**j for i,j in zip([10,11,12,13,19,20,21],[0,1,2,4,6,5,3])),R.constant(0))
    I=X*lift(v[15])+X**2*lift(v[16])+X**4*lift(v[17])
    return c,N,E,lift(v[14]),I,lift(v[18])
def differential(v):
    D,N,E,u,I,w=parts(v)
    qt,rm=divmod(T*T*D,C)
    F=C*C*(2*L*N-u)+3*C*(L*L-Q0)*D+2*C*(N*T+L*E-I)+4*L*T*D+C*w+2*T*E+qt
    H=(4*X-8)*D+2*(lift(v[16])*X**3+lift(v[17])*X**5)/Q0
    f,g=row(F),row(H)
    return [f.get(i,zero) for i in rows],[g.get(i,zero) for i in rows],at(rm,7)
raw=[differential([one*int(i==j) for i in range(22)]) for j in range(22)]
assert all(not raw[j][1][i] for i in range(m-2) for j in dep+[19])
def det_station(t):
    cols=[]
    for j in dep+[19]:
        f,g,b=raw[j]
        cols.append(f[:-2]+[g[i]+f[i]*t for i in (-2,-1)]+[b])
    return detadj(cols)
e0,ep,em=map(det_station,[0,1,-1])
n=ep-e0
assert n==e0-em
g=n.gcd(e0)
n,p=exact(n,g),exact(-e0,g)
a0=Q(29,50)
if n(a0)<0:
    n,p=-n,-p
print('station(e0,e1), n,p degrees:',e0.degree(),(ep-e0).degree(),n.degree(),p.degree())
print('n',n)
print('p',p)
def column(j):
    f,g,b=raw[j]
    # Scale last two equations by n. A, B columns also carry n times their scaled tangents.
    if j in (5,6):
        return [p*f[i]+n*g[i] if i<m-2 else p*(p*f[i]+n*g[i]) for i in range(m)]
    return [f[i] if i<m-2 else p*f[i]+n*g[i] for i in range(m)]
F=[list(r) for r in zip(*[column(i) for i in dep])]
delta,adj=detadj(F,True)
b=[dot([raw[i][2] for i in dep],c) for c in zip(*adj)]
def tangent(j):
    v=[zero]*22
    v[j]=delta*(p if j in (5,6) else n)
    rhs=[-u*(1 if j in (5,6) else n) for u in column(j)]
    for i,u in zip(dep,adj):
        v[i]=dot(u,rhs)
    f,g,a=differential(v)
    assert all(not (p*r+n*s) for r,s in zip(f,g))
    return v,a
V,W=zip(*[tangent(j) for j in free])
assert not W[2]
print('delta degree:',delta.degree())
Theta=detadj([v[19:] for v in V])
print('Theta degree, gcd with p:',Theta.degree(),Theta.gcd(p).degree())
def normal(PX):
    quot,rem=divmod(PX,C)
    f=row(quot)
    return delta*at(rem,7)-dot(b,[f.get(i,zero)*(1 if i>5 else p) for i in rows])
def quad(v):
    D,N,E,u,I,w=parts(v)
    qt=divmod(T*T*D,C)[0]
    m1=D*L+C*N+E
    i1,i2,i4=map(lift,v[15:18])
    U=(2*i1*i2*X**3+2*i1*i4*X**5+2*i2*i4*X**6+i4*i4*X**8)/Q0
    y=-D*((C*(L*L-Q0)+2*L*T)*D+qt)+C*(m1*m1+2*M*D*N-Q0*D*D-2*u*C*D-2*D*I+w*D-U)
    ys=(4-2*X)*D*D-2*C*u*(i2*X**3+i4*X**5)/Q0**2
    return p*normal(y)+n*normal(ys)
H=[[zero]*3 for i in range(3)]
for i in range(3):
    H[i][i]=quad(V[i])
for i,j in combinations(range(3),2):
    H[i][j]=H[j][i]=(quad([r+s for r,s in zip(V[i],V[j])])-H[i][i]-H[j][j])/2
G=H[2][2]
P1=H[0][0]*G-H[0][2]**2
P2=H[1][1]*G-H[1][2]**2
print('G deg',G.degree(),'P1 deg, gcd p',P1.degree(),P1.gcd(p).degree(),'P2 deg, gcd p^2',P2.degree(),P2.gcd(p**2).degree())

upper=[1,2,3,4,7,8,9,10,11,12,13,14]
topdet=detadj([raw[i][0][:12] for i in upper])
print('upper 12 x 12 determinant:',topdet)
assert topdet.degree()==0 and topdet

def certify(F,left,right,depth=0):
    assert F and depth<30 and F(left)>0 and F(right)>0
    a=P([left,right]);b=one+z
    U=zero
    for i in reversed(range(F.degree()+1)):
        U=U*a+F[i]*b**(F.degree()-i)
    if all(v>0 for v in U.coeffs()):
        return 1
    mid=(left+right)/2
    return certify(F,left,mid,depth+1)+certify(F,mid,right,depth+1)
end0,end=Q(7002838,10**7),Q(7002839,10**7)
assert p(end0)>0>p(end)
assert K-n(a0)/p(a0)>Q(3,200)
tests={'n':n,'-t_der numerator':p*n.derivative()-p.derivative()*n,'-p_der':-p.derivative(),'d6':d6,'-e1':e0-ep,'delta':delta,
       'Theta/p':exact(Theta,p),'G':G,'P1/p':exact(P1,p),'P2/p^2':exact(P2,p**2)}
for name,F in tests.items():
    count=certify(F,a0,end)
    print('positive',name,'degree',F.degree(),'closed intervals',count)
print('simple pole in (0.7002838,0.7002839); left tau > 3/200; right limit -infinity')

if '--cross' in sys.argv:
    import tail_signs as old
    xx=P([0,1])
    high=list(range(9,31))+[7]
    def evalpoly(F,y):
        return P([at(F,i)(y) for i in range(int(F.degrees()[0])+1)])
    def raw_gate(v,w=0,beta=0):
        c=v[:7]+[0,1]
        ell=v[7:10]+[0,1]
        tt=v[10:13]+[v[24],v[13],v[23],v[22]]
        mm=old.add(old.mul(c,ell),tt)
        flag=c[6::-1]+[mm[i] for i in (10,9,8,6,5,4,3,2,1,0)]
        flag+=[v[14],v[17],v[16],v[15],v[18],v[21]-beta,
               v[20]-beta*v[9],v[19]-beta*v[8],w-beta*v[7],beta,0,0,0,0]
        # (Q C+jX+bX^2+aX^4)^2/Q is the exact real U^2.
        return P(old.output(flag,-1/v[14]))
    def original_gates(v,w,beta):
        Cc=P(v[:7]+[0,1])
        Ll=P(v[7:10]+[0,1])
        Tt=P(v[10:13]+[v[24],v[13],v[23],v[22]])
        a0,b0,chi=v[6],v[5],v[3]
        hh=chi-a0*v[8]-b0*v[9]+2*v[8]*v[9]
        assert hh==h and v[14]>0
        z0=a0*b0/4-chi/2
        def inE(f):
            return f.degree()<=4 and not f[3]
        assert inE(Cc-(xx**4+(a0/2+1)*xx**2+(b0/2+z0)*xx)*(xx**4+(a0/2-1)*xx**2+(b0/2-z0)*xx))
        p4=(v[8]*v[22]+v[9]*v[23]-v[24])/hh
        p2=v[22]-(v[9]-a0)*p4
        p1=v[23]-(v[8]-b0)*p4
        Mm=Cc*Ll+Tt
        assert inE(Mm-((Cc+p4*xx**4+p2*xx**2+p1*xx)*Ll-p4*Cc))
        Ww=v[14]*Cc+v[15]*xx+v[16]*xx**2+v[17]*xx**4
        Vv=v[18]*Cc+v[19]*xx+v[20]*xx**2+v[21]*xx**4
        out=Cc*(Mm**2-Ww**2/v[14]+Vv+w-beta*Ll)+beta*Mm
        assert out==raw_gate(v,w,beta)
    def diff(center,v):
        # Q(s)Y(s) has degree <=6. Differentiate the original, unsimplified chart.
        xs=[];ys=[]
        for i in range(8):
            y=[r+i*u for r,u in zip(center,v)]
            if y[14]:
                xs.append(i);ys.append(y[14]*raw_gate(y))
                if len(xs)==7:
                    break
        inv=Mat([[i**j for j in range(7)] for i in xs]).inv()
        f=P([]);out=[]
        for k0 in range(3):
            f=(sum((inv[k0,i]*ys[i] for i in range(7)),P([]))-v[14]*f)/center[14]
            out.append(f)
        return out[1:]
    for y in (Q(29,50),Q(13,20),Q(7,10)):
        t=p(y)/n(y); j=-1/t; dn=n(y)*delta(y)
        v4=-4*(H[0][1](y)*G(y)-H[0][2](y)*H[1][2](y))/(G(y)*dn**3*t**3)
        v1=-W[0](y)/(dn*t)-(3*B/2-1)*v4
        v2=-W[1](y)/(dn*t)-3*A*v4/2+j*j/Q0
        x=evalpoly(C,y).coeffs()[:7]+[r,l,k]+[at(T,i)(y) for i in (0,1,2,4)]
        x+=[Q0,j,Q(0),Q(0),4*j,v1,v2,v4,Q(0),Q(0),Q(0)]
        for th in ([0,0,0],[1,0,0],[0,2,3],[5,-1,7]):
            original_gates(x[:22]+th,-3,7)
        actual=raw_gate(x);ss=evalpoly(S,y)
        ss[1]-=j;ss[0]+=2*j
        assert (actual-ss**2).degree()<=15 and (actual-ss**2)[15]==K+j
        diffs=[diff(x,[Q(int(i==l0)) for i in range(25)])[0] for l0 in range(25)]
        J=Mat([[f[i] for i in high] for f in diffs])
        A0=Mat([u[:22] for u in J.tolist()[:22]])
        M0=Mat([u[:22] for u in J.tolist()[22:]])
        b0=Mat([[u[22]] for u in J.tolist()[:22]])
        assert A0.det()
        left=Mat([k0+[int(i==l0) for l0 in range(3)] for i,k0 in enumerate((-M0*A0.inv()).tolist())])
        co=Mat((-A0.inv()*b0).tolist()+[[1]])
        assert J*co==Mat(25,1) and left*J==Mat(3,23)
        trueco=[normal(X**i)(y)/delta(y) for i in high]
        shift={27:Q(1,3),29:Q(1,8),30:Q(-37,48)}  # change of eta normal when v4 moves
        assert [a-v4*shift.get(i,0) for i,a in zip(high,trueco)]==[u[0] for u in co.tolist()]
        scaled=Mat([[V[i][k0](y)/dn for k0 in (19,20,21)] for i in range(3)])*left
        assert [u[:19]+u[22:] for u in scaled.tolist()]==[[q(y)/dn for q in v] for v in V]
        def form(v):
            d1,d2=diff(x,v)
            assert all(not d1[i] for i in high)
            return sum(d2[i]*co[l0,0] for l0,i in enumerate(high))
        vv=scaled.tolist()
        s2=[[Q(0)]*3 for _ in vv]
        for i in range(3):
            s2[i][i]=form(vv[i])
        for i,l0 in combinations(range(3),2):
            s2[i][l0]=s2[l0][i]=(form([a+b0 for a,b0 in zip(vv[i],vv[l0])])-s2[i][i]-s2[l0][l0])/2
        assert all(s2[i][l0]==H[i][l0](y)/(dn**3*t)+(v4*t*t/4 if {i,l0}=={0,1} else 0)
                   for i in range(3) for l0 in range(3))
        assert s2[0][1]*s2[2][2]==s2[0][2]*s2[1][2]
        assert all(Mat([u[:i] for u in s2[:i]]).det()>0 for i in (1,2,3))
        print('cross',y,'actual six products, 25 raw gradients, conormal, six quadratic directions and positivity verified')
