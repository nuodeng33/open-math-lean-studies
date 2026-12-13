"""J44S: common B/C graph, compact polar strips, signed endpoints. python-flint 0.9.0."""
import sys
from flint import fmpq as Q, fmpq_mat as Mat, fmpq_mpoly_ctx as Ct
if not __debug__: raise RuntimeError('assertions required')
def dot(a,b):return sum(z*t for z,t in zip(a,b))
def sq(a):return dot(a,a)
def plus(a,b):return [x+y for x,y in zip(a,b)]
def scale(t,a):return [t*x for x in a]
def sub(a,b):return plus(a,scale(-1,b))
def cross(a,b):
    x,y,z=a;i,j,k=b
    return [y*k-z*j,z*i-x*k,x*j-y*i]
def prod(a,b):return [a[0]*b[0]-dot(a[1:],b[1:]),*plus(plus(scale(a[0],b[1:]),scale(b[0],a[1:])),cross(a[1:],b[1:]))]
def det(A):
    if len(A)==1:return A[0][0]
    return sum((-1)**i*a*det([r[:i]+r[i+1:] for r in A[1:]]) for i,a in enumerate(A[0]) if a)
def checks():
    ctx=Ct.get(['z'+str(i) for i in range(16)])
    z=ctx.gens();h=list(z[:4]);l=list(z[4:8])
    V=z[8:11];U=z[11:14];t,r=z[14:]
    o=ctx.constant(1);zero=0*o
    b=prod([h[0],*scale(-1,h[1:])],l)[1:]
    assert sq(b)==sq(h)*sq(l)-dot(h,l)**2
    assert plus(scale(dot(h,l),h),prod(h,[0,*b]))==scale(sq(h),l)
    assert det([h]+[prod(h,[0]+[int(i==j) for i in range(3)]) for j in range(3)])==sq(h)**2
    W=plus(U,scale(t*r,V))
    assert sq(W)==sq(U)+t*t*r*r*sq(V)+2*t*r*dot(U,V)
    assert dot(W,V)==dot(U,V)+t*r*sq(V)
    xi=[0,0,o]
    num=scale(t*r,sub(scale(sq(V),xi),scale(V[2],V)))
    assert dot(num,V)==0 and plus(num,scale(t*r*V[2],V))==scale(t*r*sq(V),xi)
    I=[[o*int(i==j) for j in range(3)] for i in range(3)]
    assert det([[*V,zero]]+[[*I[i],t*V[i]] for i in range(3)])==t*sq(V)
    assert det([list(V),*I[:2]])==V[2]
    assert (sq(U)+r*r*t*t*sq(V))*(sq(U)+sq(V))-(sq(U)-r*t*sq(V))**2==sq(U)*sq(V)*(1+r*t)**2
    print("Quaternion normal and orientation; orthogonality, endpoint, and root determinant identities passed.")
def signs():
    # Differentiate the rational endpoint graph by a block Schur complement.
    for a in range(1,10):
        for r in (-1,1):
            V=[Q(a-4),Q(2*a+1),Q(3-2*a)]
            t=Q(1,3+a*a)
            d=scale(r*t,sub([0,0,sq(V)/V[2]],V))
            R=Mat([[a,2,-1],[3,-2,a],[1,a,4]])
            M=Mat([[a+1,1,2],[1,a*a-1,5],[2,3,1]])
            jac=Mat([[2,a,3],[1,3,a],[1,1,5]])
            dt=[Q(j+1,a*a+1) for j in range(3)]
            dU=[];Z=[]
            for j in range(3):
                v=[jac[i,j] for i in range(3)]
                du=plus(scale(dt[j]/t,d),scale(r*t,sub([0,0,(2*dot(v,V)*V[2]-sq(V)*v[2])/V[2]**2],v)))
                dU.append(du)
                Z.append([dot(d,v)]+[r*(dt[j]*V[i]+t*v[i]) for i in range(2)])
            Z=Mat(Z).transpose();A=Mat([V,[1,0,0],[0,1,0]])
            assert A*Mat(dU).transpose()==-Z
            B=Mat([[M[i,j] if j<3 else R[i,j-3] for j in range(6)] for i in range(3)]+[[Z[i,j] if j<3 else A[i,j-3] for j in range(6)] for i in range(3)])
            assert B.det()==V[2]*(M+R*Mat(dU).transpose()).det()!=0
    print("18 two-sided rational endpoint Schur checks passed.")
checks();signs()
# Raw bridges from J44P; independently reread both upstream ordered functions under --cross.
tags=[3,*range(5,31)]
E=(0,1,2,4)
if '--cross' in sys.argv:
    import a_orientation as ao, tail_signs as old
def c(F,i):
    return ctx.from_dict({e[:-1]+(0,):v for e,v in F.to_dict().items() if e[-1]==i})
def modE(F):
    return ctx.from_dict({e:v for e,v in F.to_dict().items() if e[-1] not in E})
def lead(F,i):
    assert max(e[-1] for e in F.monoms())==i and c(F,i)==1
def raw(key,g):
    assert c(g,32)==1 and not c(g,31)
    if '--cross' not in sys.argv:return
    v=[Q(i*i+2*i-3,37) for i in range(1,28)]
    if key=='A':
        a=[ao.QQ(int(t.p),int(t.q)) for t in v]+[ao.QQ(0)]*4
        y=[Q(z.numerator,z.denominator) for z in ao.ordered(a)[0]]
    else:
        a=v+[Q(0)]*4
        y=old.b_output(a) if key=='B' else old.output(a,-1)
    assert len(y)==33 and all(c(g,i)(*v,Q(0))==y[i] for i in tags+[31,32])
names='A B chi d f t6 t5 t3 alpha beta omega gamma v8 v6 v5 v4 v3 v2 v1 v0 q j n4 n2 n1 r s X'.split()
ctx=Ct.get(names,ordering='lex')
A,B,chi,d,f,t6,t5,t3,al,be,o,gam,v8,v6,v5,v4,v3,v2,v1,v0,q,j,n4,n2,n1,r,s,X=ctx.gens()
D=X**8+A*X**6+B*X**5+chi*X**3
T=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7+t6*X**6+t5*X**5+t3*X**3
M=(T+o*D)*(X**4+al*X**2+be*X)+gam*T+v8*X**8+v6*X**6+v5*X**5+v4*X**4+v3*X**3+v2*X**2+v1*X+v0
N=q*T+j*D+n4*X**4+n2*X**2+n1*X
Y=M**2-N**2+r*T+s*D
a=v1+n1;b=v2+n2
P=M+N-a*X-b*X**2-v0
assert not any(c(P,i) for i in (0,1,2))
Z=[X**4,D,T]
h1,h2=2*v1,2*v2
u=-2*(n4*X**4+j*D+q*T)
K=(r-2*v0*q)*T+(s-2*v0*j)*D+2*v0*P
red=P**2+K+h1*P*X+h2*P*X**2+(P+a*X+b*X**2)*u+(a*h2+b*h1-2*a*b)*X**3
assert not modE(Y-red)
for w,i in zip(Z,(5,9,13)):
    lead(X*w,i)
assert c(Y-M**2,15).subs({20:0})==0
assert not any(c(Y-M**2,i).subs({20:0}) for i in range(17,33))
raw('A',red)
print('A: shifted readout, relaxed pivots 5,9,13 and forced raw q nonzero at nonzero R15.')
ctx=Ct.get(['s'+str(i) for i in range(27)]+['X'],ordering='lex')
v=ctx.gens();X=v[27]
A,B,c4,chi,c2,c1,c0,d,f=v[:9]
D=X**8+A*X**6+B*X**5+c4*X**4+chi*X**3+c2*X**2+c1*X+c0
M=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7
M+=sum(k*X**i for k,i in zip(v[9:17],(8,6,5,4,3,2,1,0)))
q,u4,u2,u1=v[17:21]
Z=[D,X**4,X**2,X]
U=q*D+u4*X**4+u2*X**2+u1*X
Ve=v[22]*X**4+v[23]*X**2+v[24]*X
V=Ve+v[25]
beta=v[26]
for key in 'BC':
    u0=v[21] if key=='B' else 0*X
    W=U+u0
    gamma=c(M+W,0)
    P=M+W-gamma
    assert not c(P,0)
    h=-2*U
    g=D*P**2
    if key=='B':
        Y=D*(M*M-W*W)+V*(M+W)+beta*D
        K=(2*gamma-2*u0)*D*P+v[25]*P+(gamma**2-2*gamma*u0+beta)*D
        red=g+K+D*(P+gamma)*h+P*Ve
    else:
        Y=D*(M*M-W*W+v[21]*D+V)+beta*M
        K=2*gamma*D*P+beta*P+(gamma**2+v[25]-beta*q)*D
        red=g+K+D*P*h+D*(gamma*h+v[21]*D+Ve)
    assert not modE(Y-red)
    raw(key,red)
    raw(key,red)
for F,Zs,deg in ((D,Z,(16,12,10,9)),(P,Z[1:],(16,14,13))):
    for w,i in zip(Zs,deg):lead(w*F,i)
print("B/C: shared relaxed columns, both ordered readouts and separate monic pivots passed.")
if '--cross' in sys.argv: print("Pinned raw graph cross: all 3 x (27 slots plus degrees 31,32) passed.")
