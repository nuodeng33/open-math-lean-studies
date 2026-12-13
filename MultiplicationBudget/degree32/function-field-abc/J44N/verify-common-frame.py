"""J44N. Shared incidence and angular test. python-flint 0.9.0."""
import sys
from flint import fmpq as Q, fmpq_mpoly_ctx as CT, fmpq_mat as Mat, fmpq_poly as Poly
if not __debug__: raise RuntimeError("enable assertions")

def frame():
    C=CT.get('X Y Z U f0 f3 da db k dk v b'.split())
    x,y,z,u,f0,f3,da,db,k,dk,v,b=C.gens()
    # Coordinates X,Y,Z,U in e,e1,e2,n. Derivatives of e,n in the two angles.
    dx=y*da+z*db-f0
    du=-z*da-y*db-f3
    assert du-k*dx-x*dk == -((f3-k*f0)+x*dk)-y*(k*da+db)-z*(da+k*db)
    assert (x*x+u*u)*(1+k*k)==(u-k*x)**2+(x+k*u)**2
    # Full determinant and the two scalar witnesses on the intermediate rank-one cone.
    assert x*u-y*z == k*x*x-y*z+x*(u-k*x)
    assert (x+v)*(u+k*v)-y*z == x*u-y*z+v*(u+k*x)+k*v*v
    assert (x+v)**2+(u+k*v)**2==x*x+u*u+2*v*(x+k*u)+v*v*(1+k*k)
    print('Moving frame: mixed jet, signed angular work and exact orthogonal distance passed.')

def cone():
    C=CT.get('x y z a b q w c d da db dq t'.split())
    x,y,z,a,b,q,w,c,d,da,db,dq,t=C.gens()
    A=2*(x-a)/3
    B=2*(y-b)/3
    chi=5*A*B/2-A*y-B*x+2*z/3
    h=chi-A*b-B*a+2*a*b
    U=2*a-A; V=2*b-B
    X=c-(A-a)*w; Y=d-(B-b)*w
    sig=V*X+U*Y-h*w
    T6,T5,T3=-X,-Y,chi*w-b*c-a*d
    dot=T3-(5*B/2-y)*T6-(5*A/2-x)*T5
    assert dot==-sig
    def det(v,r,s,e):return 2*v*(e+y*r+x*s-2*z*v/3)/5-r*s
    assert not det(1,A,B,chi)
    assert det(1,A+t*T6,B+t*T5,chi+t*T3)==-2*t*sig/5-t*t*T6*T5
    assert T3-(5*B/2-y)*T6-(5*A/2-x)*T5==-sig
    # General auxiliary identity before any sign assumptions.
    assert sig**2 - (2*U*V-h)*(2*X*Y-h*w*w) == (V*X-U*Y)**2 + 2*h*(X-U*w)*(Y-V*w)
    assert h==2*(z-3*x*y/4)/3+5*(x-4*a)*(y-4*b)/18
    dh=h.derivative(3)*da+h.derivative(4)*db
    omega=h*dq+q*((2*b-B)*da+(2*a-A)*db)
    assert omega==h*dq+3*q*dh/5
    assert 5*q**4*h**2*omega==5*q**4*h**3*dq+3*q**5*h**2*dh
    print('Common split cone, C polar pivot and B/C first integral passed.')

frame()
cone()
tags=[3,*range(5,31)]
E=(0,1,2,4)
if '--cross' in sys.argv:
    import a_orientation as ao, tail_signs as old
def c(F,i):
    return ctx.from_dict({e[:-1]+(0,):v for e,v in F.to_dict().items() if e[-1]==i})
def cross(key,g):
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

def moments(F,m):
    # log(F/X^m) in X^{-1} through order nine.
    f=[c(F,m-i) for i in range(10)]
    assert f[0]==1 and not f[1]
    L=[0*f[0]]
    for i in range(1,10):
        L.append(f[i]-sum(k*L[k]*f[i-k] for k in range(1,i))/Q(i))
    return L

def tangent(tag,Y,F,G,D,z,a,b):
    ys=[c(Y,i) for i in tags]
    ys4=[8,6,5,3]
    theta=[2*a*b*z,-b*z,-a*z,z]
    dvec=[c(D,i) for i in ys4]
    mm=16 if tag=='A' else 12
    lf,lg=moments(F,mm),moments(G,mm)
    lam=[(f-g)/2 for f,g in zip(lf,lg)]
    assert all(not lam[i+1] for i in E)
    assert [lam[i+1] for i in ys4]==theta
    cross(tag,Y)
    for tt in range(2):
        pp=[Q(i*i+7*i+15,tt+3)+tt*i for i in range(1,28)]+[Q(0)]
        def ev(f):return f(*pp) if f else Q(0)
        der=lambda f:[ev(f.derivative(i)) for i in range(27)]
        J=Mat([der(f) for f in ys])
        inv=J.inv()
        def low(ff):
            Z=Mat([der(f) for f in ff])*inv
            return Mat([[Z[i,tags.index(j)] for j in ys4] for i in range(len(ff))])
        C=low(theta)
        S=low(dvec)
        Dval=Mat([[ev(f) for f in dvec]])
        sigma=Dval*C
        curl=S.transpose()*C-C.transpose()*S
        def triple(idx):
            return sum(sigma[0,idx[i]]*curl[idx[(i+1)%3],idx[(i+2)%3]] for i in range(3))
        twist=[triple(idx) for idx in [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]]
        if tag=='A':
            assert C.rank()==S.rank()==3 and any(twist)
        else:
            assert C.rank()==(3 if tag=='B' else 2) and S.rank()==2 and not any(twist)
        if tag=='A':
            # Frozen Y partials of half log ratio along the four low jets.
            toP=lambda p,m:Poly([ev(c(p,i)) for i in range(m+1)])
            yy=toP(Y,32)
            def row(T):
                f=toP(T,16)
                R=yy%f
                return Mat([[(R*toP(T.derivative(k),16)%f)[15] for k in range(27)]])
            grad=(row(F)-row(G))*inv/2
            assert all(grad[0,tags.index(i)]==(ev(s)-ev(r*j)/ev(z))*sigma[0,k] for k,i in enumerate(ys4))
        print(tag,tt,'rank(theta,D)=',C.rank(),S.rank(),'sigma wedge d sigma != 0:',any(twist))

names='A B chi d f t6 t5 t3 alpha beta omega gamma v8 v6 v5 v4 v3 v2 v1 v0 q j n4 n2 n1 r s X'.split()
ctx=CT.get(names,ordering='lex')
A,B,chi,d,f,t6,t5,t3,al,be,o,gam,v8,v6,v5,v4,v3,v2,v1,v0,q,j,n4,n2,n1,r,s,X=ctx.gens()
D=X**8+A*X**6+B*X**5+chi*X**3
T=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7+t6*X**6+t5*X**5+t3*X**3
M=(T+o*D)*(X**4+al*X**2+be*X)+gam*T+v8*X**8+v6*X**6+v5*X**5+v4*X**4+v3*X**3+v2*X**2+v1*X+v0
N=q*T+j*D+n4*X**4+n2*X**2+n1*X
Y=M**2-N**2+r*T+s*D

tangent("A",Y,M+N,M-N,D,q,al,be)
ctx=CT.get(['s'+str(i) for i in range(27)]+['X'],ordering='lex')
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
    if key=='B':
        Y=D*(M*M-W*W)+V*(M+W)+beta*D
    else:
        Y=D*(M*M-W*W+v[21]*D+V)+beta*M
    tangent(key,Y,M+W,M-W,D,q,d-A,f-B)
print('Universal half-log moments and raw A differential at both exact jets passed.')
if '--cross' in sys.argv:print('All three ordered raw 27-slot upstream comparisons passed.')
