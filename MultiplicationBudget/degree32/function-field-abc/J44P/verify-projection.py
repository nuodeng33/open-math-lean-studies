"""Ordered charts, full symbolic readout elimination, comparison with pinned raw outputs."""
import sys
from flint import fmpq as Q, fmpq_mpoly_ctx as CT
if not __debug__: raise RuntimeError('enable assertions')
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
names='A B chi d f t6 t5 t3 alpha beta omega gamma v8 v6 v5 v4 v3 v2 v1 v0 q j n4 n2 n1 r s X'.split()
ctx=CT.get(names,ordering='lex')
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
assert not modE(Y-(P**2+2*b*P*X**2+K+h1*(P*X+b*X**3)+(h2-2*b)*(P*X**2+a*X**3)+(P+b*X**2+a*X)*u))
cols=[T,D,P,P*X,P*X**2]+[w*z for w in (P,X,X**2) for z in Z]+[X**3]
pv=[12,8,16,17,18,20,24,28,5,9,13,6,10,14,3]
assert len(set(pv))==len(cols)==15
for v,i in zip(cols,pv):lead(v,i)
cross('A',red)
print('A: raw=15-slab=pencil mod E; 15 distinct monic pivots.')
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
    cross(key,red)
    cols=[D*P,P,D]+[P*w for w in Z[1:]]+[D*(P+gamma)*w for w in Z]
    pv=[20,12,8,16,14,13,28,24,22,21]
    assert len(set(pv))==len(cols)==10
    for w,i in zip(cols,pv):lead(w,i)
    cols=[D*P,D]+[D*P*w for w in Z]+[D*w for w in Z]
    pv=[20,8,28,24,22,21,16,12,10,9]
    assert len(set(pv))==len(cols)==10
    for w,i in zip(cols,pv):lead(w,i)
    Q0=P-D*(X**4+(d-A)*X**2+(f-B)*X)
    rem=modE(Q0-c(Q0,8)*D)
    assert rem==sum(c(rem,i)*X**i for i in (6,5,3))
    for i,j in zip((6,5,3),(10,11,13)):
        assert c(rem,i).derivative(j)==1
    hp=chi+2*d*f-3*A*f-3*B*d+4*A*B
    L=P*X**4-D**2+(2*A-d)*P*X**2+(2*B-f)*P*X
    L-=c(L,12)*D*X**4
    assert c(L,11)==-hp and max(e[-1] for e in L.monoms())==11
    print(key+': raw=common slab mod E; 10 monic pivots, low residual and slot 11 OK.')
if '--cross' in sys.argv:print('Cross: 3 upstream ordered maps, 27 target slots plus degrees 31,32 each.')
