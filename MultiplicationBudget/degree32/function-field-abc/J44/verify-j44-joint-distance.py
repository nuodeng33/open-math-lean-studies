import sys
from pathlib import Path
from flint import fmpq as Q, fmpq_mpoly_ctx as CT, fmpq_mat as Mat
if not __debug__: raise RuntimeError('enable assertions')
tags=[i for i in range(31) if i not in (0,1,2,4)]
def amap():
    names='A B chi d f t6 t5 t3 a b omega alpha v8 v6 v5 v4 v3 v2 v1 v0 q j n4 n2 n1 r12 r8'.split()
    ctx=CT.get(names+['X'],ordering='lex')
    A,B,chi,d,f,t6,t5,t3,a,b,omega,alpha,v8,v6,v5,v4,v3,v2,v1,v0,q,j,n4,n2,n1,r12,r8,X=ctx.gens()
    C=X**8+A*X**6+B*X**5+chi*X**3
    T=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7+t6*X**6+t5*X**5+t3*X**3
    e=X**4+a*X**2+b*X
    M=(T+omega*C)*e+alpha*T+v8*X**8+v6*X**6+v5*X**5+v4*X**4+v3*X**3+v2*X**2+v1*X+v0
    N=q*T+j*C+n4*X**4+n2*X**2+n1*X
    Y=M**2-N**2+r12*T+r8*C
    hp=chi-A*(f-B)-B*(d-A)+2*(d-A)*(f-B)
    hl=chi-A*b-B*a+2*a*b
    rx=CT.get(names,ordering='lex')
    def coeff(P,i=0):
        return rx.from_dict({m[:-1]:v for m,v in P.to_dict().items() if m[-1]==i})
    assert not coeff(Y,31) and coeff(Y,32)==1
    F=[coeff(Y,i) for i in tags]
    guards=[coeff(g) for g in (hp,hl,q,b)]
    return F,guards
def bcmap(key):
    ctx=CT.get(['s'+str(i) for i in range(27)]+['X'],ordering='lex')
    s=ctx.gens()
    X=s[27]
    A,B,c4,chi,c2,c1,c0,d,f=s[:9]
    C=X**8+A*X**6+B*X**5+c4*X**4+chi*X**3+c2*X**2+c1*X+c0
    M=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7
    M+=sum(t*X**i for t,i in zip(s[9:17],(8,6,5,4,3,2,1,0)))
    q,u4,u2,u1=s[17:21]
    U=q*C+u4*X**4+u2*X**2+u1*X
    V=s[22]*X**4+s[23]*X**2+s[24]*X+s[25]
    if key=='B':
        U+=s[21]
        Y=C*(M*M-U*U)+V*(M+U)+s[26]*C
    else:
        assert key=='C'
        Y=C*(M*M-U*U+s[21]*C+V)+s[26]*M
    hp=chi-A*(f-B)-B*(d-A)+2*(d-A)*(f-B)
    rx=CT.get(['s'+str(i) for i in range(27)],ordering='lex')
    def coeff(P,i=0):
        return rx.from_dict({m[:-1]:v for m,v in P.to_dict().items() if m[-1]==i})
    assert not coeff(Y,31) and coeff(Y,32)==1
    return [coeff(Y,i) for i in tags],[coeff(g) for g in (hp,q,B)]

def cross(key,v,D):
    # Evaluate upstream ordered charts without any elimination formula.
    def raw(u):
        if key=='A':
            a=[ao.QQ(int(z.p),int(z.q)) for z in u]+[ao.QQ(0)]*4
            return [Q(z.numerator,z.denominator) for z in ao.ordered(a)[0]]
        a=u+[Q(0)]*4
        return old.b_output(a) if key=='B' else old.output(a,-1)
    y=raw(v)
    assert len(y)==33 and y[32]==1 and y[31]==0
    assert [y[i] for i in tags]==[g(*v) for g in F]
    for i in range(27):
        ans=[Q(0)]*27
        for j,r in ((1,45),(2,-9),(3,1)):
            p=v[:];q=v[:]
            p[i]+=j;q[i]-=j
            yp=raw(p);ym=raw(q)
            ans=[oldval+r*(yp[l]-ym[l]) for oldval,l in zip(ans,tags)]
        assert all(a==60*D[l,i] for l,a in enumerate(ans))

if '--cross' in sys.argv:
    import a_orientation as ao
    import tail_signs as old


def source_weights(k):
    if k=='A':return [2,3,5,2,3,6,7,9,2,3,4,4,8,10,11,12,13,14,15,16,4,8,12,14,15,20,24]
    common=[2,3,4,5,6,7,8,2,3,4,6,7,8,9,10,11,12,4,8,10,11]
    return common+([12,16,18,19,20,24] if k=='B' else [16,20,22,23,24,20])
assert tags==[3,*range(5,31)]

from math import prod,lcm,comb
R={'A':[6,6,6,6,6,3,3,3,6,6,6,6,2,2,2,2,2,2,2,2,6,3,2,2,2,2,2],
   'B':[6,6,4,4,4,4,4,5,5,3,3,3,3,3,3,3,3,8,3,3,3,3,2,2,2,2,2],
   'C':[6,6,4,4,4,4,4,5,5,3,3,3,3,3,3,3,3,8,3,3,3,2,2,2,2,2,2]}
forms={}
for key in 'ABC':
    F,guards=amap() if key=='A' else bcmap(key)
    forms[key]=F
    assert len(F)==len(R[key])==len(tags)==27
    d=[2*r for r in R[key]]
    D=lcm(*d)
    w=[D//s for s in d]
    W=source_weights(key)
    assert all(2*sum(a*b for a,b in zip(w,e))<=D for g in F for e in g.monoms())
    assert all(sum(a*b for a,b in zip(W,e))==32-i for i,g in zip(tags,F) for e in g.monoms())
    N=prod(s-1 for s in d)
    assert N*prod(w)==prod(D-e for e in w)
    v=[Q(i*i+1,37) for i in range(1,28)]
    J=Mat([[g.derivative(i)(*v) for i in range(27)] for g in F])
    assert J.det() and all(g(*v) for g in guards)
    if '--cross' in sys.argv:cross(key,v,J)
    print(key,'D',D,'N',N,'full rank and guards; weights OK')
if '--cross' in sys.argv: print('Cross: 3 ordered outputs and 81 exact derivative columns OK.')
assert sum(comb(k+2,2) for k in range(2,28))==4056
assert 28*27+28==784
print('Contacts k=2..27: 4056 unordered chart patterns, at most 784 variables each.')

# Symbolic identities in all variables; use only the displayed parameter charts.
ctx=CT.get('A B d f omega q j v s l p4 p3 p2 p1 p0 r z V4 V2 V1 V0 c4 c2 c1 c0 X'.split(),ordering='lex')
A,B,d,f,o,q,j,v,s,l,p4,p3,p2,p1,p0,r,z,V4,V2,V1,V0,c4,c2,c1,c0,X=ctx.gens()
Z=0*X
def c(P,i):
    return ctx.from_dict({e[:-1]+(0,):a for e,a in P.to_dict().items() if e[-1]==i})
def test(k,U,Y):
    assert len(U)==27 and c(Y,32)==1 and not c(Y,31)
    assert all(not e[-1] for g in U for e in (g+Z).monoms())
    for i,g in zip(tags,forms[k]):
        assert g.compose(*(h+Z for h in U))==c(Y,i),(k,i)
chi=2*d*f-A*f-B*d+2*A*B
C=X**8+A*X**6+B*X**5+chi*X**3
ts=[f**2-d**3+o*(2*d-A),d*d*f+o*(2*f-B),f**3-2*d**3*f+o*(6*d*f-chi)]
T=X**12+d*X**10+f*X**9+2*d*f*X**7+ts[0]*X**6+ts[1]*X**5+ts[2]*X**3
L=(T+o*C)*(X**4-d*X**2-f*X)+(d*d-o)*T
vs=[8,6,5,4,3,2,1,0]
assert L==X**16+sum(c(L,i)*X**i for i in vs)
def zero_o(g):return g.subs({'omega':0})
base=[A,B,chi,d,f]+ts+[-d,-f,o]
for H in [p4*X**4,p3*X**3]:
    S=X**16+H+p2*X**2+p1*X+p0
    U=list(map(zero_o,base))+[d*d]+[c(S-zero_o(L),i) for i in vs]+[0,0,v,s,l,r,z]
    D=S*S-(v*X**4+s*X**2+l*X)**2+r*zero_o(T)+z*C
    test('A',U,D)
    assert [c(D,i) for i in (12,10,9,7)]==[r,r*d,r*f,2*r*d*f]
    assert [c(D-S*S-r*zero_o(T),i) for i in (8,6,5,3)]==[z-v*v,z*A-2*v*s,z*B-2*v*l,z*chi-2*s*l]
# Test last bilinear solve, cleared of z.
AA,BB=c2+2*v*s,c1+2*v*l
last=2*d*f*z*z-AA*f*z-BB*d*z+2*AA*BB-2*z*s*l
assert last.derivative('s').derivative('l')==8*v*v-2*z
print('A backbone and both low rank-one sheets OK.')
N=q*T+j*C+v*X**4+s*X**2+l*X
U=base+[d*d-o+q]+[c(X**16+j*C+v*X**4+s*X**2+l*X+p0-L,i) for i in vs]+[q,j,v,s,l,-2*p0*q,-2*p0*j]
D=X**32+2*X**16*(N+p0)
test('A',U,D)
assert [c(D,i) for i in (28,26,25,23)]==[2*q,2*q*d,2*q*f,4*q*d*f]
h=j-q*o
P=c(N,6)-q*(f*f-d**3)-2*j*d
Q1=c(N,5)-q*d*d*f-2*j*f
R1=c(N,3)-q*(f**3-2*d**3*f)-6*j*d*f
assert P==h*(A-2*d) and Q1==h*(B-2*f)
assert (R1-3*f*P-3*d*Q1)*h==2*P*Q1
print('A high rank-one sheet and pivot reconstruction OK.')
V=V4*X**4+V2*X**2+V1*X+V0
U=[0]*9+[q,0,0,p4,0,p2,p1,p0]+[-q,-p4,-p2,-p1,-p0,V4,V2,V1,V0,r]
D=X**32+2*X**20*(q*X**8+p4*X**4+p2*X**2+p1*X+p0)+X**12*V+r*X**8
test('B',U,D)
U=[0]*14+[p2,p1,p0]+[0,0,1,l,r,V4,V2,V1,V0,0]
D=X**8*((X**12+p2*X**2+p1*X+p0)**2-(X**2+l*X)**2+r*X**8+V)
test('C',U,D)
assert c(D,11)==2*p2*p1-2*l
U=[A,B,c4,2*A*B,c2,c1,c0]+[0]*20
D=X**24*(X**8+A*X**6+B*X**5+c4*X**4+2*A*B*X**3+c2*X**2+c1*X+c0)
for key in 'BC':test(key,U,D)
print('B, C and shared high sheets OK.')
blocks=[[30,29],[27],[15],[25,23,24,22,21,20,19,18,17,16],
        [28,26,25,24],[28,24,22,21,20,16,14,13,12,8],
        [22,21,20,16,12,11,10,9,8],[20,18,17,16,8,6,5,3,9,7]]
assert set(tags)==set().union(*map(set,blocks))
# Distance to the two scaled rank-one cones; a,b free and t finite.
u,w,x,a,b,t=A,B,d,f,q,j
g=(4+t**2)*(1+t**2)
err=(u-a)**2+(v-b)**2+(w-t*a*Q(1,2))**2+(x-t*b)**2
energy=u*u+v*v+w*w+x*x
assert g*(err-energy)+(2*u+t*w)**2*(1+t**2)+(v+t*x)**2*(4+t**2)==(
    ((4+t**2)*a-2*(2*u+t*w))**2*(1+t**2)*Q(1,4)+((1+t**2)*b-v-t*x)**2*(4+t**2))
print('Scaled rank-one distance: two exact completed squares OK.')
print('Eight supporting blocks cover all 27 labels (axes/plane from J15/J18).')
print('Exact identities only; minimax candidates not enumerated.')
