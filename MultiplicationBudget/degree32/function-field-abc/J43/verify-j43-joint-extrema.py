"""J43. Check the three common lines and the high guards. Not a computation of D."""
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


for k,l in [('A',26),('B',26),('C',25)]:
    F,G=amap() if k=='A' else bcmap(k)
    x=F[0].context().gens()
    C3=x[2] if k=='A' else x[3]
    for j,p in zip(tags,F):
        assert p.derivative(l)=={8:1,6:x[0],5:x[1],3:C3}.get(j,0)
    assert not any(p.derivative(l) for p in G)
    assert not any(z.derivative(l) for z in [x[0],x[1],C3])
    print(k,'readout index',l,'all 27 slots; guards and slopes independent')
# Formal square roots with leading coefficient 1.
ctx=CT.get(['y'+str(j) for j in tags],ordering='lex')
ys=dict(zip(tags,ctx.gens()))
ys[29]=ctx.constant(1)
def sq(f,n):
    out=[ctx.constant(1)]
    for i in range(1,n+1):
        out.append((f(i)-sum(out[j]*out[i-j] for j in range(1,i)))*Q(1,2))
    return out
S=sq(lambda i:ys.get(32-i,ctx.constant(0)),16)
V=sq(lambda i:S[i],9)
def R(j): return ys[j]-sum(S[k]*S[32-j-k] for k in range(16-j,17))
L=(8,6,5,3)
idx=[tags.index(j) for j in L]
for j in L+(7,):
    assert all(R(j).derivative(i)==int(tags[i]==j) for i in idx)
G=S[3]*(S[5]-Q(3,4)*S[3]*S[2])*(-2*V[9])*R(15)
assert not any(G.derivative(i) for i in idx)
assert max(sum(e) for e in G.monoms())<=17
p={16:1,13:Q(1,2),11:1,7:1}
def y(j):return int(j==15)+sum(a*p.get(j-k,0) for k,a in p.items())
assert y(29)==1 and G(*[y(i) for i in tags])==Q(-65,128)
print('Exterior high product:',len(G),'monomials, degree',max(sum(e) for e in G.monoms()),'witness -65/128')
# Toy example: conic branch tangencies become singular only after including the poles.
R0=CT.get(['t','r','v','L'],ordering='lex')
t,r,v,h=R0.gens()
f=r**2-4*h*t;g=r**2-4*h*(1-t)
D=t*(1-t)*f*g
for a,F in [(t,f),(1-t,g)]:
    assert (2*a*v-r)**2-F==4*a*(a*v**2-r*v+h)
    end=0 if a==t else 1
    at=(end,0,0,1)
    assert F(*at)==0 and abs(F.derivative(0)(*at))==4
    assert all(D.derivative(i)(*at)==0 for i in [0,1])
print('Two-ended bounded gap toy model: branch alone smooth at each end; product singular.')
if '--cross' in sys.argv:
    import importlib.util, hashlib
    src=Path(importlib.util.find_spec('a_exterior').origin)
    assert hashlib.sha256(src.read_bytes()).hexdigest()=='1cb04d6adb73783431bf9862f19c97a10f8d7e5f85f720e3c64eed0b30d42f5d'
    import a_exterior
    print('Pinned upstream exterior replay complete.')
