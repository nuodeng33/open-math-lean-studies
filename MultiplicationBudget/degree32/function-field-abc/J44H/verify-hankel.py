"""Exact polar identities for the three ordered charts + inertia test. python-flint 0.9.0."""
import sys
from math import comb
from flint import fmpq as Q, fmpq_mpoly_ctx as CT, fmpq_mat as Mat
if not __debug__: raise RuntimeError("enable assertions")
if '--cross' in sys.argv:
    import a_orientation as ao, tail_signs as bc
E=(0,1,2,4)
idx=[3,*range(5,31)]
ctx=CT.get(['s'+str(i) for i in range(27)]+['X'],ordering='lex')
v=ctx.gens(); X=v[27]
def project(F):
    return ctx.from_dict({m:x for m,x in F.to_dict().items() if m[-1] in idx})
def test(F):
    assert not project(F)
def cross(key,F,vals):
    if '--cross' not in sys.argv:return
    u=vals+[Q(0)]*4
    if key=='A':
        z=[ao.QQ(int(c.p),int(c.q)) for c in u]
        y=[Q(l.numerator,l.denominator) for l in ao.ordered(z)[0]]
    else:y=bc.b_output(u) if key=='B' else bc.output(u,-1)
    assert len(y)==33 and y[31]==0 and y[32]==1
    point=vals+[Q(0)]
    coeff=[Q(0)]*33
    for ex,b in F.to_dict().items():
        for i,e in enumerate(ex[:-1]):
            if e:b*=point[i]**e
        coeff[ex[-1]]+=b
    assert all(coeff[i]==y[i] for i in idx+[31,32])
vals=[Q(i*i+2*i-3,37) for i in range(1,28)]
A,B,c,d,f,t6,t5,t3,al,be,o,gam,v8,v6,v5,v4,v3,v2,v1,v0,q,j,n4,n2,n1,r,s=v[:27]
D=X**8+A*X**6+B*X**5+c*X**3
T=X**12+d*X**10+f*X**9+(c+A*f+B*d-2*A*B)*X**7+t6*X**6+t5*X**5+t3*X**3
M=(T+o*D)*(X**4+al*X**2+be*X)+gam*T+v8*X**8+v6*X**6+v5*X**5+v4*X**4+v3*X**3+v2*X**2+v1*X+v0
N=q*T+j*D+n4*X**4+n2*X**2+n1*X
Y=M**2-N**2+r*T+s*D
J=Y.derivative
N0=N-n1*X
# formal k != 0, squared scaling k^2=1-v; clear (2k)^2
k=v[0]; aa=v[1]; bb=v[2]
test(4*k**2*N**2-(2*k**2*N0+(2*n1-bb)*X-aa)**2-4*k**2*((1-k**2)*N0**2+(aa+bb*X)*N0))
test(N0**2+2*n1*X*N0-N**2)
test(N-q*J(25)-j*J(26))
for i,k in [(24,1),(23,2),(22,4)]:test(2*N*X**k+J(i))
test(2*N**2+sum(v[i]*J(i) for i in range(20,25)))
cross('A',Y,vals)
print('A: half-difference orthogonality and nullity identities OK')
A,B,c4,c,c2,c1,c0,d,f=v[:9]
D=X**8+A*X**6+B*X**5+c4*X**4+c*X**3+c2*X**2+c1*X+c0
M=X**12+d*X**10+f*X**9+(c+A*f+B*d-2*A*B)*X**7
M+=sum(z*X**k for z,k in zip(v[9:17],(8,6,5,4,3,2,1,0)))
q,u4,u2,u1=v[17:21]
U=q*D+u4*X**4+u2*X**2+u1*X
V=v[22]*X**4+v[23]*X**2+v[24]*X+v[25]
Y=D*(M**2-U**2+v[21]*D+V)+v[26]*M
J=Y.derivative
for i,k in [(25,0),(24,1),(23,2),(22,4)]:test(J(i)-D*X**k)
test(J(21)-D**2)
test(D*((v[21]+k)*D+(V+aa+bb*X))-D*(v[21]*D+V)-k*D**2-(aa+bb*X)*D)
test((D-c0)**2-J(21)+2*c0*J(25))
cross('C',Y,vals)
print('C: octic orthogonality and nullity identities OK')
# B uses independent first factor P and second-minus-first coefficients.
# Substitute into the identities only after differentiation.
P=M; h=q
u=u4*X**4+u2*X**2+u1*X+v[21]
W=P+h*D+u
Y=D*P*W+V*P+v[26]*D
J=Y.derivative
for i,k in [(25,0),(24,1),(23,2),(22,4)]:test(J(i)-P*X**k)
test((D+k)*P*(W-h*k)+(V-k*u+h*k**2+aa+bb*X)*P+v[26]*(D+k)-Y-k*P**2-(aa+bb*X)*P)
test(J(21)-D*P)
test(J(6)-P*W-h*D*P)
test((P-v[16])**2-J(6)+2*h*J(21)+sum(v[17+i]*J(21+i) for i in range(1,5))+2*v[16]*J(25))
# Evaluate new chart at the image of the rational raw input.
if '--cross' in sys.argv:
    base=vals[:]
    Uraw=U+v[21]
    for i,k in zip(range(9,17),(8,6,5,4,3,2,1,0)):
        z=ctx.from_dict({m[:-1]+(0,):b for m,b in Uraw.to_dict().items() if m[-1]==k})
        base[i]+=z(*vals,Q(0))
    for i in range(17,22):base[i]=-2*vals[i]
    # Here Y is written in NEW variables; compare with the raw input to bc.
    z=ctx.from_dict(Y.to_dict())
    coeff=[Q(0)]*33
    for m,b in z.to_dict().items():
        for i,e in enumerate(m[:-1]):
            if e:b*=base[i]**e
        coeff[m[-1]]+=b
    y=bc.b_output(vals+[Q(0)]*4)
    assert all(coeff[i]==y[i] for i in idx+[31,32])
print('B: independent P-coordinate polar identities OK')
# Explicit forbidden polar, integer leading minors and inertia.
fib=[0,1]
for i in range(2,32):fib.append(fib[-1]+fib[-2])
lam=[0]+[(comb(k,k//2)//(k//2+1) if k%2==0 else 0)-fib[k-1] for k in range(1,31)]
assert all(lam[k]==0 for k in E)
def minors(ls):return [Mat([[lam[a+b] for a in ls[:k]] for b in ls[:k]]).det() for k in range(1,len(ls)+1)]
def inertia(ls):
    z=minors(ls)
    assert all(z)
    n=sum((a>0)!=(b>0) for a,b in zip([1]+z,z))
    return len(ls)-n,n
for m in (8,12):
    ls=[4,1,2,3,0]+[k for k in range(5,m+1) if k!=m-1]
    assert len(ls)==m
    print('V'+str(m)+' leading minors:',minors(ls))
    assert inertia(ls)==(m-2,2)
    print('V'+str(m)+' inertia:',inertia(ls))
# Every quotient representative may be shifted by a linear polynomial.
for R in (X**12+q*X**6+n4*X**2,X**8+c*X**3):
    g=aa+bb*X
    test((R-g)**2-R**2+2*g*R)
    test((R-g)-R)
    test(X*(R-g)-X*R)
print('one-sided A and two-sided B,C translations; linear remainders OK')
# Kernel of reduction modulo X^2-X-1 inside V12.
basis=[]
for i in range(10):
    p=[0]*13
    for s in ([i] if i<9 else [9,10]):
        for j,a in enumerate((-1,-1,1)):p[s+j]+=a
    assert p[11]==0
    basis.append(p)
B=Mat(basis)
G=B*B.transpose()
H=B*Mat([[lam[i+j] for i in range(13)] for j in range(13)])*B.transpose()
piv=[Mat([[H[i,j] for i in range(k)] for j in range(k)]).det() for k in range(1,11)]
assert all(x>0 for x in piv)
tr=sum((H.inv()*G)[i,i] for i in range(10))
eta2=1/(13*sum(r*r for r in lam[:25])*tr**2)
assert 0<eta2<1
print('divisible-by-q leading minors:',piv)
print('trace bound:',tr,'; eta^2 >=',eta2)
print('cross:', '--cross' in sys.argv)
