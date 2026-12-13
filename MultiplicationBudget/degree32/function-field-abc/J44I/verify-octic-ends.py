"""Finite actual octic. python-flint 0.9.0, no floating point."""
import sys
from flint import fmpq as Q, fmpq_poly as Poly, fmpq_mpoly_ctx as CT
if not __debug__: raise RuntimeError("enable assertions")
cross='--cross' in sys.argv
if cross: import tail_signs as old
I=(3,*range(5,33))
def coef(F,i):
    return ctx.from_dict({e[:-1]+(0,):a for e,a in F.to_dict().items() if e[-1]==i})
def rem(F,D,n):
    for i in range(n,7,-1):
        F-=coef(F,i)*D*X**(i-8)
    return F
def proj(F):
    return [coef(F,i)-a*coef(F,8) for a,i in zip((A,B,d),(6,5,3))]
def posV(F):
    i=coef(F,8)
    return i*X**4+(coef(F,6)-k*i)*X**2+(coef(F,5)-l*i)*X
def resL(F):
    return coef(F,3)-k*coef(F,5)-l*coef(F,6)+2*k*l*coef(F,8)
def delta(T,F):
    a,b,c=T
    return (c-A*b-B*a)*coef(F,4)+b*coef(F,2)+a*coef(F,1)
def det(T):
    (a,b,c),(d,e,f),(g,h,i)=T
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

ctx=CT.get('A B d k l D4 D2 D1 D0 tau r6 r5 r4 r3 r2 r1 r0 q s c a b v4 v2 v1 lam X'.split())
A,B,d,k,l,C4,C2,C1,C0,tau,r6,r5,r4,r3,r2,r1,r0,q,s,c,a,b,v4,v2,v1,lam,X=ctx.gens()
D=X**8+A*X**6+B*X**5+C4*X**4+d*X**3+C2*X**2+C1*X+C0
L=X**4+k*X**2+l*X
Z=X**4+(A-k)*X**2+(B-l)*X
P=Z+C4-tau-k*(A-k)
r=r6*X**6+r5*X**5+r4*X**4+r3*X**3+r2*X**2+r1*X+r0
M0=D*(L+tau)+r
h=d-A*l-B*k+2*k*l
u,v=2*k-A,2*l-B
x,y,z=k+3*A/2,l+3*B/2,d*3/2+(3*A*l+3*B*k)/2+3*A*B/4
assert h==5*u*v/8+2*(z-3*x*y/4)/3
Dlt=D*D-M0*P
assert all(not coef(Dlt,i) for i in range(12,17)) and coef(Dlt,11)==h
rL=proj(L*L)
assert rL==[u,v,2*k*l-d] and proj(Z*Z)[0]==-u
assert proj(L*Z)==[0,0,-h]
assert delta(rL,L)==2*u*v-h and delta(rL,Z)==-h
assert det([proj(Z*X**i) for i in (4,2,1)])==-h
t=a*X**2+b*X
T=s*L+t
N=q*D+T+c
M=M0+q*q*P/2+q*s
R=M0**2-M**2+N**2
R1=q*q*Dlt+2*q*D*t-2*q*s*(M0-D*L)
assert R==R1+2*q*c*D+(T+c)**2-(q*q*P/2+q*s)**2
assert posV(R)==posV(R1)+(s*s+q**4/4)*L+(2*q*c-q**4/2)*Z+2*s*t
assert resL(R)==resL(R1)+2*q*c*h+2*a*b-q**4*u*v/2
assert [coef(R,i) for i in (10,9,7)]==[q*q*coef(Dlt,i)+2*q*w for i,w in zip((10,9,7),(a,b,B*a+A*b))]
V=v4*X**4+v2*X**2+v1*X
F=(M+N)*(V+lam)
rr=rem(F,D,16)
assert coef(rr,7)==delta([r6,r5,r3],V)
assert all(not coef(F-rr-D*((L+tau+q)*V+lam*L+r6*v4*X**2+r5*v4*X),i) for i in range(9,17))
print('Symbolic octic, three high pivots, transverse quotient, residue, rank-two limit passed.')

ctx=CT.get('A B d k D4 D2 D1 D0 r6 r5z r4 r3 r2 r1 r0 a b t z v4 v2 v1 X'.split())
A,B,d,k,D4,D2,D1,D0,r6,r5z,r4,r3,r2,r1,r0,a,b,t,z,V4,V2,V1,X=ctx.gens()
D=X**8+A*X**6+B*X**5+D4*X**4+d*X**3+D2*X**2+D1*X+D0
# s=a*z, t2=t*z^2, bounded lower coefficients; multiply by z to remove r5z/z.
rz=z*(r6*X**6+r4*X**4+r3*X**3+r2*X**2+r1*X+r0)+r5z*X**5
m=a*z*(X**4+k*X**2)+t*z*z*X**2+b*X
v=(a*a*z*z+V4)*X**4+(2*a*t*z**3+k*a*a*z*z+V2)*X**2+V1*X
G=rem((rz+z*m)*v+t*t*z**4*rz,D,10)
def cz(F,i,n):
    R=coef(F,i)
    assert max(e[-5] for e in R.monoms())<=n
    return ctx.from_dict({e[:-5]+(0,)+e[-4:]:a for e,a in R.to_dict().items() if e[-5]==n})
assert cz(G,6,5)==r6*t*t+3*a*a*t
assert cz(G,3,5)==r3*t*t
assert cz(G,7,3)==(r3-B*r6)*a*a+2*a*t*r5z
assert cz(G,5,4)==r5z*t*t+2*a*t*(r3-B*r6)-B*a**3
assert 2*a*cz(G,5,4)-t*cz(G,7,3)+3*B*a*a*cz(G,6,5)/t==3*a*a*t*r3+7*B*a**4
print('Symbolic exceptional-axis balance: uncancelled coefficient 7*B*a^4 passed.')

X=Poly([0,1])
def poly(v,idx):
    return sum((a*X**i for a,i in zip(v,idx)),Poly())
def sqroot(Y):
    assert Y.degree()==24 and Y[24]==1
    F=X**12
    for i in range(11,-1,-1):
        F+=X**i*((Y[12+i]-(F*F)[12+i])/2)
    assert (Y-F*F).degree()<12
    return F
def top(F):
    return F-F[0]
def data(z,key):
    A,B,C4,d,C2,C1,C0,m10,m9=z[:9]
    D=X**8+poly(z[:7],(6,5,4,3,2,1,0))
    M=X**12+m10*X**10+m9*X**9+(d+A*m9+B*m10-2*A*B)*X**7
    M+=poly(z[9:17],(8,6,5,4,3,2,1,0))
    k,l=m10-A,m9-B
    L=X**4+k*X**2+l*X
    q,s=z[17],z[18]
    T=poly(z[18:21],(4,2,1))
    V=poly(z[22:26],(4,2,1,0))
    c=z[21] if key=='B' else Q(0)
    N=q*D+T+c
    if key=='B':
        Y=D*(M*M-N*N)+(M+N)*V+z[26]*D
    else:
        Y=D*(M*M-N*N+z[21]*D+V)+z[26]*M
    if cross:
        out=old.b_output(z+[Q(0)]*4) if key=='B' else old.output(z+[Q(0)]*4,-1)
        assert len(out)==33 and all(out[i]==Y[i] for i in range(33))
    M0=sqroot(Y//D)
    P=D**2//M0
    assert M==M0+q*q*P/2+q*s
    assert top(P)==X**4+(A-k)*X**2+(B-l)*X
    U0=Y//D-M0**2
    U=Y//D-M**2+N**2
    assert U.degree()<=8 and not U[7]
    T0=U0+q*q*(D**2-M0*P)+2*q*D*(T-s*L)
    assert all(not T0[i] for i in (11,10,9,7))
    if key=='B':
        r=M0%D
        assert top(U)==L*top(V)+V[0]*L+((M0//D)[0]+q)*top(V)+top((r*top(V))//D)
        assert top(U//L)==top(V)
        R=((r+q*q*P/2+T)*top(V)+V[0]*r)%D
        assert all(R[i]==(Y%D)[i] for i in (7,6,5,3))
    else:
        assert all((U-z[21]*D)[i]==0 for i in (8,6,5,3))
    return D,M
for n in range(1,19):
    z=[Q(i*i+7*n-6*i-9,n+8) for i in range(27)]
    if n%3==0:z[17]=Q(0)
    if n%4==0:
        # h=0 by construction, not a replacement for a generic target.
        A,B=z[:2];k,l=z[7]-A,z[8]-B;z[3]=A*l+B*k-2*k*l
    for key in 'BC':D,M=data(z,key)
    mu=z[5]; W=poly(z[18:22],(4,2,1,0)); V=poly(z[22:26],(4,2,1,0))
    Ylim=D*(M*M+mu*D+W)+M*V
    for c in [Q(n+1),Q(-n-1)]:
        J=mu*D+top(W)
        N=c-J/(2*c)
        Y=D*(M*M-N*N)+V*(M+N)+(c*c+W[0])*D
        assert Y-Ylim==c*V-V*J/(2*c)-D*J*J/(4*c*c)
        if cross:
            zz=z[:17]+[-mu/(2*c)]+[-W[i]/(2*c) for i in (4,2,1)]+[c]+z[22:26]+[c*c+W[0]]
            data(zz,'B')
print('36 exact raw formulas incl. q=0 and h=0; 36 two-sided B lifts passed.')
if cross:print('72 comparisons with the pinned ordered B/C maps on all 33 coefficients passed.')
