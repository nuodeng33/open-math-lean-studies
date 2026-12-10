from pathlib import Path
from sympy import *
f=Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
__file__=str(f)
s=f.read_text();exec(s[:s.index('for key,reg in regs:\n    for label')])
S={p:1,h:1}
H=[expand(sum(c*q**j*t**u for (m,(j,u)),c in tables['gt'].items() if m==n).subs(S)) for n in (17,18,23,19,15)]
L=[expand(f0.subs(S)) for f0 in lo_gt]
assert H[2].coeff(v)==2
v0=solve(H[2],v)[0]
hh=[expand(z.subs(v,v0)) for z in H]
ll=[expand(z.subs(v,v0)) for z in L]
print('v',v0,'H19',factor(hh[3]),'H17 t coeff',hh[0].coeff(t),flush=True)
assert expand(hh[3].coeff(l)+6*(k+2))==0
l0=solve(hh[3],l)[0]
assert expand(hh[0].coeff(t)-3*(k+2))==0
assert hh[1].coeff(i)==-2*q
t0=solve(hh[0],t)[0]
print('H17 at k=-2',factor(hh[0].subs(k,-2)),'H19 at k=-2',factor(hh[3].subs(k,-2)),flush=True)
print('l0',factor(l0),'t0',factor(t0),flush=True)
print('q=0 H17',factor(hh[0].subs(q,0)),flush=True)
rho={l:l0,t:t0}
i0=cancel(solve(hh[1].subs(rho),i)[0])
print('H15 residual',factor(cancel(hh[4].subs(rho).subs(i,i0))),flush=True)

N=cancel(hh[4].subs(rho).subs(i,i0)/a).as_numer_denom()[0]
N=expand(N)
M=3*k*k+15*k*q-3*k+40*q*q-90*q+42
assert expand(N-N.subs(r,0)+48*q*M*r)==0
N0=N.subs(r,0)
NR=rem(N0,M,k)
assert expand(NR-1000*(q-1)*(2*q-1)*(3*k*q-3*k+8*q*q-18*q+6))==0
assert expand(resultant(M,NR,k)-48000000*(q-1)**2*(2*q-1)**2*(2*q*q-6*q+3)**2)==0
print('r guard branch q-eliminant derived from two exact rows',flush=True)
B=ll[0].subs(b,0)
rB=1+Rational(2,3)/k
B0=factor(cancel(B.subs(r,rB)).as_numer_denom()[0])
assert expand(ll[0].coeff(b)+2*(3*k*(r-1)-2))==0
assert expand(B0-2*(3*k+1)*(9*k**3+18*k**2+6*k+4))==0
print('b guard branch k-eliminant derived',flush=True)
NB=factor(cancel(N.subs(r,rB)).as_numer_denom()[0])
print('b pivot high15 q-eliminant',NB,flush=True)

from sympy.polys.fields import field
from functools import reduce
from itertools import combinations
def FE(K,F,syms,vals):
    dst=K.zero
    for pp,c in Poly(expand(F),*syms).terms():
        term=K.from_expr(c)
        for w,j in zip(vals,pp):
            if j:term*=w**j
        dst+=term
    return dst
def FRA(K,f,syms,vals):
    A,B=fraction(cancel(f))
    return FE(K,A,syms,vals)/FE(K,B,syms,vals)
def make_field(v,P):
    P0=Poly(P, v,domain=QQ).clear_denoms()[1].as_expr()
    assert Poly(P0,v).is_irreducible
    rh=CRootOf(P0,v,0)
    F=QQ.algebraic_field(rh)
    K,x=field(r if v in (k,q) else q,F)
    return K,F,rh,x
A1={a:1}
LC=[expand(z.subs(A1)) for z in ll]
# K coefficients rational or quadratic; indeterminate r. Include the
# branch where low5 would lose b pivot in the next b-guard case.
Qr=2*q*q-6*q+3
for qa in [Rational(1),Rational(1,2),None]:
    if qa is not None:
        K,F,rr0,x=make_field(k,M.subs(q,qa))
        Q0,K0=K.from_expr(qa),K.from_expr(rr0)
    else:
        K,F,rr0,x=make_field(q,Qr)
        Q0=K.from_expr(rr0)
        K0=FRA(K,-(8*q*q-18*q+6)/(3*(q-1)),(q,),(Q0,))
    vals=(x,Q0,K0)
    assert not FE(K,M,(r,q,k),vals).numer and not FE(K,N,(r,q,k),vals).numer
    if qa is None:
        assert not (K0+2).numer
        print('r guard q quadratic forces k=-2 already excluded',flush=True)
        continue
    LS=[FRA(K,z.subs(A1),(r,q,k),vals) for z in (l0,t0,i0)]
    b0=FRA(K,solve(LC[0],b)[0],(r,q,k),vals)
    exprs=[FE(K,z,(r,q,k,b,l,i),(x,Q0,K0,b0,LS[0],LS[2])).numer for z in LC[1:]]
    assert reduce(lambda a,b:a.gcd(b),exprs).degree()==0
    print('r guard loss q label',qa,'exact low residual gcd unit',flush=True)
# b failure: k either rational or a cubic root. r is then an explicit function of k.
for P in [None,9*k**3+18*k**2+6*k+4]:
    if P is None:
        K,x=field(q,QQ);K0=K.from_expr(Rational(-1,3))
    else:
        assert Poly(P,k,domain=QQ).is_irreducible
        F0=CRootOf(P,k,0)
        K,x=field(q,QQ.algebraic_field(F0));K0=K.from_expr(F0)
    Q0=x
    R0=K.one+K.from_expr(Rational(2,3))/K0
    vals=(R0,Q0,K0)
    assert not FE(K,LC[0].subs(b,0),(r,q,k),vals).numer
    assert not FE(K,LC[0].coeff(b),(r,q,k),vals).numer
    N0=FE(K,N,(r,q,k),vals).numer
    ls=FRA(K,l0.subs(A1),(r,q,k),vals)
    Is=FRA(K,i0.subs(A1),(r,q,k),vals)
    assert all(Poly(z,b).degree()<=1 for z in LC[1:])
    cb=[(FE(K,z.coeff(b),(r,q,k,l,i),(R0,Q0,K0,ls,Is)),
         FE(K,z.subs(b,0),(r,q,k,l,i),(R0,Q0,K0,ls,Is))) for z in LC[1:]]
    minors=[(l*vv-ll*u).numer for (l,u),(ll,vv) in combinations(cb,2)]
    z0=reduce(lambda a,b:a.gcd(b),[N0,*minors])
    assert z0.degree()==0
    print('b guard label',P,'augmented low minors gcd unit',flush=True)
print('MF25_P_UNIT_STRICT_FORWARD_R_B_GUARDS_EMPTY_653_OK')
