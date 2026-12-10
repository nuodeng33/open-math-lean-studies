from pathlib import Path
from functools import reduce
from itertools import combinations
from sympy import QQ, Rational, expand, cancel, gcd, invert, rem, solve, linear_eq_to_matrix, Poly
f=Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
__file__=str(f)
s=f.read_text();exec(s[:s.index('for key,reg in regs:\n    for label')])
S={p:1,h:1}
H=[expand(sum(c*q**j*t**u for (m,(j,u)),c in tables['gt'].items() if m==n).subs(S)) for n in (17,18,23,19,15)]
L=[expand(f0.subs(S)) for f0 in lo_gt]
v0=3*a*k+40*a*q-18*a+3*l
assert expand(H[2]+2*(v0-v))==0
hh=[expand(z.subs(v,v0)) for z in H]
ll=[expand(z.subs(v,v0)) for z in L]
assert all(expand(z.subs({a:0,l:0,i:0},simultaneous=True))==0 for z in hh[1:]+ll[1:])
def unitgcd(gs,*vars):
    polys=[Poly(expand(z),*vars,domain=QQ) for z in gs]
    return reduce(lambda a,b:a.gcd(b),polys).total_degree()==0
# a=0, k+2 != 0 follows from high19 then low rows in the nonzero i.
assert expand(hh[3].subs(a,0)+6*(k+2)*l)==0
U=[expand(z.subs({a:0,l:0},simultaneous=True)) for z in ll[1:]]
assert all(expand(z-z.coeff(i)*i)==0 for z in U)
R=[z.coeff(i) for z in U]
B0=(-3*r*r+6*r-1)/4
K0=2-r
assert expand(R[0]+4*(b-B0))==0 and expand(R[1]+6*(k-K0))==0
assert unitgcd([expand(z.subs({b:B0,k:K0},simultaneous=True)) for z in (ll[0],*R[2:])],r)
print('a=0,k+2 !=0 excluded by three r-polynomials',flush=True)
# a=0, k=-2. H17 forces q !=0. H18 implies l !=0, then H15 gives t=0.
Z={k:-2,a:0}
H0=[expand(z.subs(Z,simultaneous=True)) for z in hh]
L0=[expand(z.subs(Z,simultaneous=True)) for z in ll]
assert H0[0].subs(q,0)==40 and H0[0].coeff(r)==6*q
assert expand(H0[4]+4*H0[1]-24*l*t)==0
assert H0[1].subs(l,0)==-2*i*q and H0[1].coeff(i)==-2*q
assert all(Poly(z,a,l,i).total_degree()<=1 for z in hh[1:]+ll[1:])
r0=cancel(solve(H0[0],r)[0])
i0=cancel(solve(H0[1].subs({l:1,t:0},simultaneous=True),i)[0])
assert L0[0].coeff(b)==12*r-8 and L0[0].subs(r,Rational(2,3))==Rational(-10,27)
b0=solve(L0[0],b)[0]
out=[cancel(z.subs({l:1,i:i0,t:0},simultaneous=True).subs(b,b0).subs(r,r0)).as_numer_denom()[0] for z in L0[1:]]
assert unitgcd(out,q)
print('a=0,k=-2 excluded with q and b pivots checked',flush=True)
# a!=0, k=-2. Scale a=1. Work in the necessary q quadratic.
Z={k:-2,a:1}
H1=[expand(z.subs(Z,simultaneous=True)) for z in hh]
L1=[expand(z.subs(Z,simultaneous=True)) for z in ll]
Q=2*q*q-6*q+3
assert H1[3]==expand(40*Q) and Q.subs(q,0)==3
r0=Rational(8,9)*(11*q-6)
red=lambda z:expand(rem(expand(z),Q,q))
assert H1[0].coeff(r)==6*q and red(H1[0].subs(r,r0))==0
L1=[red(z.subs(r,r0)) for z in L1]
bb=L1[0].coeff(b)
assert unitgcd([Q,bb],q)
b0=red(-L1[0].subs(b,0)*invert(bb,Q,q))
assert red(L1[0].subs(b,b0))==0
LL=[red(z.subs(b,b0)) for z in L1[1:]]
M,C=linear_eq_to_matrix(LL,(l,i))
AA=M.row_join(C)
vals=[red(AA[list(ids),:].det()) for ids in combinations(range(4),3)]
assert unitgcd([Q,*vals],q)
print('a!=0,k=-2 excluded by augmented low matrix minors',flush=True)
# a!=0, q=0, k+2 !=0. Solve t,l and compare actual high18/high15.
K0={q:0,a:1}
HQ=[expand(z.subs(K0,simultaneous=True)) for z in hh]
assert expand(HQ[3].coeff(l)+6*(k+2))==0 and expand(HQ[0].coeff(t)-3*(k+2))==0
l0=solve(HQ[3],l)[0];t0=solve(HQ[0],t)[0]
qq=cancel(HQ[1].subs({l:l0,t:t0},simultaneous=True)).as_numer_denom()[0]
rr=cancel(HQ[4].subs({l:l0,t:t0},simultaneous=True)).as_numer_denom()[0]
assert unitgcd([qq,rr],k)
print('a!=0,q=0,k+2 !=0 excluded by two actual high rows',flush=True)
print('MF25_P_UNIT_STRICT_FORWARD_H_ONE_SPECIAL_CHARTS_EMPTY_652_OK')
