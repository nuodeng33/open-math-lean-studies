from pathlib import Path
from sympy import *
from itertools import combinations
from functools import reduce
f=Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
__file__=str(f)
s=f.read_text();exec(s[:s.index('for key,reg in regs:\n    for label')])
Ob=P(J*x); Vb=P(v*x**3)
Qob,Zob=(-Ob*Q0).div(D)
R=(-Ob*Qe-E*Qob-Vb*Q0).rem(D)
S={p:1,J:1,b:(-1+6*r-3*r*r)/4}
W=[expand(z.subs(S,simultaneous=True)) for z in [Ze.nth(6)+2*a*Z0.nth(8),*[R.nth(n) for n in (11,7,3)]]]
for tg,ss,vars0 in [('q3 faster',{a:0},(l,i,v)),('t faster',{l:-2*a},(a,i,v))]:
 M,B=linear_eq_to_matrix([expand(z.subs(ss,simultaneous=True)) for z in W],vars0)
 ds=[factor(M[list(inds),:].det()) for inds in combinations(range(4),3)]
 assert all(z==0 for z in B)
 assert Poly(reduce(gcd,ds),r,domain=QQ).degree()==0
 print(tg,'three-row minors have unit gcd',flush=True)
# H18 coefficients exact e within the interior and along j=e+1.
data={2:(a,0,0,1),3:(h,0,1,0),4:(p,0,0,0),6:(l,0,0,1),7:(k,0,1,0),
       8:(r,0,0,0),9:(v,0,1,1),10:(i,0,0,1),11:(J,0,1,0),12:(b,0,0,0)}
weights={d[n]:v0 for n,v0 in data.items()}
weights.update({Y[n]:(symbols('Y'+str(n)),n,0,0) for n in range(2,13)})
G=Poly(H[18].subs(d[5],D7exact),q,t)
assert set(G.monoms())=={(3,0),(2,0),(1,0),(0,1),(0,0)}
for pool in [[(1,0),(3,0),(3,2)],[(1,0),(3,2)]]:
 vals={}
 for key,cc in G.terms():
  A=0
  for powers,co in Poly(cc,*weights).terms():
    c,s0,e0=[sum(w[kk+1]*nn for w,nn in zip(weights.values(),powers)) for kk in range(3)]
    V0=[c+s0*jj+(e0-1)*ee for jj,ee in pool]
    assert min(V0)>=0,(key,powers,V0)
    if not any(V0):
     for w,nn in zip(weights.values(),powers):co*=w[0]**nn
     A+=co
  vals[key]=expand(A.subs({h:0,k:0},simultaneous=True))
 assert vals[(3,0)]==-64*a and expand(vals[(0,1)]-6*p*a-3*l)==0
 print(pool,'both pole coefficients checked',flush=True)
print('MF25_EARLIEST_D11_P_UNIT_UNEQUAL_POLES_EMPTY_659_OK')
