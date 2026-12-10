from pathlib import Path
from sympy import symbols,sympify,factor,Poly,gcd,cancel,groebner,resultant
A,K,D,L,P,t,R,U,B=symbols('A KK11 DD LL PP t RR U B');ctx={str(x):x for x in (A,K,D,L,P,t,R,U,B)}
e={}
for ln in (Path(__import__('sys').argv[1])/'mf856-AKsmall-late-tR-four-row'/'run.log').read_text().splitlines():
 if not ln.startswith('MF856_T_R_LATE_WEIGHTED '):continue
 _,n,k,v=ln.split(' ',3)
 if n=='19' and k=='2' or n in ('15','17','18','L3','L5','L6') and k=='3':
  e[n]=sympify(v,locals=ctx).subs({U:1,B:1,A:-(L+6*P)/3},simultaneous=True).expand()
assert e['18']==e['L6']
assert factor(e['18'].subs(P,0))==10*L**3/3
assert e['17'].subs({P:0,L:0})==3*K*t and e['L5'].subs({P:0,L:0})==-6*K*R
e={n:v.subs(P,1) for n,v in e.items()}
pol=5*L**3-18*L**2-150*L+60
assert factor(e['18']-2*pol/3)==0
h=e['19'];assert h.diff(K)==0 and gcd(Poly(pol,L),Poly(h.coeff(D),L)).degree()==0
vs=[]
for p,q,w in [('15','17',t),('L3','L5',R)]:
 z=resultant(e[p],e[q],w)
 z=cancel(z.subs(D,-h.subs(D,0)/h.coeff(D))).as_numer_denom()[0]
 vs.append(Poly(z,L).rem(Poly(pol,L)).as_expr())
print('MF862_SZERO_RESULTANTS',[(Poly(z,K).degree(),Poly(z,L).degree()) for z in vs])
gs=groebner([pol,*vs],K,L,order='lex')
print('MF862_SZERO_BASIS',[factor(x.as_expr()) for x in gs.polys])
from sympy import invert,discriminant,GF,expand
Q=713856*K**2+(-15600*L**2+133536*L+361920)*K+9565*L**2-30912*L-238884
assert all(Poly(pol,L,modulus=7).eval(i)%7 for i in range(7))
def red(x):return Poly(x,L).rem(Poly(pol,L)).as_expr()
assert any(gcd(Poly(Poly(z,K).nth(2),L),Poly(pol,L)).degree()==0 for z in vs if Poly(z,K).nth(2)!=0)
for z in vs:
    a0=Poly(z,K).nth(2)
    if not a0 or gcd(Poly(a0,L),Poly(pol,L)).degree()>0:continue
    scale=invert(a0,pol,L)*713856
    assert all(red(expand(scale*z-Q).coeff(K,j))==0 for j in range(3))
    print('MF862_EXPLICIT_QUADRATIC',Q,flush=True)
    break
Disc=red(discriminant(Q,K))
factor0=816651264
E0=-(31*L**2-102*L-1044)
assert expand(Disc-factor0*E0)==0
R0=int(resultant(pol,E0,L))
assert R0%157==0 and R0%(157**2)!=0 and factor0%157!=0
print('MF862_157_ODD_NORM_VALUATION',R0,flush=True)
