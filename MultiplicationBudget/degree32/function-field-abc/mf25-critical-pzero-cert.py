"""p=0 regular low matrix at the first frozen cubic resonance."""
from pathlib import Path
from pickle import load,dump
from sympy import symbols,Poly,QQ,groebner,expand,cancel,gcd,resultant
from itertools import combinations
F=symbols('F')
s=Path(__file__).with_name('mf25-q-pole-leading.py').read_text()
head=s[:s.index('for n,g in [(23,3)')]
head=head.replace('(Y if (s,g)==(2,2) else 0)-coeff','(F if (s,g)==(5,3) else 0)-coeff')
exec(head)
RR,DD=load(open('/tmp/mf25-cubic-frozen-critical-low-p0.pkl','rb'))
def poly_dict(c):return sum(v*b**I[0] for I,v in c.items())
def rat(N):return poly_dict(N[0])/poly_dict(N[1])
expr={w:rat(row[0])+F*rat(row[1]) for w,row in zip((a,l,i,u,v),RR)}
W=12*b*b+1
PD=2880*b**6-1712*b**4+2556*b**2+63
H=(4*b*b+3)/W
K=-16*b/(3*W)
sub={p:0,r:1,Y:0,h:H,k:K,**expr}
def num(z):return cancel(z).as_numer_denom()[0]
def sat(z,w):
 z=Poly(z,b,domain=QQ);w=Poly(w,b,domain=QQ)
 while (g:=z.gcd(w)).degree()>0:z=z.exquo(g)
 return z
def linear_F_project(eqs):
 eqs=[Poly(num(x),F) for x in eqs]
 assert all(x.degree()<=1 for x in eqs)
 G=0
 for x,y in combinations(eqs,2):
  g=num(x.nth(1)*y.nth(0)-y.nth(1)*x.nth(0))
  G=gcd(G,g)
 return sat(G,W*PD)
R={n:cancel(coeff(32-n,g).subs(sub,simultaneous=True)) for n,g in [(17,1),(18,2),(23,3),(19,3),(15,3)]}
A,L,I,U,V=(expr[x] for x in (a,l,i,u,v))
S=linear_F_project([H,A,U-2*F/5])
print('q pole, tau zero: saturated b projection',S.as_expr(),flush=True)
S=linear_F_project([120*A*H+F,U-6*A*H-2*F/5,H*(H**2+L)-A*K])
print('q pole, tau nonzero or t dominates: saturated b projection',S.as_expr(),flush=True)
S=linear_F_project([K,H*H+L,3*(2*A*H+U)-F])
print('q bounded, t pole: saturated b projection',S.as_expr(),flush=True)
G=groebner([num(z.subs(b,0)) for z in R.values()],F,t,q,domain=QQ)
print('b=0 finite reduced basis',[g.as_expr() for g in G.polys],flush=True)
t0=cancel(-R[17].subs(t,0)/R[17].diff(t))
eq=[num(z.subs(t,t0)) for n,z in R.items() if n!=17]
z=symbols('z')
lco=[Poly(x,F) for x in eq]
assert all(x.degree()<=1 for x in lco)
proj=[num(x.nth(1)*y.nth(0)-y.nth(1)*x.nth(0)) for x,y in combinations(lco,2)]
dump((eq,proj),(Path('/tmp')/'mf25-critical-pzero-finite-proj.pkl').open('wb'))
print('b,q projected total degrees',[Poly(x,b,q).total_degree() for x in proj],flush=True)
