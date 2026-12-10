"""Exact arithmetic checks for the stage 4 proofs, not an analytic proof checker."""
from fractions import Fraction as F
import sympy as s
# O44 tail threshold at the suggested parameters.
m,n,S=5,2,F(999,1000)
q=1-S; v=q*(1+3*S)/12; k=m-n+1
B=(m-n)*v; a=F(1,2*k); T=4*B/a**2
assert T == F(3997,15625)
assert T*a>2*v
print('PASS O44 exact tail threshold:',T)
# O45 transfer in arbitrary dimension: rational inequalities after q=1/(100*n^2).
n,j=s.symbols('n j',positive=True,integer=True)
q=1/(100*n*n); S=1-q; v=q*(4-3*q)/12
B=(n+1)*q*q/(3*n)+(n+1)*(n-1)*q**3/(4*n)
# Compare the explicit simplex upper bound with v and with q*(1-n*q)/3.
for expr in [v-B, q*(1-n*q)/3-B]:
    num,den=s.fraction(s.factor(expr)); poly=s.Poly(s.expand(num.subs(n,j+2)),j)
    assert all(c>=0 for c in poly.all_coeffs()) and poly.TC()>0
    print('PASS O45 positive gap:',s.factor(expr))
Delta=F(19,216)
# S^(n-1)>=1-(n-1)q>=99/100 and n(1-S^(n-1))<=1/100.
assert F(99,100)*Delta>F(1,100)
print('PASS O45 uniform orthogonal dictionary recovery inequality')
# Previous published candidate constants: independently recompute selected formulas.
S,t,x,y=s.symbols('S t x y',real=True); q=1-S; v=q*(1+3*S)/12
C=2*S*q*s.integrate(x*x,(x,0,1))+2*q*q*s.integrate(s.integrate(x*(x-y),(y,0,x)),(x,0,1))
D=2*S*q*s.integrate(x*x,(x,0,1))+2*q*q*s.integrate(s.integrate((x-y)**2,(y,0,x)),(x,0,1))
L=2*q/3-2*C*t+D*t*t
assert s.simplify(L.subs({S:F(1,2),t:F(11,10)})-F(13,160))==0
assert s.simplify(L.subs(t,1)-L.subs(t,(3+5*S)/(2*(1+3*S)))-q**3/(24*(1+3*S)))==0
print('PASS O49 selected previous exact integral checks')
# O92 one-gate death barrier: initial gaps >2; loss in each gap <=s0^2<1.
for p in [2,3,5,7,101]:
    assert 2*(1-F(1,p))>=1
print('PASS O92 rational barrier coefficients')
print('All exact arithmetic checks passed. Analytic, KL and compactness arguments require independent audit.')
