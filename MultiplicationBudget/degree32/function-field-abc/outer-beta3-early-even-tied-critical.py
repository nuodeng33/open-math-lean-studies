"""Scalar reductions for the tied early-even critical order."""
from pathlib import Path
from sympy import Rational, Symbol, expand
src=Path(__file__).with_name('outer-beta3-early-even-fast-t-next.py').read_text()
exec(src)
a,b,r,l,Theta,U,F,A,W,I = [Symbol(n) for n in ('a','b','r','l','theta','U','F','A','W','i')]
even6 = a*r**3-6*b*l*r-3*I*r*r
even10 = -6*a*b*r+2*b*I-3*l*r*r
elim = expand(even10.subs(I,a*r/3-2*b*l/r))
assert expand(even6.subs(I,a*r/3-2*b*l/r))==0
assert expand(3*r*elim+16*a*b*r*r+12*b*b*l+9*l*r**3)==0
assert expand(9*Theta*r/a*elim.subs(l,64*a/(3*Theta))+16*(3*Theta*b*r*r+48*b*b+36*r**3))==0
# At e=2/3 divide by eta^5, using the original weight-zero ratio W=d2^3/eta^2.
D=(7*A*U-8*F)/12
critical=Rational(64,5)*D-5*Theta*U*W
assert expand(60*critical-64*(7*A*U-8*F)+300*Theta*U*W)==0
print('214: tied scalar reductions are 3*theta*b*r²+48*b²+36*r³=0 and 64*Delta_0/5−5*theta*U*W=0.')
