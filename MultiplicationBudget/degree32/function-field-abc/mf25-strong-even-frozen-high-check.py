"""Verify high-row drift removal coefficientwise before valuations."""
from pathlib import Path
from sympy import Rational
s=Path(__file__).with_name('mf25-strong-even-q-pole-leading.py').read_text()
head=s[:s.index('for n,g in [(23,3)')]
head=head.replace('C[s,g]=-coeff(s,g)', 'C[s,g]=(Y if (s,g)==(2,2) else 0)-coeff(s,g)')
exec(head)
shift={a:a-3*Y/8,l:l-p*Y/4,i:i-r*Y/8,u:u-Y*h/4,v:v-Y*k/8}
for n,g in [(23,3),(19,3),(18,2),(17,1),(15,3)]:
 E=coeff(32-n,g)
 M=E.subs(Y,0).xreplace(shift)
 drift=Y*coeff(15,1)/2 if n==15 else 0
 assert not expand(E-M-drift),(n,expand(E-M-drift))
 print('PASS exact frozen drift relation in original high row',n)
