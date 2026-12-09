"""Exact high response to the first critical frozen degree-27 slot."""
from pathlib import Path
from sympy import symbols,Poly
F=symbols('F')
s=Path(__file__).with_name('mf25-q-pole-leading.py').read_text()
head=s[:s.index('for n,g in [(23,3)')]
head=head.replace('(Y if (s,g)==(2,2) else 0)-coeff', '(Y if (s,g)==(2,2) else F if (s,g)==(5,3) else 0)-coeff')
exec(head)
for n,g in [(23,3),(19,3),(18,2),(17,1),(15,3)]:
 z=Poly(coeff(32-n,g),F)
 print(n,'F degree',z.degree(),'F response',z.nth(1),flush=True)
 assert z.degree()<=1
