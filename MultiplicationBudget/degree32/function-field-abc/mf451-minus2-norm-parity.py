#!/usr/bin/env python3
from pathlib import Path
import json,sys
from sympy import Poly, QQ, Rational as Q, symbols
r,b=symbols('r b')
p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('mf449-critical-a1-minus2-norm.json')
G=Poly.from_list([Q(c) for c in json.loads(p.read_bytes())],r,domain=QQ).clear_denoms()[1].primitive()[1]
assert G.degree()==101
M=Poly(G.as_expr(),r,modulus=439)
assert M.degree()==101 and M.is_irreducible
N=Poly(G.as_expr(),r,modulus=23)
assert N.degree()==101 and N.eval(5)==0 and N.diff().eval(5)
B=Poly((10*b*b-2*b*r**3+9*b*r*r-26*b*r+7*b+6*r**4-16*r**3+24*r*r-12*r+2).subs(r,5),b,modulus=23)
assert B.degree()==2 and B.monic()==Poly((b-8)*(b-16),b,modulus=23)
print('451 norm degree101 irreducible mod439; genuine simple 23-adic completion r=5',flush=True)
