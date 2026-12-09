import sys,json
from pathlib import Path
from sympy import Poly,symbols
x=symbols("x")
co=list(map(int,Path(sys.argv[1]).read_text().split()))
f=Poly.from_list(co[::-1],x,modulus=23)
assert f.degree()==1393 and f.gcd(f.diff()).degree()==0
c,T=f.factor_list()
assert all(k==1 for g,k in T)
ff=Poly(c,x,modulus=23)
for g,_ in T:ff*=g
assert ff==f
menu=sorted(g.degree() for g,k in T)
assert menu==[1,1,1,1,1,1,1,1,2,2,3,3,3,4,5,5,7,9,12,12,79,83,123,293,740]
out=[[g.degree(),[int(t)%23 for t in g.all_coeffs()]] for g,k in T if g.degree()%2]
Path(sys.argv[2]).write_text(json.dumps(out,indent=2)+'\n')
print('473 r projection factor degree menu:',menu)
