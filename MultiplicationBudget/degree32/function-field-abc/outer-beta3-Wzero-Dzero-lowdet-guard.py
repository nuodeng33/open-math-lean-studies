from pathlib import Path
from sys import argv
root=Path(__file__).resolve().parent
src=(root/'mf25-Wzero-lowdet-rational-high.py').read_text()
src=src.replace("Path(__file__).with_name('mf25-Wzero-lowdet-rational-aug.py').read_text()","(root/'mf25-Wzero-lowdet-rational-aug.py').read_text()")
# That source recursively reads sibling generators under the same path convention.
src=src.replace("exec(a[:a.index('assert not ev(D)')])","exec(a[:a.index('assert not ev(D)')].replace('Path(__file__).with_name(', 'root.joinpath('))")
src=src[:src.index('V=dict')].replace('for j in range(6):','product=Q(1)\nfor j in range(6):').replace(' q0=B[j][j];B[j]=',' q0=B[j][j]; product=product*q0; B[j]=')
exec(src)
assert product.data()==([1],[1])
print(free,'replacement determinant exact',product.data(),flush=True)
print(free,'replacement determinant numerator',[(str(p) if p.degree()<8 else p.degree(),m) for p,m in product.n.factor()[1]],flush=True)
print(free,'replacement sign field derivative denominators',[(str(p) if p.degree()<8 else p.degree(),m) for p,m in product.d.factor()[1]],flush=True)
from functools import reduce
_,sraw,Hraw=load(open(f'/tmp/mf25-Wzero-lowdet-rational-high-{free}.pkl','rb'))
den=[uz(sraw[1])]+[uz(c[1]) for F in Hraw.values()for c in F.values()]
D0=reduce(lambda a,b:a*b//a.gcd(b),den,Q(1).n)
print(free,'odd high denominator factors',[(str(p) if p.degree()<8 else p.degree(),m) for p,m in D0.factor()[1] if p.degree()%2],flush=True)

_,_,gr0,k0,s0,A0=load(open(f'/tmp/mf25-Wzero-lowdet-rational-aug-{free}.pkl','rb'))
gn,gd=map(uz,gr0)
an,ad=map(uz,A0[k0][0]);bn,bd=map(uz,A0[k0][1])
L=load(open(f'/tmp/mf25-Wzero-lowdet-rational-shape-{free}.pkl','rb'))
assert len(L)==1
assert max(e[0] for e in L[0][0])==32 and max(e[1] for e in L[0][0])==1 and L[0][1]==1
assert gn.gcd(gd).degree()==0
for f,m in (gd*uz(s0[1])*D0).factor()[1]:
 if not f.degree()%2:continue
 if not gd%f:
  assert gn%f
  print(free,f.degree(),'no finite g',flush=True)
 else:
  assert not bn%f and an%f and ad%f and bd%f
  print(free,f.degree(),'zero s slope, nonzero intercept',flush=True)
if free=='h':
 assert all(v(-1) for v in (gd,an,ad,bn,bd,D0))
 print('free-h recovery and all high terms defined at z=-1',flush=True)
