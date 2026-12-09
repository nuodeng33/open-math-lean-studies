"""Exact Y29 forcing in the first odd remainder matrix at beta=3alpha."""
from pathlib import Path
p04=Path(__file__).with_name('verify-04.py')
exec(p04.read_text())
U=S.rem(x**29,d,x).expand()
forcing=S.Matrix([U.coeff(x,n)-(R8 if n==5 else 0) for n in rows])
assert all(forcing[i]==0 for i in (0,2,4))
F9,F5=forcing[1],forcing[3]
ff=[S.rem(w.subs({p:1,b:b3}),f3,r) for w in [F9,F5]]
print('Y29 first-odd forcing at cubic',ff,flush=True)
print('pure p=r=0', [w.subs({p:0,r:0}) for w in [F9,F5]],flush=True)
Jbase=J[:,0:2]
print('compatibility dets with first-odd forcing',[(S.expand(Jbase[:,i].row_join(forcing.extract([1,3],[0])).det())).subs(p,1).factor() for i in range(2)],flush=True)
Dz=S.groebner([M[1,0].subs(p,1),M[1,2].subs(p,1),M[3,0].subs(p,1),M[3,2].subs(p,1)],b,r,domain=S.QQ)
print('rank zero of two solved columns',list(Dz),flush=True)
d3=[S.rem(J[i,2].subs({p:1,b:b3}),f3,r) for i in range(2)]
assert all(S.rem(J[i,j].subs({p:1,b:b3}),f3,r)==0 for i in range(2) for j in range(2))
print('cubic D1 column',d3, 'second minus first', S.expand(d3[1]-d3[0]),flush=True)
print('cubic determinant of D1 vs Y29',S.rem(d3[0]*ff[1]-d3[1]*ff[0],f3,r),flush=True)
print('p=0 forcing',list(F.subs(p,0) for F in [F9,F5]),flush=True)
