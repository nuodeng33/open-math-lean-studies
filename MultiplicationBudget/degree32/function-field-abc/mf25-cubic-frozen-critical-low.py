"""Exact low affine response to frozen row27; generic B chart only."""
from pathlib import Path
from pickle import dump
from sys import argv
s=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(s[:s.index('from sympy import groebner')])
A=(x**27).rem(d)
Fcol=[K.zero,K.zero,coef(A,11),coef(A,7),coef(A,3)-C8]
print('frozen response in original low rows',Fcol,flush=True)
for i,z in enumerate(Fcol):m[i][6]=-z
P=K.one
for j in range(5):
 k=next(k for k in range(j,5) if m[k][j])
 if k!=j:m[k],m[j]=m[j],m[k];P=-P
 x=m[j][j];P*=x
 m[j]=[z/x for z in m[j]]
 for k,row in enumerate(m):
  if k!=j and (v:=row[j]):m[k]=[x-v*y for x,y in zip(row,m[j])]
print('solved generic frozen response, degrees',[(len(r[6].numer),len(r[6].denom)) for r in m],flush=True)
w=Path('/tmp')
items=[[(dict(c.numer),dict(c.denom)) for c in r[5:]] for r in m]
dump((items,(dict(P.numer),dict(P.denom))), (w/('mf25-cubic-frozen-critical-low-'+('p0' if pzero else 'p1')+'.pkl')).open('wb'))
