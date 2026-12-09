from pathlib import Path
from sympy.polys.fields import field
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
from pickle import dump
K,b,r=field('b,r',QQ)
S,q=ring('q',K)
exprs=[s[5:] for s in Path('/tmp/mf25-p1-hi-target-rational.log').read_text().splitlines() if s.startswith('expr ')]
assert len(exprs)==3
rows=[]
D=K.ring.one
for line in exprs:
 row=eval(line,{'__builtins__':{}},{'q':q,'b':b,'r':r})
 d=K.ring.one
 for c in row.values():d=d.lcm(c.denom)
 D=D.lcm(d)
 out={k[0]:c.numer*d.exquo(c.denom) for k,c in row.items()}
 print('row',len(out),[(i,c.degree(0),c.degree(1),len(c)) for i,c in sorted(out.items())],flush=True)
 rows.append(out)
with open('/tmp/mf25-p1-proj-rows.pkl','wb') as f:dump(([{i:dict(c) for i,c in row.items()} for row in rows],dict(D)),f)
print('guard denominator lcm',len(D),D.degree(0),D.degree(1),flush=True)
a,c=rows[1][1],rows[1][0]
def proj(row):
 z=sum((e*(-c)**i*a**(3-i) for i,e in row.items()),K.ring.zero)
 print('raw project',z.degree(0),z.degree(1),len(z),flush=True)
 while (g:=z.gcd(D)).degree(0)>0 or g.degree(1)>0:
  z=z.exquo(g)
  print('stripped',z.degree(0),z.degree(1),len(z),flush=True)
 return z
A,B=proj(rows[0]),proj(rows[2])
g=A.gcd(B)
print('projected gcd',g.degree(0),g.degree(1),g,flush=True)
with open('/tmp/mf25-p1-proj-results.pkl','wb') as f:dump([dict(z) for z in (A,B,g)],f)
