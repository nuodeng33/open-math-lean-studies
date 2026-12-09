"""After exact U,V root with modular degree cap one, exclude q,t lifting in d63."""
from pathlib import Path
from pickle import load
from flint import nmod_poly,ctx
ctx.threads=1
p,r,b=65537,33319,14344
forms=load(open('/tmp/mf25-strong-even-rows-p1.pkl','rb'))
def val(d):
 return sum(int(c.numerator)*pow(int(c.denominator),-1,p)*pow(b,int(i),p)*pow(r,int(j),p) for (i,j),c in d.items())%p
def co(f):
 a=[0]*4;c=[0]*4
 for (i,j),(u,v) in f.items():
  assert j<=1
  (a if j else c)[i]=val(u)*pow(val(v),-1,p)%p
 return nmod_poly(c,p),nmod_poly(a,p)
P={i:co(z) for i,z in forms.items()}
assert not any(P[23])
v,l=P[19]
assert l.degree()==0 and l[0]
rows=[l*P[i][0]-v*P[i][1] for i in (17,18,15)]
print('finite q original row degrees after t solved',[(i,f.degree()) for i,f in zip((17,18,15),rows)],flush=True)
assert rows[0].degree()==3 # universally q-degree <=3 in characteristic zero
assert rows[0].gcd(rows[1]).gcd(rows[2]).degree()==0
print('PASS d63 exceptional chart: unit t slope, preserved degree q, empty q fiber',flush=True)
