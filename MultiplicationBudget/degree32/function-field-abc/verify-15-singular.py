from pathlib import Path
import sympy as sy
exec(Path(__file__).with_name('verify-14-low-draft.py').read_text())
def gcd(a,c):return a.gcd(c)
def inv_guard_strip(a,h):
 while a and max(map(sum,(g:=a.gcd(h))),default=-1)>0:
  a=a.exquo(g)
 return a
G=detW.numer
P=inv_guard_strip(det.numer,G)
print('W',G,'det primitive bideg',P.degree(0),P.degree(1),flush=True)
g=P
for i,row in enumerate(m):
 N=inv_guard_strip((row[5]*det).numer,G)
 if N:g=g.gcd(N)
 print('after Cramer numerator',i,'gcd degree',g.degree(0),g.degree(1),flush=True)
 if max(map(sum,g),default=-1)==0: break
print('LOW singular common divisor',g,flush=True)
src=Path(__file__).with_name('verify-14-high-rational.py').read_text()
src=src[src.index("RR,qq,yy,tt="):src.index('pivot=tk.get')]
exec(src)
pivot=tk.get((0,0,0),K.zero)
T=inv_guard_strip(pivot.numer,G)
print('HIGH t pivot primitive',T,flush=True)
g=T
for (a0,j,k),c in sorted(e.items()):
 if k==0:
  g=g.gcd(inv_guard_strip(c.numer,G))
  print('HIGH t exceptional coefficient',a0,g.degree(0),g.degree(1),flush=True)
  # Need simultaneous zero in (b,r,q), not simultaneous coefficient vanishing,
  # so this is only information on identically-zero-in-q strata.
print('HIGH t all-q common divisor',g,flush=True)
from pickle import load
with open('/tmp/mf25-p1-proj-rows.pkl','rb') as f: raw_rows, raw_den=load(f)
L=K.ring.from_dict(raw_den)
guard=G*det.numer*pivot.numer
lg=inv_guard_strip(L,guard)
assert max(map(sum,lg),default=-1)==0
print('PASS all high row denominators supported on original guards',flush=True)
with open('/tmp/mf25-p1-guards.pkl','wb') as f:
 from pickle import dump
 dump([dict(i) for i in (G,det.numer,pivot.numer)],f)
