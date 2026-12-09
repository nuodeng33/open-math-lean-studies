"""Recover the sole necessary base curve and check original freeze pivots."""
from pathlib import Path
s=Path(__file__).with_name('mf25-resonance-p0-regular-active-projection.py').read_text()
exec(s[:s.index("print('joint")])
def c(x,j,e):
 return K.from_dict({v[:j]+(0,)+v[j+1:]:a for v,a in x.to_dict().items() if v[j]==e})
print('common curve',K0,flush=True)
j1,j0=c(K0,1,1),c(K0,1,0)
def ins(X,j,a,b):
 n=X.degrees()[j]
 if n<0:return X
 return sum((c(X,j,k)*a**(n-k)*(-b)**k for k in range(n+1)),K.constant(0))
X=ins(G,1,j1,j0)
V={n:ins(a,1,j1,j0) for n,a in R.items()};A0=ins(B,1,j1,j0)
for t in [A0,*V.values(),X]:print('recovered row',t.degrees(),len(t.to_dict()),flush=True)
for n in (18,15):
 if (q1:=c(V[n],3,1)):
  q0=c(V[n],3,0);cg=ins(X,3,q1,q0)
  fv=ins(V['freeze'],3,q1,q0)
  print('same q pivot',n,'guard residual',cg.degrees(),'tau coefficient',c(fv,5,1).degrees(),flush=True)
q1,q0=c(V[18],3,1),c(V[18],3,0)
assert q1
print('remaining high on rational branch',[(n,ins(z,3,q1,q0).degrees()) for n,z in [(19,A0),(15,V[15])]],flush=True)
FF=ins(V['freeze'],3,q1,q0)
n,d=-c(FF,5,0),c(FF,5,1)
common=n.gcd(d);n=n//common;d=d//common
print('reduced tau degrees',n.degrees(),d.degrees(),flush=True)
print('all exponents even?',all(i[0]%2==0 for F in (n,d) for i in F.to_dict()),flush=True)
from pickle import dump
dump((names,j1.to_dict(),j0.to_dict(),q1.to_dict(),q0.to_dict(),n.to_dict(),d.to_dict()),open('/tmp/mf25-resonance-p0-regular-curve.pkl','wb'))
d0=d.to_dict()[(0,)*len(names)]
assert n==232*K.gens()[0]**2*d0 and d==(4*K.gens()[0]**2+1)**2*d0
print('exact descended map: tau=232*b^2/(4*b^2+1)^2')
