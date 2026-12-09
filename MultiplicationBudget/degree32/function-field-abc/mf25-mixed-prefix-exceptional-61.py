"""Check whether the degree-61 exceptional fibers coincide with a known candidate."""
from flint import fmpq_poly
from pickle import load
rs=load(open('/tmp/mf25-mixed-degree7-regular-crt-61.pkl','rb'))
assert len(rs)==1
rr,B,*_=rs[0]
fr=fmpq_poly(rr); assert fr.degree()==61 and B[1]==[1] and len(B)==2
bb=-fmpq_poly(B[0])
def ev(D):
 v={}
 for (i,j),a in D.items():v.setdefault(int(i),{})[int(j)]=a
 a=fmpq_poly()
 for i in reversed(range(max(v,default=0)+1)):
  d=v.get(i,{})
  a=(a*bb+fmpq_poly([d.get(j,0) for j in range(max(d,default=0)+1)]))%fr
 return a
for tag in ('lzero','qzero'):
 A,G,M,R=load(open(f'/tmp/mf25-mixed-prefix-exceptional-{tag}.pkl','rb'))
 print(tag,'r support roots?',not ev(R),'same b?',not ev(A),[not ev(x) for x in M.values()],'guard unit?',bool(ev(G)),flush=True)
