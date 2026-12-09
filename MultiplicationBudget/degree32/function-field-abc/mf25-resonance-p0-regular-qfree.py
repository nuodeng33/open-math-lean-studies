"""Any generic point off the rational base curve needs q entirely free."""
from pathlib import Path
from itertools import combinations
s=Path(__file__).with_name('mf25-resonance-p0-regular-active-projection.py').read_text()
exec(s[:s.index("print('joint")])
_,W0,D0,_=load(open('/tmp/mf25-resonance-p0-one-parameter-active.pkl','rb'))
G=W=K.from_dict(W0)*K.from_dict(D0)
def c(x,j,e):
 return K.from_dict({i[:j]+(0,)+i[j+1:]:a for i,a in x.to_dict().items() if i[j]==e})
L=[sat(A,W) for x in (B,R[18],R[15]) for i in range(x.degrees()[3]+1) if (A:=c(x,3,i))]
L.sort(key=lambda x:(x.degrees()[1],x.degrees()[0]))
U=L[0]
F=None
for X in L[1:]:
 v=sat(U.resultant(X,'J0'),G)
 if not v:continue
 F=v if F is None else F.gcd(v)
 print('q-free b norm gcd',F.degrees(),flush=True)
 if F.total_degree()==0:break
print('q-free residual b factors',[(a.degrees(),m,str(a) if a.total_degree()<10 else '') for a,m in F.factor()[1]],flush=True)
dump((names,W.to_dict(),U.to_dict(),[x.to_dict() for x in L[1:]],F.to_dict()),open('/tmp/mf25-resonance-p0-regular-qfree.pkl','wb'))
A=U.subs({'b':0})
for X in L[1:]:A=A.gcd(X.subs({'b':0}))
print('b-zero free-q support',A,flush=True)
A=sat(A,W.subs({'b':0}))
print('after original low guards',A,flush=True)
assert A.total_degree()==0
