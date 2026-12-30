"""Normalized exterior input for the 4-row checks."""
if not __debug__: raise RuntimeError("run without -O")
from fractions import Fraction as F
from pathlib import Path
base=next(p for q in Path(__file__).resolve().parents for p in (q,q/'穿越与霍奇类') if (p/'nine_input.py').is_file() and (p/'eight-mixed.py').is_file())
exec((base/'nine_input.py').read_text(encoding='utf8'),globals())
rows=[x,y,z,w]
def S1(i):return [(-1)**j for j in range(i)]
def P(qs,a):return sumof(*[scale(s,ext(q)[a])for s,q in zip(qs,rows)])
P0=[P([1]*4,i)for i in [1,2,3,5,6]]+[P(S1(4),4),sumof(Q(x,y),Q(z,w))]
D7=lambda T: ax(mul(P0[0],T),-1,lower(P0[0],T))
def derivative(X,adj):
 out=defaultdict(int)
 for u,b in X.items():
   for i in range(16):
      if u>>i&1:
         j=adj[i//4]
         z=(abs(j)-1)*4+i%4
         if u>>z&1:continue
         h=u-(1<<i)
         s=((h&((1<<i)-1)).bit_count()+(h&((1<<z)-1)).bit_count())%2
         out[h+(1<<z)] += (1 if j>0 else -1)*((-1)**s)*b
 return clean(out)
Dk=lambda W:derivative(W,[3,4,-1,-2])
Db=lambda W:derivative(W,[4,-3,-2,1])
def rowsBase(mark=False):
 U=mul(C,D)
 T={k:F(v,2**(k.bit_count()//2)) for k,v in U.items()}
 return scale(F(1,2),D7(T))if mark else T

def swap(M):
 def perm(k):return (k&255)+((k&3840)<<4)+((k&61440)>>4)
 def sign(k):return (-1)**((k&3840).bit_count()*(k&61440).bit_count())
 return {perm(k):v*sign(k)for k,v in M.items()}
def normalized(T):return {k:F(v,2**(k.bit_count()//2))for k,v in T.items()}
B0=normalized(swap(T))
def marked(T):return scale(F(1,2),D7(T))
