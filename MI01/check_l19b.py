"""L19b. Exact small-weight and outer-region certificates, 3<=q<=4.
Run python3 -BI check_l19b.py. Requires NumPy and SymPy.
No numerical precision or sampling assumptions.
"""
if not __debug__:raise RuntimeError("Assertions required.")

from math import comb,lcm
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
import numpy as np
R,t,y,A,B,U,M=ring('t,y,A,B,U,M',QQ)
one=R.one
def conv(p,q):
 out=[R.zero]*(len(p)+len(q)-1)
 for i,f in enumerate(p):
  for j,g in enumerate(q):out[i+j]+=f*g
 return out
def quot(p,a):
 h=[p[-1]]
 for q in p[-2::-1]: h.append(q+a*h[-1])
 assert not h[-1];return h[-2::-1]
def jet(h,w):
 v=sum([f*w**i for i,f in enumerate(h)])
 d=sum([i*f*w**(i-1) for i,f in enumerate(h) if i>0])
 return v,d
def diff(h,g,s):
 u,v=jet(h,s);a,b=jet(g,s)
 return 2*u*a,(a*v-u*b).exquo(s),a
def temp(n,d,shift):
 r=t*t
 f,p,j=diff(n,d,one)
 ft,l,h=diff(n,d,t)
 a=h*h*(1+t)**3; b=j*j*(1+t)**3; f*=a; p*=a; ft*=b; l*=b
 T=2*j*j*a
 q=(2*(f-ft)-(1-r)*(p+l)).exquo((1-r)**3)
 X=(l-p).exquo(2*(1-r))+(1+r+2*shift)*q*QQ(1,2)
 Y=-p-q*(r+shift)**2-2*X
 E=-f-X-Y+q*(r+shift)**2*(1+shift)
 part=conv([E,R.zero,Y,R.zero,X],d)
 for i,v in enumerate(n):part[i]+=T*v
 full=conv(part,[shift,R.zero,one])
 for i,v in enumerate(d):full[i]-=q*(1+shift)**2*(r+shift)**2*v
 P=quot(quot(quot(quot(full,one),one),t),t)
 return [q],P,[T],[i*T for i in d]
def template(a):
 d=conv([y**4,A*y**3,B*y*y,A*y,one],[y*y,(U+2)*y,one])
 n=[R.zero]*4+[(1-M)*y*y,(U+2+2*M)*y,1-M]
 return temp(n,d,a)

from fractions import Fraction as F
from functools import lru_cache
@lru_cache(None)
def matr(n,l,h):
 den=lcm(l.denominator,h.denominator)
 L,H=int(l*den),int(h*den)
 return np.array([[den**(n-i)*sum(comb(i,b)*L**(i-b)*H**b*comb(n-i,k-b) for b in range(max(0,k-n+i),min(k,i)+1)) for i in range(n+1)]for k in range(n+1)],dtype=object)
def tr(t,m,a):
 return np.moveaxis(np.tensordot(t,np.moveaxis(m,a,0),axes=([1],[0])),0,a)
def power(m,l,h,k):return tr(matr(m.shape[k]-1,l,h),m,k)
@lru_cache(None)
def sub(n,sel):
 if sel:return np.array([[comb(j,k)*2**k if j>=k else 0 for j in range(n+1)] for k in range(n+1)],dtype=object)
 return np.array([[comb(n-j,k-j)*2**(n-k) if k>=j else 0 for j in range(n+1)] for k in range(n+1)],dtype=object)
def split(M,i,sel):return tr(sub(M.shape[i]-1,sel),M,i)
def certify(m,axes):
 w=np.where(m<0)
 if not len(w[0]):return 1
 assert axes
 sl=tuple(slice(None) if j in axes else slice(min(q),max(q)+1) for j,q in enumerate(w))
 cs=[certify(split(m[sl],axes[0],d),axes[1:]) for d in (0,1)]
 return sum(cs)
charts=[
 (1,'0','.45','8/7','.8',0,0,'.59','.18','.14'),
 (1,'.45','.635','49/40','.88',0,0,'.39','.098','.06'),
 (0,'.40','.45','.82','.90','0','.15','.30','.07','.05'),
 (0,'.40','.45','.91','.92','.15','.30','.25','.07','.05'),
 (0,'.40','.45','.958','.93','.30','.50','.35','.07','.075'),
 (0,'.45','.535','.887','.928','0','.20','.28','.05','.04'),
 (0,'.45','.535','.978','.958','.20','.50','.39','.06','.04'),
 (0,'.535','.625','.997','.995','0','.50','.42','.043','.025')]
def build_raw():
 # Common integer denominator; tuple exponents (i+j,j,a,b,m,z).
 # Source 1 is changed to the shift slope.
 global mat
 mat={}
 for which in range(2):
  p0=raw[0][which];p1=raw[1][which]
  den=raw[0][which+2]
  assert den==raw[1][which+2]
  d=lcm(*(d for D in (p0,p1,den) for c,d in D.values()))
  for i,D in enumerate([p0,p1,den]):
   for (x,j,a,b,u,m,z),(c,dx) in D.items():
    assert 0<=u<=4+which
    e=x+j,j,a,b,m,z
    V=mat.setdefault((which,u,i),{})
    V[e]=c*(d//dx)
  for u in range(5+which):
   P=mat[which,u,1]
   for e,c in mat[which,u,0].items():P[e]=P.get(e,0)-c
def make(ichart,w,main,pole):
 # w=0 for q, 1 for P. pole is degree in U. Main uses L or L*sqrt(t).
 # Other side uses j=s*t and z=t*Z. All arrays have exact integer entries.
 spec=charts[ichart]
 h=spec[0]
 l,H,L,s0,u,v,R,Q,W=map(F,spec[1:])
 b=u*(1-u)*F(8,5)
 weight=F(1) if main else R
 multiplier=0 if main else 2
 sign=-1 if main else 1
 terms=[[(weight,multiplier,0)], [(b*weight,multiplier,0),((F(8,5)-2*b)*weight,multiplier+2,0),(b*weight,multiplier+4,0)] if w else [],
        [(sign*W,1,1),(sign*W,0,2)] if w else [(sign*Q,0,0)]]
 deg=max(j for X in range(3) for _,j,*_ in mat[w,pole,X])
 jp=[L.numerator**j*L.denominator**(deg-j) for j in range(deg+1)]
 den=lcm(*(x.denominator for dq in terms for x,i,k in dq))
 shift=[[(int(x*den),i,k) for x,i,k in dq if x] for dq in terms]
 spans=[]
 for source in range(3):
  if not shift[source]:continue
  bounds=list(zip(*mat[w,pole,source]))
  if main:
   ix=[(x-j)*(1+h)+h*j for x,j in zip(*bounds[:2])]
   iy=[0]
  else:ix,iy=[x+z for x,z in zip(bounds[0],bounds[5])],bounds[1]
  for c,i,k in shift[source]:
   for op in [min,max]:spans.append([op(ix)+i*(1+main*h)+(0 if main else k),op(iy),op(bounds[2]),op(bounds[3]),op(bounds[4]),op(bounds[5])+k])
 lo=list(map(min,zip(*spans)));hi=list(map(max,zip(*spans)))
 assert min(lo)>=0
 Z=np.zeros([v-u+1 for u,v in zip(lo,hi)],dtype=object)
 for source in range(3):
  if not shift[source]:continue
  for (x,j,a,b,m,z),co in mat[w,pole,source].items():
   if main:
    co*=jp[j]
    x=(x-j)*(1+h)+h*j;j=0
   for c,i,k in shift[source]:
    Z[x+i*(1+main*h)+(0 if main else k+z)-lo[0],j-lo[1],a-lo[2],b-lo[3],m-lo[4],z+k-lo[5]]+=co*c
 if not main and h:l=l*l;H=H*H
 for axis,(left,right) in enumerate([(l,H),(s0,1),(F(648,1000),1),(F(917,1000),1),(0,F(1,16))]):Z=power(Z,left,right,axis)
 return Z,lo
def verify():
 for ichart in range(len(charts)):
  for main in (True,False):
   for w in (0,1):
    leaves=[]
    for pole in range(5+w):
     Z,lo=make(ichart,w,main,pole)
     if main and w==0 and pole==0:
      assert lo[4]==0 and np.min(Z)>0
     v=certify(Z,[5,0,5,0,5,0] if w else [0,1,0,1]);leaves.append(v)
    print(ichart,"main" if main else "aux","P" if w else "q",leaves,"PASS",flush=True)

def lower16(x):
 # floor(10^8 x^(16/3)) / 10^8
 assert 0<=x<=1
 l,h=0,10**8+1;z=x**16
 while h-l>1:
  m=(l+h)//2
  if F(m,10**8)**3<=z:l=m
  else:h=m
 assert F(l,10**8)**3<=z<F(h,10**8)**3
 return F(l,10**8)
def capcheck():
 for i,row in enumerate(charts):
  small=row[0]
  a,b,L,s,wlo,whi,R,_,_=map(F,row[1:])
  if small:
   assert L>1 and L*b<1 and (L**5-b**5)*(1-s**5)>F(6,5)
   assert (R*L**4*(1-(L*b)**5)*(1-(b/L)**5)+s**4)**3*s**4>1
  else:
   assert 0<a<b<L<1 and 0<=wlo<whi<=F(1,2)
   w=(lower16(L)-b**5)*(1-s**5)/(1-lower16(L*s))/(1-lower16(a))
   factor=1+(1-lower16(L*s))*(b/L)**5/(1-(b/L)**5)
   assert w>whi
   assert (b**2*whi*factor**2/((1-whi)*R))**3<L**28*s**4
 print("parameter bounds PASS",flush=True)

if __name__=="__main__":
 capcheck()
 raw=[]
 for shift in (0,1):
  raw.append([{(i,j,a,b,u,m,k):(int(v.numerator),int(v.denominator))
               for k,p in enumerate(row) for (i,j,a,b,u,m),v in p.items()}
               for row in template(QQ(shift))])
 build_raw()
 verify()
 print("L19b PASS",flush=True)
