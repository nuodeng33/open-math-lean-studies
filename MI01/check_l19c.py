"""L19c: uniform short-row shift, 7/40 <= t <= 2/5.
Run with python3 -BI check_l19c.py; NumPy, SymPy, no floating decisions.
"""
if not __debug__:raise RuntimeError("Assertions required.")

import time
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
import numpy as np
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

def Tg():
 h=1-A
 c1=h*(357+1016*h)/1000
 c2=h*(321+642*h)/1000
 be=(2263+839*h)/10000
 u=QQ(1,4);v=QQ(5,4)
 n=[R.zero]*3+[(be+c1+c2)*u*v,be*(u+v)+c1*u+c2*v,be]
 d=[u*v*one,(u+v)*one,one]
 return temp(n,d,(5+3*t)/10)
def Tstar(w):
 h=1-A
 if not w:return [one/10]
 return [(10+283*h-709*t*h)/100000,
         (3947+1968*h-2150*t+5340*t*h)/100000,
         (960+192*h+675*t+3232*t*h)/100000]
def cells(w,main):
 L=QQ(211,200)
 P,Q,TD,D=Tg()
 z0=Tstar(w)
 if main==1:
  d=D if w else TD;p=conv(d,z0)
  for k,z in enumerate(Q if w else P):p[k]-=z
  mx=[d,[-v for v in p]]
 else:mx=[[(y**5-t**5)/(L**4*(L**5-1))],[y*f for f in z0]]
 return [serialize(v) for v in mx]
def serialize(P):
 return [((i,j,a,b,k),c) for k,h in enumerate(P) for (i,j,a,b,u,m),c in h.items()]
def make(w,main,pole):
 # main = 1 primary; 0 small auxiliary, y=tS,z=tZ; 2 large auxiliary.
 L=F(211,200)
 ma,mb=cells(w,main)
 terms=[]
 bounds=[]
 for l,part in enumerate([ma,mb]):
  d=lcm(*(int(v.denominator) for kk,v in part))
  mm=[((i+(j+k if main==0 else 0),j,a,b,k),int(v.numerator)*(d//int(v.denominator))) for (i,j,a,b,k),v in part]
  if main==1:d*=L.denominator**30
  comp={}
  d*=10
  # 10*P_a = 5*(P_0+P_1) + 3*t*(P_1-P_0); P_a is affine in a.
  for source,coef,i0 in ([(0,1,0)] if l or not w else [(0,5,0),(1,5,0),(1,3,1),(0,-3,1)]):
   if l or not w:coef*=10
   for (i,j,a,b,u,m,k),(nn,dd) in raw[source][w+2*l].items():
    assert dd==1
    if u!=pole:continue
    c=nn*coef
    if main==1:
     assert j<=30
     c*=L.numerator**j*L.denominator**(30-j);j=0
    key=i+i0+(j+k if main==0 else 0),j,a,b,m,k
    comp[key]=comp.get(key,0)+c
  terms.append((comp,mm,d))
  for f in (min,max):
   partb=list(zip(*(kk for kk,v in mm)))
   bounds.append([f(a)+(0 if u==4 else f(partb[u-(u==5)])) for u,a in enumerate(zip(*comp))])
 lo=list(map(min,zip(*bounds)));hi=list(map(max,zip(*bounds)))
 assert min(lo)>=0
 array=np.zeros([h-l+1 for h,l in zip(hi,lo)],dtype=object)
 g=lcm(*(d for comp,mm,d in terms))
 for comp,mm,d in terms:
  for (di,dj,da,db,dk),c in mm:
   c*=g//d
   for (i,j,a,b,m,k),v in comp.items():
    array[i+di-lo[0],j+dj-lo[1],a+da-lo[2],b+db-lo[3],m-lo[4],k+dk-lo[5]]+=c*v
 return array,lo
def project(array,main):
 if main!=1:
  array=power(array,F(1),F(16,7),1) if main==0 else power(array,F(2,5),F(1),1)
 for k,(l,h) in enumerate([(F(7,40),F(2,5)),(0,1),(F(648,1000),1),(F(917,1000),1),(0,F(1,16))]):
  if k!=1:array=power(array,l,h,k)
 return array

def mask(m):
 return (m<0).any(axis=(1,2))
def bisect(m,axes):
 # Each row = a separate polynomial in pole/argument. Return unresolved row indices.
 rows=np.where(mask(m))[0]
 if not axes or not len(rows):return rows
 m=m[rows]
 # Remove corners already known to fail.
 corners=np.array([[0,0,-1,-1],[0,-1,0,-1]])
 c=(m[:,corners[0],corners[1]]<0).any(axis=1)
 live=np.where(~c)[0]
 failed=rows[c]
 if not len(live):return failed
 for b in (0,1):
  if not len(live):break
  p=split(m[live],axes[0],b)
  bad=bisect(p,axes[1:])
  if not len(bad):continue
  failed=np.r_[failed,rows[live[bad]]]
  live=np.delete(live,bad)
 return failed

def check(main,w):
 groups=[]
 for i in range(5+w):
  vals,lo=make(w,main,i)
  z=project(vals,main)
  if main==1 and not w and not i:
   assert lo[4]==0 and z.min()>0
  # Preserve both transverse degrees while checking each Bernstein row.
  m=np.moveaxis(z,1,4)
  arr=m.reshape((-1,*m.shape[-2:]))
  assert not len(bisect(arr,[2,1]*4))
  groups.append(len(arr))
 print(main,'P' if w else 'q',groups,'PASS',flush=True)

def bounds():
 for i in range(300,400):
  m=2+F(i,600);n=m+F(1,600)
  x=F(333,106)/n; y=F(22,7)/m
  C=2-x**2+x**4/12-x**6/360+x**8/20160
  s=y-y**3/6+y**5/120
  assert (1+2*C)*2*F(22,7)*s < F(109,50)*m*m
 print("h bound PASS")
 h=F(44,125)
 def cx(r):return np.array(r,dtype=object)
 R1=F(1,16);R2=F(25,16)
 # (beta+h sum c_i l_i / (u+l_i))-109/50·sum c_i l_i u/(u+l_i)^2
 D1=cx([1,2*16,16**2]);D2=cx([25**2,2*16*25,16**2])
 p=np.zeros((3,5),dtype=object)
 p[0]=2263*np.convolve(D1,D2)
 p[1]=839*np.convolve(D1,D2)
 for a,d,c,e in [(1,D2,357,1016),(25,D1,321,642)]:
  for k,f in enumerate([10*c,10*e]):
   p[k,1:4]-=F(109,50)*a*16*f*d
   p[k+1,:4]+=f*np.convolve(cx([a*a,16*a]),d)
 m=lcm(*(u.denominator for u in p.flatten()))
 P=np.array([int(q*m) for q in p.flatten()],dtype=object).reshape(p.shape)
 # 2D bisection.
 X=power(P,0,h,0)
 assert certify(X,[1,1,0,1,0,1,1,0,1,1,0,1,1,0,1])==23
 print("density 23 PASS",flush=True)

if __name__=="__main__":
 bounds()
 raw=[]
 for shift in (0,1):
  out=[{(i,j,a,b,u,m,k):(int(v.numerator),int(v.denominator))
         for k,p in enumerate(row) for (i,j,a,b,u,m),v in p.items()}
       for row in template(QQ(shift))]
  for i,pol in enumerate(out):
   assert all(e[4]<=4+i%2 for e in pol)
  raw.append(out)
 assert all(raw[0][i]==raw[1][i] for i in (0,2,3))
 for main in (1,0,2):
  for w in (0,1):check(main,w)
 print("L19c PASS")
