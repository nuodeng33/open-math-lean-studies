"""L19a. Exact rational short-row certificates, 3<=q<=4.
Run python3 -BI check_l19a.py.  Dependencies: SymPy and NumPy.
The numerical arrays all contain Python integers, not machine floats.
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
 # f(z^2)=n(z)/d(z). Return the numerator lists q,P, and denominators
 # T, T*d(z) for q_f and (z^2+a)Pi/(z-1)^2/(z-t)^2 respectively.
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
def tilt(a,L,c): 
 return temp([R.zero]*3+[(1+c)*L,one],[L,one],a)


from functools import lru_cache
from fractions import Fraction as F
def floors(which):
 return [QQ(11,100)*(1-t)] if which==0 else [R.zero,QQ(3,50)*(1-t),QQ(3,100)*(1-t)]
def serialize(P):
 return [[((i,j,a,b,k),c) for (i,j,a,b,u,m),c in h.items()] for k,h in enumerate(P)]
def mul(w,main):
 if not main:
  # t=X y, so y^4(1-X^5)=y^4-t^5/y.
  return [[[((0,4,0,0,0),QQ(5,2)),((5,-1,0,0,0),QQ(-5,2))]],serialize(floors(w))]
 h=1-A
 tilt0=QQ(5,3)*h+QQ(4,3)*h**2
 beta=QQ(15,100)+QQ(14,100)*h
 T=tilt(QQ(5,8),one,tilt0)
 d=T[w+2];p=conv(floors(w),d)
 for k,z in enumerate(T[w]):p[k]-=beta*z
 return [serialize(d),serialize([-f for f in p])]
def assemble(w,main,pole):
 # One U^pole coefficient. The two terms correspond to the
 # numerator and denominator of the single-pole rational response.
 terms=[[],[]];lo=[999]*6;hi=[-999]*6
 for l,part in enumerate(mul(w,main)):
  d=lcm(*(int(v.denominator) for pp in part for kk,v in pp))
  mm=[(kk,int(v.numerator)* (d//int(v.denominator))) for pp in part for kk,v in pp]
  if main:d*=50**30
  D=raw[w+2*l]
  dt=lcm(*(dd for ind,(nn,dd) in D.items() if ind[4]==pole))
  comp={}
  for (i,j,a,b,u,m,k),(nn,dd) in D.items():
   if u!=pole:continue
   c=nn*(dt//dd)
   if main:
    assert j<=30
    c*=53**j*50**(30-j)
    j=0
   idx=(i,j,a,b,m,k)
   comp[idx]=comp.get(idx,0)+c
  terms[l]=comp,mm,d*dt
  for n in range(6):
   d0=n if n<4 else (4 if n==5 else None)
   # compressed index j+i for range
   e=lambda key:(key[1]+key[0] if n==1 and not main else key[n])
   m0=[0 if d0 is None else e(kk) if n==1 and not main else kk[d0] for kk,v in mm]
   lo[n]=min(lo[n],min(e(kk) for kk in comp)+min(m0))
   hi[n]=max(hi[n],max(e(kk) for kk in comp)+max(m0))
 base=lcm(*(d for P,mm,d in terms))
 assert min(lo)>=0
 array=np.zeros([v-u+1 for u,v in zip(lo,hi)],dtype=object)
 for P,mm,d in terms:
  for (di,dj,da,db,dk),v in mm:
   v*=base//d
   for (i,j,a,b,m,k),c in P.items():
    array[i+di-lo[0],j+dj+(0 if main else i+di)-lo[1],a+da-lo[2],b+db-lo[3],m-lo[4],k+dk-lo[5]]+=v*c
 return array,lo
@lru_cache(None)
def matr(n,l,h):
 den=lcm(l.denominator,h.denominator)
 L,H=int(l*den),int(h*den)
 return np.array([[den**(n-i)*sum(comb(i,b)*L**(i-b)*H**b*comb(n-i,k-b) for b in range(max(0,k-n+i),min(k,i)+1)) for i in range(n+1)]for k in range(n+1)],dtype=object)
def tr(t,m,a):
 return np.moveaxis(np.tensordot(t,np.moveaxis(m,a,0),axes=([1],[0])),0,a)
def power(m,l,h,k):return tr(matr(m.shape[k]-1,l,h),m,k)
def project(m):
 for k,(a,b) in enumerate([(0,1),(0,1),(F(648,1000),1),(F(917,1000),1),(0,F(1,16))]):
  m=power(m,a,b,k)
 return m
def split(M,i,sel):
 n=M.shape[i]-1
 # assuming projective Bernstein
 if sel:b=np.array([[comb(j,k)*2**k if j>=k else 0 for j in range(n+1)] for k in range(n+1)],dtype=object)
 else:b=np.array([[comb(n-j,k-j)*2**(n-k) if j<=k else 0 for j in range(n+1)] for k in range(n+1)],dtype=object)
 return tr(b,M,i)

def certify(m,axes):
 # A coefficient slice with no negative entries stays nonnegative under
 # further axis splits. Drop such slices only on axes not split again.
 w=np.where(m<0)
 if not len(w[0]):return 1
 assert axes
 sl=tuple(slice(None) if j in axes else slice(min(q),max(q)+1)
          for j,q in enumerate(w))
 return sum(certify(split(m[sl],axes[0],d),axes[1:]) for d in (0,1))

def bounds():
 # M<=1/16: lower bound 2*cos(pi/(2+d)) by alternating Taylor at
 # 22/(7*(2+d)); use endpoint monotonicity on each rational interval.
 assert F(16,15)<F(5,2)*F(53,50)**4*(F(53,50)**5-1)
 assert F(176,175)*F(2385,1000)<F(12,5)
 # C<=.7654 since C^2<=2-sqrt(2); B=2-2C+C^3 decreases here.
 c=F(7654,10000)
 assert (2-c*c)**2<2 and 3*c*c<2
 assert 2-c*c-c>=F(648,1000) and 2-2*c+c**3>=F(917,1000)
 for i in range(300,400):
  l,h=F(i,600),F(i+1,600)
  x=F(22,7)/(2+l)
  C=2-x*x+x**4/12-x**6/360
  assert 0<C<1 and (2-C)*(4-C*C)*h*15 <= (2+h)*16
 print("Parameter bounds PASS",flush=True)

if __name__=="__main__":
 bounds()
 raw=[{(i,j,a,b,u,m,k):(int(v.numerator),int(v.denominator))
       for k,p in enumerate(row) for (i,j,a,b,u,m),v in p.items()}
      for row in template(QQ(5,8))]
 for i,pol in enumerate(raw):
  assert all(e[4]<=4+i%2 for e in pol)
 for main in [True,False]:
  for w in [0,1]:
   axes=([5,0,5,0,5] if main else [0,1,5,0,1,5]) if w else ([] if main else [0])
   leaves=[]
   for pole in range(5+w):
    x,h=assemble(w,main,pole)
    m=project(x)
    if main and not w and not pole:
     assert h[4]==0 and np.min(m)>0
    leaves.append(certify(m,axes))
   print("main" if main else "aux","q" if not w else "P",leaves,"PASS",flush=True)
