"""Exact specialization of the assembled A index. Run this file to check the zero cell."""
import a_zero_pencil as zp
import a_polar_axis as ap
import a_ray_index as ray
N,M=zp.quintic()
F,G=map(zp.sp.cancel,zp.finite_ell())
E,Y=ap.exceptional()
from a_shift_zero import names,sp
x=names[1]
from flint import fmpq as Q, fmpq_poly as P
from functools import lru_cache
import a_g_small as gg
from a_shift_high import M as Mer,B as Ber,A as Aer
z=P([0,1])
def sg(c):
 return 1 if c>0 else -1 if c<0 else 0
def idx(f,h):
 # Sturm-Tarski integer. Reject if the test vanishes at any complex root.
 a=f
 b=(f.derivative()*h)%f
 s=0
 while b:
  if (a.degree()+b.degree())%2:
   s+=sg(a.leading_coefficient())*sg(b.leading_coefficient())
  a,b=b,-(a%b)
 if a.degree()>0: raise ValueError("vanishing guard")
 return s
def inv(g,n):
 d,u,v=g.xgcd(n)
 if d!=P([1]):raise ValueError("inverse")
 return u%n

def buildpt(pts):
 return {i:Q(v) for i,v in pts.items()}
def setup(pt):
 H=pt[20]*pt[21]-4*pt[18]/3
 tau=pt[34]
 a=(pt[21]-z)/4
 bx=(pt[20]*z-H)/4
 # Evaluate as Laurent cleared times x^m
 def lpol(f,m):
  out=P([])
  for mm,c in f.subs(pt).to_dict().items():
   out+=c*z**(m-mm[5])*bx**mm[5]*a**mm[6]
  return out
 A=2*lpol(Aer,1)
 B=lpol(Ber,3)
 M=lpol(Mer,4)
 D=B.derivative()*z-3*B
 N=A*B+tau*M
 assert (B.degree(),D.degree(),N.degree())==(6,6,9)
 return H,tau,a,bx,A,B,M,D,N

def gparts(pt,arr):
 H,tau,a,bx,A,B,M,D,N=arr
 def redrow(poly):
  dd=poly.subs(pt)
  c=[P([]) for i in range(dd.degrees()[3]+1)]
  for m,v in dd.to_dict().items():
   c[m[3]]+=v*ks[m[0]]*bs[m[5]]*aa[m[6]]
  return [h%N for h in c]
 def pw(p,n):return [p**i%N for i in range(n+1)]
 k1= -tau*z**3*inv(B,N)%N
 ks,bs,aa=pw(k1,5),pw(bx*inv(z,N)%N,6),pw(a,9)
 e,d,c=redrow(gg.eqs[2])
 h,g,p0,p1=redrow(gg.eqs[3])
 h=(h*c*c-p0*e*c+p1*d*e)%N
 g=(g*c*c-p0*d*c+p1*(d*d-e*c))%N
 D0=(d*d-4*c*e)%N
 V=(c*(h*h*c-h*g*d+g*g*e))%N
 m0=(c*g*z*N.derivative())%N
 return k1,D0,V,m0

def gc(pt,arr):
 H,tau,a,bx,A,B,M,D,N=arr
 assert B[0] and D[0] and N[0] and D.gcd(D.derivative()).degree()==0
 assert N.gcd(N.derivative()).degree()==0
 n=idx(B,1)
 jstar=-sg(H)*(idx(D,D.derivative()*N)-sg(tau)*idx(D,D.derivative()*N*z*B))//2
 kk,dd,v,f=gparts(pt,arr)
 gcut=0
 for h in (f,f*kk,f*dd,f*kk*dd):
  gcut+=idx(N,h*v)-idx(N,h)
 assert gcut%4==0
 return n,jstar,gcut//4

def z9(pt):
 hh=[P([1])]
 for i in range(1,12):
  hh.append(((pt[23-i] if i>1 else 0)-z*pt[35-i]/pt[34]-sum((hh[j]*hh[i-j] for j in range(1,i)),P([])))/2)
 f,g,h=hh[-3:]
 assert f.degree()==9 and f[0] and f.gcd(g).degree()==0
 a=-sg(f[0]*pt[34])
 c=f.derivative()*(3*(4*h-2*z*g)**2-50*(z*g)**2)
 return a,(idx(f,c)+sg(pt[34])*idx(f,c*z))//2

def compilep(poly,var):
 coeff=sp.fraction(poly)[0]
 h0=sp.Symbol("H")
 vs=[var,h0,*names[7:]]
 f=sp.Poly(coeff,*vs)
 terms=[(m[0],Q(int(c.p),int(c.q)),[(i+6,j) for i,j in enumerate(m[1:]) if j]) for m,c in f.terms()]
 def evaluate(pt,H):
  pt[6]=H
  ans=[Q(0)]*(f.degree(0)+1)
  for i,c,v in terms:
   for k,j in v:
    c*=pt[k]**j
   ans[i]+=c
  del pt[6]
  return P(ans)
 return evaluate
d0=sp.Symbol("d")
build=[compilep(y,x if i<4 else d0) for i,y in enumerate([N,M,F,G,E,Y])]
def others(pt,H):
 n,m,f,g,e,y=[b(pt,H) for b in build]
 assert [n.degree(),m.degree(),f.degree(),e.degree()]==[5,6,6,2]
 # F=F_old*z^3, G=G_old*z^4, so factor z. Both denominators have the same sign
 J5=-sg(pt[34])*idx(n,z*n.derivative()*m)
 J6=idx(f,z*f.derivative()*g)
 ey=idx(e,y)
 chi=int(idx(e,1)==2 and ey==0)
 return J5,J6,chi
from a_ray_index import limit_rows
pp,qq,dd,bb=limit_rows()
def small_det(mat):
 @lru_cache(None)
 def rec(ids):
  if not ids:return P([1])
  return sum(((-1)**i*mat[len(mat)-len(ids)][j]*rec(ids[:i]+ids[i+1:]) for i,j in enumerate(ids)),P([]))
 return rec(tuple(range(len(mat))))
def it(f,h):
 a=f
 b=h%f
 s=0
 while b:
  if (a.degree()+b.degree())%2:
   s+=sg(a.leading_coefficient())*sg(b.leading_coefficient())
  q=(-(a%b)).numer()
  a,b=b,(P(q)/q.content() if q else P([]))
 if a.degree()>0:raise ValueError("vanishing guard")
 return s
def lcalc(pt,pretty=False):
 def bivar(poly):
  res=[P([]) for i in range(7)]
  for m,c in poly.subs(pt).to_dict().items():
   res[m[6]]+=c*z**m[3]
  return res
 p=bivar(pp)
 assert p[5]==112
 def div(vs):
  vs=vs.copy()
  while len(vs)>5:
   h=vs.pop()/112
   for j in range(5):
    vs[len(vs)-5+j]-=h*p[j]
  return vs
 d,b=map(lambda h:div(bivar(h)),[dd,bb])
 mat=[d]
 for i in range(1,5):mat.append(div([P([])]+mat[-1]))
 g=small_det(mat)
 h=small_det(mat[:4]+[b])
 if pretty:return g,h
 if g.degree()!=51 or g.gcd(g.derivative()).degree()!=0:raise ValueError("degree")
 return it(g,h)

def total(pt):
 ar=setup(pt)
 if not ar[0] or not ar[1] or not pt[20] or not pt[33]:raise ValueError("zero label")
 n,i,j=gc(pt,ar)
 a,b=z9(pt)
 f,g,h=others(pt,ar[0])
 m=lcalc(pt)
 val=21-sg(pt[33])+2*a-m-n+2*h+f+g+2*(2+i+j)+2*b
 assert val%2==0
 return val//2,[a,m,n,h,f,g,i,j,b]

sample=[-1,1,1,-1,-3,-1,-1,8,3,1,-3,-3,-1,-3,-1,3,3,-3,2,-3,-2,-1,3,-2,-2,-3,1,-3]


def intervals(pt):
 # Independent rational sign isolation for all terms. The J5,J6 formulae
 # here keep their actual denominators; the Sturm path clears both.
 H=pt[20]*pt[21]-sp.Rational(4*pt[18],3)
 tau=pt[34]
 labels={names[i]:v for i,v in pt.items()}
 labels[sp.Symbol("H")]=H
 def pair(p0,q0,var=x):
  return (sp.Poly(sp.cancel(f.subs(labels)),var,domain=sp.QQ) for f in (p0,q0))
 def signs(r,c):
  roots=r.intervals(eps=sp.Rational(1,10**60))
  assert r.gcd(r.diff()).degree()==0 and all(k==1 for I,k in roots)
  return [tuple(ray.sign(ray.eval1(h,I)) for h in c) for I,k in roots]
 p0,m=pair(N,M)
 sx=sp.Poly(x,x)
 f,g=pair(F,G)
 j5=-sg(tau)*sum(a[0] for a in signs(p0,[sx*p0.diff()*m]))
 j6=sum(a[0] for a in signs(f,[sx*f.diff()*g]))
 e,y=pair(E,Y,d0)
 cs=signs(e,[y])
 chi=int(len(cs)==2 and cs[0]!=cs[1])
 a0=(pt[21]-x)/4
 b0=(pt[20]-H/x)/4
 poly=sp.Poly(sp.cancel(gg.symbols(Ber.subs(pt)).subs({names[5]:b0,names[6]:a0})*x**3),x)
 n=len(signs(poly,[]))
 hh=[sp.S.One]
 for i in range(1,12):
  hh.append(sp.expand(((pt[23-i] if i>1 else 0)-x*pt[35-i]/tau-sum(hh[j]*hh[i-j] for j in range(1,i)))/2))
 f,g,h=map(lambda j:sp.Poly(j,x),hh[-3:])
 crit=3*(4*h-2*sx*g)**2-50*(sx*g)**2
 terms=signs(f,[sx,g,f.diff(),crit])
 z9v=sum(i*j for a,b,i,j in terms if a*tau>0)
 st,cut=gg.components(pt)
 return [-sg(f.nth(0)*tau),5,n,chi,j5,j6,st,cut,z9v]


def verify():
 # The 51-point rows do not use R14. Check once by the independent
 # bivariate resultant and interval implementation.
 assert ray.signed(sample[:15],pp,dd,bb,qq,51)==(3,4,1,5)
 cases=[(1,0,[-1,5,4,0,-1,0,-1,-4,-1]),
        (2,-1,[-1,5,4,0,-3,0,-1,-4,-1]),
        (5,3,[-1,5,4,0,-1,2,1,-4,-1])]
 for r14,want,expected in cases:
  pt=dict(enumerate(sample,7))
  pt[33]=r14
  ans,terms=total(buildpt(pt))
  print("R14",r14,"index",ans,"terms",terms)
  assert ans==want and terms==expected and intervals(pt)==terms
 print("Three open cells, all signs independently checked.")


if __name__=="__main__":
 verify()
