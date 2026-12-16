"""R18. All coefficient transforms over the integers. Python 3 + SymPy."""
assert __debug__
import sympy as R
from math import comb
u,z,b,y,X,Y=R.symbols("u z b y X Y")
def qfun(t,s,h):
 a=(3*(2-s)-3*(4-s)*t+h*((6-s)*(1+t)-4*(3-s)*t**3+2*(3-s)*t**4))
 b=s*(1+t)+4*(3-s)*t**3-2*(3-s)*t**4-3*h*(4-s-(2-s)*t)
 d=(3-s)*(1-h)*(s*(1-h*t**3)-(6-s)*(h-t**3))
 return a,b,d

def verify_system():
 t,s,h,c=R.symbols("t s h c",positive=True)
 def col(i,x):return R.Matrix([1,i,x,i*x])
 M=R.Matrix.hstack(col(0,1),-col(s,t**3/h),col(3,t**3),col(6-s,t**3*h))
 rhs=col(2,t**2)*t**3*(c+t)+col(4,t**4)*t**2*(1+c*t)
 det=R.factor(M.det())
 E,X,U,V=[R.factor(R.Matrix.hstack(*(rhs if i==j else M[:,i] for i in range(4))).det()) for j in range(4)]
 A,B,D=qfun(t,s,h)
 assert R.factor(E-(1-c)*E.subs(c,0))==0
 assert R.factor((3-s)*(V*t**3*(c+h)+X*(t**3/h+c*t**3))-3*E*(1+c*t**3))==0
 assert R.factor(X.subs(c,0)*D-det*t**2*h*(1-t)*A)==0
 assert R.factor(V.subs(c,0)*D-det*t**2*(1-t)*B)==0
 assert R.factor(3*E.subs(c,0)*D-det*t**5*(3-s)*(1-t)*(A+h*B))==0
 assert R.factor(3*U.subs(c,0)*D-det*t**2*(6*t*D+s*(1-t)*A-(6-s)*h*(1-t)*B))==0
 print("double contacts: PASS")
verify_system()
def coeffs(P,box):
 p=R.Poly(R.expand(P),*(k[0] for k in box))
 # simultaneous Mobius substitution
 den,c=p.clear_denoms()
 assert den>0 and all(va.is_Integer for va in c.coeffs())
 pp={m:int(val) for m,val in c.terms()}
 s=p.degree_list()
 for i,(var,u0,k0,u1,k1) in enumerate(box):
  n=s[i]
  mat=[[sum(comb(j,l)*comb(n-j,e-l)*u0**(j-l)*k0**(n-j-e+l)*u1**l*k1**(e-l) for l in range(max(0,e-n+j),min(j,e)+1)) for e in range(n+1)] for j in range(n+1)]
  A={}
  for a,val in pp.items():
   for e,f in enumerate(mat[a[i]]):
    if f: 
     k=a[:i]+(e,)+a[i+1:]
     A[k]=A.get(k,0)+f*val
  pp=A
 return s,pp
def test(label,polys,box):
 if not isinstance(polys,list):polys=[polys]
 for i,P in enumerate(polys):
  deg,p=coeffs(P,box)
  bad=[k for k,j in p.items() if j<0]
  assert not bad and any(p.values()),(label,i,bad[:5])
  print(label+str(i),deg,sum(x>0 for x in p.values()),"PASS")
t=u*u;s=1+z/2
v=1-z+z*u
hlo=t*t
hhi=u**3*((1-z)*u+z)*v
h=hlo+b*(hhi-hlo)
a0,b0,d0=qfun(t,s,0)
a1,b1,d1=qfun(t,s,1)
D=(3-s)*(v-h)*(s*(v-h*t**3)-(6-s)*(h-v*t**3))
A=a0*v+(a1-a0)*h
B=b0*v+(b1-b0)*h
small=[B,D-(1-t)*B*(3-s)*v,3*(3-s)*B-2*(1+4*t)*A,3*(2-s)*B*v-s*(1+t)**2*(A*v+h*B)]
uni=(u,0,1,7,8);sn=(z,0,1,1,1);br=(b,0,1,1,1)
test("small",small,[uni,sn,br])

t=u*u
a=t*t*(1+4*t)/3
dstar=R.Rational(1,3)+(2-R.Rational(10,9)*u)*2*t*(1+4*t)/3
G=(1+a)*((1+a)*dstar-R.Rational(20,9)*t*t)
for ll,rr in zip([(0,1),(1,2)],[(1,2),(7,8)]):
 test("bound",G-R.Rational(25,28)*dstar,[(u,*ll,*rr)])
test("ratio",R.prod(6-s-i for i in range(5))*s-R.Rational(23,50)*120*(3-s)*(2-s),[sn])
for ll,rr in zip([(0,1),(1,2)],[(1,2),(7,8)]):
 test("mono",[(1+t)-(3-4*t)*(3*t-10*t*t/3+t**3),(1+t)-(3-4*t)*(5*t/2-2*t*t+t**3),2*(1+t)-(3-4*t)*(2*t+2*t**3)],[(u,*ll,*rr)])
for ll,rr in zip([(0,1),(3,10),(7,20)],[(3,10),(7,20),(1,0)]):
 test("low",[(1+y)-100*y*y*(1-2*y)/3],[(y,*ll,*rr)])
# clear high A=21/(5(1+t)^2), R>=.46 (1+t)^2
t=u
phi=(1+y*y)*(1+t*y/12+R.Rational(23,50)*(1+t)**2*y)*(1+t)**2 -R.Rational(14,15)*(2*(1+t)*y-1)**2*(1+t*y/12)
ys=[(0,1),(2,1),(3,1),(1,0)]
for l,r in zip(ys,ys[1:]):test("high",phi,[(u,0,1,3,4),(y,*l,*r)])

