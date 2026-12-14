"""J44AK. Common ordered scalar q: direct ordered chart/cofactor checks.
No computation of the full eliminants or of a positive-definite witness.
"""
import sys, math
from fractions import Fraction
from flint import fmpz_mpoly_ctx as Ctx, nmod_mat
if not __debug__:raise RuntimeError("run without -O")
S=Ctx.get(["x"+str(i) for i in range(27)]+["X"],ordering="lex")
*H,X=S.gens()
I=[3,*range(5,31)]
Ywt=[32-i for i in I]
base=[2,3,4,5,6,7,8,2,3,4,6,7,8,9,10,11,12,4,8,10,11]
Wt={"A":[2,3,5,2,3,6,7,9,2,3,4,4,8,10,11,12,13,14,15,16,4,8,12,14,15,20,24],
    "B":base+[12,16,18,19,20,24],"C":base+[16,20,22,23,24,20]}
def chart(key):
 if key=="A":
  A,B,chi,d,f,t6,t5,t3,a,b,w,h,m8,m6,m5,m4,m3,m2,m1,m0,q,j,n4,n2,n1,r,s=H
  D=X**8+A*X**6+B*X**5+chi*X**3
  T=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7+t6*X**6+t5*X**5+t3*X**3
  M=(T+w*D)*(X**4+a*X**2+b*X)+h*T+m8*X**8+m6*X**6+m5*X**5+m4*X**4+m3*X**3+m2*X**2+m1*X+m0
  N=q*T+j*D+n4*X**4+n2*X**2+n1*X
  return M**2-N**2+r*T+s*D,N,20,list(range(20,25))
 A,B,c4,chi,c2,c1,c0,d,f,m8,m6,m5,m4,m3,m2,m1,m0,q,n4,n2,n1,a,v4,v2,v1,v0,b=H
 D=X**8+A*X**6+B*X**5+c4*X**4+chi*X**3+c2*X**2+c1*X+c0
 T=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7
 M=T+m8*X**8+m6*X**6+m5*X**5+m4*X**4+m3*X**3+m2*X**2+m1*X+m0
 N=q*D+n4*X**4+n2*X**2+n1*X
 V=v4*X**4+v2*X**2+v1*X+v0
 if key=="B":
  N+=a
  return D*(M*M-N*N)+V*(M+N)+b*D,N,17,list(range(17,22))
 return D*(M*M-N*N+a*D+V)+b*M,N,17,list(range(17,21))
def coef(g,i):
 return S.from_dict({e[:-1]+(0,):z for e,z in g.to_dict().items() if e[-1]==i})
def direct(key,v):
 if key=="A":
  from a_orientation import ordered
  return ordered(v+[0]*4)[0]
 from tail_signs import output,b_output
 return (output(v+[0]*4,-1) if key=="C" else b_output(v+[0]*4))
def check(key):
 g,U,q,flip=chart(key)
 w=Wt[key]
 jW=sum(Ywt)-sum(w)
 assert jW=={"A":160,"B":157,"C":141}[key]
 assert coef(U,12 if key=="A" else 8)==H[q] and w[q]==4
 assert coef(g,32)==1 and not coef(g,31)
 assert all(sum(a*b for a,b in zip(e,w+[1]))==32 for e in g.to_dict())
 assert all(not coef(g,i).derivative(q) for i in (30,29,28))
 assert coef(g,24).derivative(q)==-2*H[q]
 assert all(not coef(g,i).derivative(q) for i in (27,26,25))
 assert (all(sum(e[j] for j in flip)%2==0 for e in g.to_dict() if e[-1] in I))==(key!="B")
 cols=[coef(g,i) for i in I]
 v=[(23*i+19*i*i)%103-51 for i in range(27)]
 J=nmod_mat([[int(f.derivative(k)(*v,0))%101 for k in range(27)] for f in cols],101)
 assert J.det()
 p=3
 M=nmod_mat([[int(J[i,j]) for j in range(27) if j!=q] for i,k in enumerate(I) if k!=p],101)
 assert M.det()
 assert jW+w[q]-(32-p)==jW-25
 print(key,"q index",q,"mod 101: J",J.det(),"minor (Y3,q)",M.det(),"minor weight",jW-25)
 if "--cross" in sys.argv:
  for r in range(1,5):
   v=[(23*i+19*r*i*i)%103-51 for i in range(27)]
   y=direct(key,v)
   assert all(f(*v,0)==int(y[k]) for f,k in zip(cols,I))
   for a in (-2,-1,1,2):
    u=v.copy();u[q]+=a
    z=direct(key,u)
    assert all(int(z[k])==f(*u,0) for f,k in zip(cols,I))
  print(key,"direct ordered upstream outputs and q variations: 20/20")
 rat=Fraction(math.prod(Ywt),math.prod(w))
 print(key,"Hilbert bounds: W <=",int(4*rat),"degree_q <=",int(rat))
 return int(4*rat),int(rat)
bounds=[check(k) for k in "ABC"]
assert tuple(map(sum,zip(*bounds)))==(14973656,3743413)
print("PASS: scalar and weights only. The union verdict remains open.")

