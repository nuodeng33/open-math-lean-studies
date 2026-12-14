"""J44AN: exact rational zero-level and readout tests on A/B/C.
Requires python-flint. --cross also imports the fixed upstream output maps.
"""
from flint import fmpq as Q, fmpq_poly as Poly, fmpq_mat as Mat
import sys
if not __debug__: raise RuntimeError("assertions required")
X=Poly([0,1]); E=(0,1,2,4)
def ep(a):return sum((i*X**k for i,k in zip(a,E)),Poly())
def res(u,v):return (u%v)[v.degree()-1]/v[v.degree()]
def head(Y):
 x,y=Y[30]/2,Y[29]/2
 z=Y[27]/2-x*y
 return x,y,z
def quad(Y,A,B):
 x,y,z=head(Y)
 return 5*A*B/2-y*A-x*B+2*z/3
def Dplain(A,B,c):return X**8+A*X**6+B*X**5+c*X**3
def root(F):
 n=F.degree()//2
 assert 2*n==F.degree() and F[2*n]==1
 M=X**n
 for i in range(n-1,-1,-1):M+=(F-M**2)[n+i]*X**i/2
 return M
def direct(key,v):
 if key=="A":
  from a_orientation import ordered
  return ordered(v+[0]*4)[0]
 from tail_signs import output,b_output
 return (output(v+[0]*4,-1) if key=="C" else b_output(v+[0]*4))

def vgen(jj):
 return [(23*i+19*jj*i*i)%103-51 for i in range(27)]

def check_sources(key,v):
 vq=list(map(Q,v))
 if key=='A':
  A,B,z,d,f,t6,t5,t3,a,b,w,h,m8,m6,m5,m4,m3,m2,m1,m0,q,j,n4,n2,n1,r,s=vq
  D=Dplain(A,B,z)
  T=X**12+d*X**10+f*X**9+(z+A*f+B*d-2*A*B)*X**7+t6*X**6+t5*X**5+t3*X**3
  M=(T+w*D)*(X**4+a*X**2+b*X)+h*T+Poly([m0,m1,m2,m3,m4,m5,m6,0,m8])
  N=q*T+j*D+n4*X**4+n2*X**2+n1*X
  Y=M**2-N**2+r*T+s*D
  eta=[A,B,d,f,w,q,j,n4,n2,n1]; t=eta+[r,s]+[Q(0)]*4
 else:
  A,B,d4,z,d2,d1,d0,d,f,m8,m6,m5,m4,m3,m2,m1,m0,q,n4,n2,n1,a,v4,v2,v1,v0,b=vq
  D=Dplain(A,B,z)+d4*X**4+d2*X**2+d1*X+d0
  M=X**12+d*X**10+f*X**9+(z+A*f+B*d-2*A*B)*X**7+Poly([m0,m1,m2,m3,m4,m5,m6,0,m8])
  N=q*D+n4*X**4+n2*X**2+n1*X
  V=v4*X**4+v2*X**2+v1*X+v0
  eta=[A,B,d4,d2,d1,d0,q,n4,n2,n1]
  vE=[V[i] for i in E]
  if key=="B":
   Y=D*(M*M-(N+a)**2)+V*(M+N+a)+b*D
   t=eta+[b-a*a,-2*a]+vE+[a*t0 for t0 in vE]
  else:
   Y=D*(M*M-N*N+a*D+V)+b*M
   t=eta+[a]+vE+[b]+[Q(0)]*4
 if "--cross" in sys.argv:
  O=direct(key,v); assert all(Y[i]==int(O[i]) for i in range(33))
 # Canonical target: shift E on the readout side as well.
 for k,i in enumerate(E):
  t[k-4]-=Y[i]; Y-=Y[i]*X**i
 return Y,t,D,M,N

def data(key,Y,t):
 w=t[10:-4]; e0=ep(t[-4:]); x,y,z=head(Y)
 if key=="A":
  A,B,d,f,nu,q,j,n4,n2,n1=t[:10]
  a,b=x-d,y-f; g=z-a*f-b*d
  D=Dplain(A,B,g-A*f-B*d+2*A*B)
  S=root(Y); gam=S[12]-a*d-nu
  T=X**12+d*X**10+f*X**9+g*X**7; l=X**4+a*X**2+b*X
  for i in (6,5,3):
   T+=(S-(T+nu*D)*l-gam*T)[i+4]*X**i
  N=q*T+j*D+n4*X**4+n2*X**2+n1*X
  d0=X**0; B0=Poly(); Pi=N*N-w[0]*T-w[1]*D-e0
  M=root(Y+N**2); cols=[T,D]; h=D[3]-A*b-B*a+2*a*b
  assert M[11]==z
  for i in (12,10,9,7):
   assert (M-(T+nu*D)*l-gam*T)[i]==0
 else:
  A,B,d4,d2,d1,d0,q,n4,n2,n1=t[:10]
  D=Dplain(A,B,quad(Y,A,B))+d4*X**4+d2*X**2+d1*X+d0
  d0=D; N=q*D+n4*X**4+n2*X**2+n1*X
  M=root(Y//D+N*N)
  assert M[7]==D[3]+A*M[9]+B*M[10]-2*A*B
  h=res(D*D,M)
  if key=="B":
   V=ep(w[2:]); B0=V/2
   Pi=D*N**2-w[0]*D-w[1]*D*N-N*V-e0
   cols=[D,D*N]+[(M+N)*X**i for i in E]
  else:
   B0=Poly([w[-1]/2])
   Pi=D*N**2-w[0]*D**2-D*ep(w[1:5])-e0
   cols=[D**2]+[D*X**i for i in E]+[M]
 J=d0*M; R=Y+Pi-d0*M**2-2*B0*M
 R0=Y-d0*(M**2-N**2)
 assert R==R0-sum((z*c for z,c in zip(w,cols)),Poly())-e0
 assert R.degree()<J.degree()==len(t)
 return R,J,cols,d0,B0,Pi,D,M,N,h
def gram(cols,J):
 return Mat([[res(a*b,J) for a in cols] for b in cols])

def scalar(key,Y,t):
 R,J,L,D,B,pi,_,M,N,h=data(key,Y,t); m=len(t); l=34
 # Z=M+U/X^l; solve 2*(J+B)*U*X^l+D*U^2=R*X^(2l)
 U=Poly()
 for i in range(1,l+1):
  err=R*X**(2*l)-2*(J+B)*U*X**l-D*U**2
  U+=err[m+2*l-i]*X**(l-i)/2
 Z=M*X**l+U
 psi=(2*D*Z**3/3+B*Z**2*X**l)[3*l-1]
 assert psi==((J+B)*X**l*U**2+2*D*U**3/3)[3*l-1]
 return psi,U,l
def dres(key,Y,t):
 # A component R_i has weight 32-i. Every free variable has weight >=2.
 from math import comb
 r=data(key,Y,t)[0]; cols=[]
 for j in range(len(t)):
  v=t[:]; diff=Poly()
  for k in range(1,17):
   v[j]=t[j]+k
   diff+=(data(key,Y,v)[0]-r)*Q((-1)**(k+1)*comb(16,k),k)
  cols.append([diff[i] for i in range(len(t))])
 return Mat(cols).transpose()
def neg(G):
 # Exact rational inertia. For a zero diagonal swap to a nonsingular
 # 2-by-2 block, which has one positive, one negative eigenvalue.
 def schur(order,k):
  A=sub(G,order[:k],order[:k]); B=sub(G,order[:k],order[k:])
  return sub(G,order[k:],order[k:])-B.transpose()*A.inv()*B
 m=G.nrows()
 if m==0:return 0
 J=list(range(m))
 for i in J:
  if G[i,i]:
   return int(G[i,i]<0)+neg(schur([i]+[j for j in J if j!=i],1))
 k=next(j for j in J if G[0,j])
 return 1+neg(schur([0,k]+[j for j in J if j not in (0,k)],2))
def sub(T,i,j):
 if len(i)==0 or len(j)==0:return Mat(len(i),len(j))
 return Mat([[T[u,v] for v in j] for u in i])
def null(T):
 A,d=T.rref(); assert d==T.nrows()
 pp=[next(j for j in range(T.ncols()) if A[i,j]) for i in range(d)]
 free=[j for j in range(T.ncols()) if j not in pp]
 V=Mat(T.ncols(),len(free))
 for j,k in enumerate(free):
  V[k,j]=1
  for i,h in enumerate(pp):V[h,j]=-A[i,k]
 assert not any((T*V).entries())
 return V
def run(key,k):
 Y,t,D,M,N=check_sources(key,vgen(k)); m=len(t)
 R,J,L,d0,B0,Pi,D1,M1,N1,h=data(key,Y,t)
 assert R==0 and (D,M,N)==(D1,M1,N1) and h
 G=gram(L,J)
 assert G.rank()==dict(A=2,B=6,C=4)[key]
 if key=='A':assert G.det()==-h*h
 if key=='C':assert sub(G,range(4),range(4)).det()==h*h
 if key=='B':assert G.det()
 assert scalar(key,Y,t)[0]==0
 # Perturb readouts arbitrarily on the same constrained high manifold.
 z=t[:10]+[t[i]+2*i+1 for i in range(10,m)]
 F=Y+sum((i+1)*X**i for i in [3,5,6,8])
 R1=data(key,F,z)[0]; psi,U,l=scalar(key,F,z)
 assert all(not U[l-1-i] for i in E)
 assert 4*psi==res(R1**2,J)
 # Off the high manifold: target derivative from the original 3/2 action.
 z=[ti+i+1 for i,ti in enumerate(t)]
 dy=sum((i+1)*X**i for i in range(3,m) if i not in E)
 _,U,l=scalar(key,Y,z)
 vals=[scalar(key,Y+j*dy,z)[0] for j in [-2,-1,1,2]]
 assert (vals[0]-8*vals[1]+8*vals[2]-vals[3])/12==(dy*U)[l-1]
 # All derivatives against all residual coefficients at actual solutions.
 Jt=dres(key,Y,t)
 assert Jt.det()
 W=gram([X**i for i in range(m)],J+B0)
 Hess=Jt.transpose()*W*Jt/2
 assert Hess.det() and neg(Hess)==m//2
 # Eliminate the nonsingular readout block and restrict to the
 # tangent of all remaining multiplier constraints. No floating SVD.
 a=list(range(10))
 b=list(range(10,14 if key=="C" else m-4))
 c=list(range(b[-1]+1,m))
 G0=sub(Hess,b,b); assert G0==sub(G,range(len(b)),range(len(b)))/2
 T=sub(Hess,a+c,b)
 H=sub(Hess,a+c,a+c)-T*G0.inv()*T.transpose()
 cc=list(range(10,10+len(c)))
 assert not any(sub(H,cc,cc).entries())
 V=null(sub(H,cc,a))
 Hred=V.transpose()*sub(H,a,a)*V
 nr=neg(Hred)
 assert Hred.det() and Hred.nrows()==(4 if key=="C" else 6)
 assert nr==m//2-len(c)-neg(G0)
 assert (-1)**nr==(-1 if key=="A" else (1 if key=="C" or G.det()>0 else -1))
 return (G.rank(),m//2,Hred.nrows(),nr)
for key in 'ABC':
 out=[run(key,k) for k in range(1,5)]
 print(key,'(readout rank, full index, reduced dimension, reduced index)',*out)
print('12 exact cases: direct parametrization, 3/2 action, derivatives, full and reduced Hessians OK')
