"""One residual space, three exact real root-factor tests.
All outputs are checked on the original gate polynomials. No numerical roots.
"""
from flint import fmpq as Q, fmpq_poly as Poly
import sys
if not __debug__: raise RuntimeError("assertions must run")
X=Poly([0,1]); E=(0,1,2,4); low=(8,6,5,3)
def narrow(f):
 assert all(f[i]==0 for i in range(f.degree()+1) if i not in E)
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
def logvec(F,n=13):
 # coefficient at X^(-j-1) of log(F/X^deg F).
 d=F.degree(); assert F[d]==1
 out=[]
 for i in range(1,n+1):
  out.append((i*(F[d-i] if i<=d else Q(0))-sum(j*out[j-1]*F[d-i+j] for j in range(max(1,i-d),i)))/i)
 return out
def common(Y,R,P,F):
 assert Y==R+P*F and R.degree()==8 and not R[7]
 assert Y.degree()==32 and Y[32]==1 and not Y[31]
 assert F[F.degree()]==P[P.degree()]==1
 return R[8],*(R[i]/R[8] for i in low[1:])
def Acheck(Y,R,P,F):
 rho,U,V,J=common(Y,R,P,F)
 x,y,z=head(Y)
 assert P.degree()==16
 m=[(a-b)/2 for a,b in zip(logvec(P),logvec(F))]
 assert all(not m[i] for i in E)
 q=m[3]; assert q and q*m[8]==2*m[5]*m[6]
 a,b=-m[5]/q,-m[6]/q; ss=a*a-m[7]/q
 field=[Q(1),x-U,y-V,z-J-y*U-x*V+2*U*V]
 assert not sum(m[i]*j for i,j in zip(low,field))
 form=[2*(J-U*V+x*y-z), V-y, U-x, Q(2)]
 assert not sum(j*k for j,k in zip(form,field))
 n=[m[i+4]+a*m[i+2]+b*m[i+1]+ss*m[i] for i in range(9)]
 d=2*m[6]-q*form[1]; assert d and n[6]
 delta=n[6]/d
 assert all(n[i]==delta*(2*m[i]-q*f) for i,f in zip(low,form))
 assert all(not n[i] for i in E)
 M=(P+F)/2; W=(P-F)/(2*q); D=Dplain(U,V,J)
 e=X**4+a*X**2+b*X
 H=M-W*(e+ss)
 assert H.degree()<=10 and H[10]==-n[5]/q and H[9]==-n[6]/q
 assert H[7]==U*H[9]+V*H[10]
 j=q*W[8]; gamma=ss-delta; omega=delta+j/q
 T=W-W[8]*D-sum(W[i]*X**i for i in E)
 assert T[7]==J+U*T[9]+V*T[10]-2*U*V
 tail=M-(T+omega*D)*e-gamma*T
 assert tail.degree()<=8 and not tail[7]
 N=q*(W-W[0]); r=-2*q*q*W[0]; s=rho+r*j/q
 narrow(Y-(M*M-N*N+r*T+s*D))
 return q,D,T,M,delta,r,s

def b_action(R,P,F):
 # Actual first derivatives of res(PF(log F-log P)+R log(R/rho))
 # in the four E directions. Series at infinity stop at order 33.
 def tangent_log(A,B,n):
  d=A.degree()
  assert B.degree()<d
  coeff=[Q(0)]
  for j in range(1,n+1):
   z=B[d-j] if d>=j else Q(0)
   coeff.append((z-sum(A[d-i]*coeff[j-i] for i in range(1,min(j,d)+1)))/A[d])
  return coeff[1:]
 def res_product(G,s):
  return sum(G[j]*s[j] for j in range(G.degree()+1))
 k,v,w=P.xgcd(F)
 assert k==1
 f,p,r=logvec(F,33),logvec(P,33),logvec(R/R[8],9)
 for j in E:
  dR=X**j; dP=(-dR*w)%P; dF=(-dR-F*dP)//P
  dT=F*dP+P*dF
  assert dT==-dR
  dlF=tangent_log(F,dF,33); dlP=tangent_log(P,dP,33); dlR=tangent_log(R,dR,9)
  g0=res_product(dT,[i-j0 for i,j0 in zip(f,p)])+res_product(F*P,[i-j0 for i,j0 in zip(dlF,dlP)])
  g1=res_product(dR,r)+res_product(R,dlR)
  assert g0+g1==0 and g0+g1==-(f[j]-p[j]-r[j])
  if j==1:assert g0-g1==-2*R[6]/R[8]

def Bcheck(Y,R,P,F):
 b_action(R,P,F)
 rho,A,B,J=common(Y,R,P,F)
 x,y,z=head(Y); k=x-3*A/2; l=y-3*B/2
 assert P.degree()==12 and J==quad(Y,A,B)
 assert all(not (u-v-w) for i,(u,v,w) in enumerate(zip(logvec(F,5),logvec(P,5),logvec(R/rho,5))) if i in E)
 assert not P[11] and (P[10],P[9],P[7])==(A+k,B+l,J+A*l+B*k)
 h=J-A*l-B*k+2*k*l
 assert h
 T,tail=divmod(F,P)
 alpha=tail[11]/h
 Z=X**4+(A-k)*X**2+(B-l)*X
 D0=T-T[0]-alpha*Z
 assert not D0[7] and (D0[6],D0[5],D0[3])==(A,B,J)
 B0,H=divmod(F,D0)
 narrow(B0-P-alpha*D0)
 C0=F//(D0**2)
 assert C0==X**4+k*X**2+l*X+P[8]-D0[4]-A*k+alpha
 theta=B0-D0*C0
 assert theta[6] and not theta[7]
 t=H[6]/theta[6]
 D=D0+t
 W,V=divmod(F,D)
 assert V==H-t*theta+t*t*C0
 narrow(V); e=W-P-alpha*D
 narrow(e)
 M=(P+W)/2; N=P-M
 assert M[7]==J+A*l+B*k
 narrow(Y-(D*(M*M-N*N)+V*(M+N)+rho*D))
 return -alpha/2,D,M,N,V
def Ccheck(Y,R,D,F):
 rho,U,V,J=common(Y,R,D,F)
 x,y,z=head(Y)
 A,B=D[6],D[5]; k=x-3*A/2; l=y-3*B/2; L=X**4+k*X**2+l*X
 assert D.degree()==8 and not D[7] and D[3]==quad(Y,A,B) and J==quad(Y,U,V)
 h=D[3]-A*l-B*k+2*k*l; assert h
 Mstar=root(F)
 K=-(F-Mstar*Mstar)[11]/h
 assert K>0
 M0=root(F+K*D**2); Q0=F+K*D**2-M0**2
 narrow(M0-Mstar)
 assert not Q0[11] and not Q0[7]-B*Q0[10]-A*Q0[9]
 u=M0//D; Theta=M0%D
 assert Theta.degree()==6 and u==L+u[0]
 beta=(R[6]-rho*A)/Theta[6]
 narrow(R-rho*D-beta*Theta)
 S=-(Q0[10]*X**2+Q0[9]*X)/2
 def pi(G):
  assert G.degree()<=8 and not G[7]
  return [G[i]-G[8]*D[i] for i in (6,5,3)]
 U0=pi(L*L); V0=pi(2*L*S-2*K*Theta)
 H0=pi(K*(Q0+2*D*S)+S**2)
 den=U0[0]*V0[1]-U0[1]*V0[0]; assert den
 w=-(U0[0]*H0[1]-U0[1]*H0[0])/den
 assert all(not (a*w*w+b*w+c) for a,b,c in zip(U0,V0,H0))
 M=M0+w; Nq=K*D+w*L+S
 G=F-M*M+Nq**2/K
 kap=G[8]
 Vread=G-kap*D-beta*(u)+rho
 narrow(Vread)
 narrow(Y-(D*(M*M-Nq**2/K+kap*D+Vread)+beta*M))
 return K,M,Nq,kap,Vread,beta

def tests(key,Y,R,P,F):
 """Evaluate on the guarded open, without assuming test values zero."""
 x,y,z=head(Y)
 tau=R[8]; U,V,J=(R[i]/tau for i in low[1:])
 cone=J-quad(Y,U,V)
 if key=='A':
  m=[(a-b)/2 for a,b in zip(logvec(P),logvec(F))]
  q=m[3]; a,b=-m[5]/q,-m[6]/q; ss=a*a-m[7]/q
  v=[Q(1),x-U,y-V,z-J-y*U-x*V+2*U*V]
  form=[2*(J-U*V+x*y-z), V-y, U-x, Q(2)]
  n={i:q*q*(m[i+4]+a*m[i+2]+b*m[i+1]+ss*m[i]) for i in low}
  D={i:tau*tau*(2*m[i]-q*f) for i,f in zip(low,form)}
  vals=[q*m[i] for i in E]+[q*m[8]-2*m[5]*m[6],q*tau*tau*sum(m[i]*e for i,e in zip(low,v)),n[5]*D[6]-n[6]*D[5],n[8]*D[6]-n[6]*D[8]]
  return vals,(tau*q*D[6]*n[6])**2
 if key=='B':
  k,l=x-3*U/2,y-3*V/2
  h=J-U*l-V*k+2*k*l
  T,t=divmod(F,P); alpha=t[11]/h
  D=T-T[0]-alpha*(X**4+(U-k)*X**2+(V-l)*X)
  b=[i-j-k0 for i,j,k0 in zip(logvec(F,5),logvec(P,5),logvec(R/tau,5))]
  H=F%D; theta=F//D-D*(F//(D**2))
  hr=tau*tau*h
  vals=[cone]+[b[i] for i in E]+[H[7],H[5]*theta[6]-H[6]*theta[5],H[3]*theta[6]-H[6]*theta[3]]
  return vals,(tau*hr**2*theta[6])**2
 D=P; A,B=D[6],D[5]; k=x-3*A/2; l=y-3*B/2; L=X**4+k*X**2+l*X
 h=D[3]-A*l-B*k+2*k*l
 Mstar=root(F); Theta=Mstar%D
 cross=Theta[3]+(y-5*B/2)*Theta[6]+(x-5*A/2)*Theta[5]
 K=-(F-Mstar*Mstar)[11]/h
 M0=root(F+K*D**2); W=F+K*D**2-M0**2
 S=-(W[10]*X**2+W[9]*X)/2
 def pi(G):return {i:G[i]-G[8]*D[i] for i in (6,5,3)}
 a0,b0,c0=pi(L**2),pi(2*L*S-2*K*Theta),pi(K*(W+2*D*S)+S**2)
 d=a0[6]*b0[5]-a0[5]*b0[6]; w=(a0[5]*c0[6]-a0[6]*c0[5])/d
 guard=tau*a0[6]*h*(h*d)*Theta[6]*Theta[5]*(R[6]-tau*A)*cross
 vals=[cone,D[7],D[3]-quad(Y,A,B),*(Theta[6]*(R[i]-tau*D[i])-Theta[i]*(R[6]-tau*A) for i in (5,3)),W[7]-B*W[10]-A*W[9],*(a0[i]*w*w+b0[i]*w+c0[i] for i in (6,3))]
 return vals,guard**2*K
def modular_jac(key,Y,R,P,F):
 from flint import nmod_poly,nmod_mat
 p=65521
 def mod(a):return (int(a.numerator)*pow(int(a.denominator),-1,p))%p
 def pol(T):return nmod_poly([mod(T[j]) for j in range(T.degree()+1)],p)
 def lift(f):return Poly([int(a) for a in f])
 x=nmod_poly([0,1],p); A,B=pol(P),pol(F)
 u,v,w=A.xgcd(B);assert u==1
 J=[]
 for i in (0,1,2,3,4,5,6,8):
  dp=(-x**i*w)%A; df=(-x**i-B*dp)//A
  assert dp*B+df*A==-x**i
  vals,guard=tests(key,Y,R+p*X**i,P+p*lift(dp),F+p*lift(df))
  assert mod(guard)
  J.append([mod(a/p) for a in vals])
 j=nmod_mat(J,p).det()
 assert j
 return int(j)
def scale(g,d,t):
 return Poly([g[i]*Q(t)**(d-i) for i in range(g.degree()+1)])
def verify(key,Y,R,P,F):
 vals,H=tests(key,Y,R,P,F)
 assert len(vals)==8 and not any(vals) and H>0
 w={'A':204,'B':272,'C':210}[key]
 scaled=[scale(v,d,2) for v,d in zip([Y,R,P,F],[32,32,P.degree(),F.degree()])]
 v,h=tests(key,*scaled);assert not any(v) and h==H*2**w
 if key=='A':assert (vals,H)==tests(key,Y,R,F,P)
 return modular_jac(key,Y,R,P,F)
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
  Np=N-r/(2*q); P,F=M+Np,M-Np; R=Y-P*F
  assert Acheck(Y,R,P,F)==(q,D,T,M,w-j/q,r,s)
 else:
  A,B,d4,z,d2,d1,d0,d,f,m8,m6,m5,m4,m3,m2,m1,m0,q,n4,n2,n1,a,v4,v2,v1,v0,b=vq
  D=Dplain(A,B,z)+d4*X**4+d2*X**2+d1*X+d0
  M=X**12+d*X**10+f*X**9+(z+A*f+B*d-2*A*B)*X**7+Poly([m0,m1,m2,m3,m4,m5,m6,0,m8])
  N=q*D+n4*X**4+n2*X**2+n1*X
  V=v4*X**4+v2*X**2+v1*X+v0
  if key=="B":
   N+=a
   P=M+N; F=D*(M-N)+V; R=b*D
   Y=D*(M*M-N*N)+V*(M+N)+b*D
   assert Bcheck(Y,R,P,F)==(q,D,M,N,V)
  else:
   Y=D*(M*M-N*N+a*D+V)+b*M
   x,y,_=head(Y)
   P=D; T=M%D; l0=T[3]+(y-5*B/2)*T[6]+(x-5*A/2)*T[5]
   assert l0 and T[6] and T[5] and b
   rho=5*b*T[6]*T[5]/(2*l0)
   R=rho*D+b*T
   F=(Y-R)//D
   assert Ccheck(Y,R,D,F)==(q*q,M,q*N,a,V,b)
 if "--cross" in sys.argv:
  O=direct(key,v)
  assert all(Y[i]==int(O[i]) for i in range(33))
 assert (P*F).gcd((P*F).derivative()).degree()==0
 return str(R[8]),verify(key,Y,R,P,F)
for k in 'ABC':
 cases=[check_sources(k,vgen(jj)) for jj in range(1,5)]
 print(k,'4 exact round trips; (rho,det J mod 65521)=',*cases)

print('B action: four E derivatives, plus sign, exact')
def contact():
 from flint import fmpq_mpoly_ctx
 B=fmpq_mpoly_ctx.get(["rho","P","Q","J","x","y","z","w","e","f","beta"])
 r,P,Q_,J,x,y,z,d,e,f,b=B.gens()
 K=J-5*P*Q_/2+y*P+x*Q_-2*z/3
 h=2*(z-3*x*y/4)/3+10*(P-x/2)*(Q_-y/2)
 v=[1,x-P,y-Q_,z-J-y*P-x*Q_+2*P*Q_]
 c=[2*(J-P*Q_+x*y-z),Q_-y,P-x,2]
 assert not sum(i*j for i,j in zip(v,c))
 cov=[sum(c0*R0.derivative(i) for c0,R0 in zip(c,[r,r*P,r*Q_,r*J])) for i in range(4)]
 expected=[h+4*K]+[r*(3*h.derivative(i)/5+2*K.derivative(i)) for i in (1,2,3)]
 assert cov==expected
 assert all((r**5*h**3).derivative(i)==5*r**4*h**2*(cov[i]-(4*K if i==0 else 2*r*K.derivative(i))) for i in range(4))
 g=[r,r*P+b*d,r*Q_+b*e,r*J+b*f]
 assert g[0]*g[3]-5*g[1]*g[2]/2+y*g[0]*g[1]+x*g[0]*g[2]-2*z*g[0]**2/3==r*r*K+b*r*(f+(y-5*Q_/2)*d+(x-5*P/2)*e)-5*b*b*d*e/2
 print("contact and common cone identities: exact")
contact()
def independent_parity():
 from math import comb
 for r in range(0,33,2):
  s=(32-r)//2
  ns=[sum(comb(s,i)*comb(r,d-2*i) for i in range(1+d//2)) for d in [16,12,8]]
  assert ns[0]%4==2 and all(u%2==0 for u in ns[1:])
 for n in [8,12,16,20,24]:
  f=X**n+X
  assert f.derivative().gcd(f.derivative().derivative()).degree()==0
  assert not ((f-Q(n-1,n)*X)%f.derivative())
 print("all simple real-root counts 0,2,...,32: factor orbits odd/even/even")
 print("Morse check for X^n+X, n=8,12,16,20,24: exact")
independent_parity()

