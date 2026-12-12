"""Two strict Hankel poles when R15 dominates physical K, exact replay."""
from a_uniform_axis import v,V,eps,U,W,L,G,sub,o,r,delta,E
from a_real_finite_flag import sp,cv,sy
def rchart(big,quad):
 changes={6 if quad else 5:o,35:v[35]*eps**3,**{j:v[j] for j in range(22,34)}}
 if big:
  changes.update({1:o,2:W*eps,3:L*eps,4:G*eps})
  ws=(1,1,1,1,2,2,2)
 else:
  changes.update({1:U*eps,2:W*eps,3:L*eps,4:G*eps**2,34:o})
  ws=(1,2,2,2,3,3,2)
 data=[]
 for i,wt in enumerate(ws):
  pp=sub(E[i],changes)
  assert not pp%eps**wt
  data.append(pp//eps**wt)
 return data

import a_quadratic_quartic as qa
def jet(big,quad,n=8,wt0=1,wt1=1,h=1):
 rows=rchart(big,quad)
 data=([0,1,2,5,3,4,6] if big else [0,2,3,5,1,4,6])
 init={2:0,4:0,34:3,3:0} if big else {3:0,1:0,4:quad,2:0}
 tar=6 if not quad else 5
 wt={0:wt0,tar:wt1,**{j:h*k for j,k in qa.phys.items()},35:17*h}
 if big:init[6]=0;del wt[6]
 mat=sp.Matrix([[cv(rows[i].derivative(j).subs({**{k:0 for k in wt},**init})) for j in init] for i in data[:len(init)]])
 inv=[[o*int(y.p)/int(y.q) for y in row] for row in mat.inv().tolist()]
 assert mat.det()==(180 if big else -sp.Rational(1,2))
 vv,ss,_=qa.solve([rows[j].subs({22:0}) for j in data[:-1]],wt,n,{k:o*x for k,x in init.items()},inv)
 return vv,ss

def moments():
 m=[o,v[33]]
 for i in range(2,6):
  m.append(v[34-i]-sum((v[23-j]*m[i-j] for j in range(2,i+1)),o*0))
 _,y,h,j,k,l=m
 C=h-y*y
 D=j-y*h
 P=k-h*h+v[5]*D
 Q=l-h*j+v[5]*(k-y*j)-y*P
 cut={6:0,**{j:0 for j in range(7,34)},35:0,2:0,3:0,4:0}
 rows=rchart(True,False)
 assert not any(sub(s0.subs(cut),{34:3+4*eps+eps**2}) for s0 in rows[:6])
 assert jet(True,False,1)[1][-1][1]==5*y/4
 rows=rchart(False,False)
 assert [s0.subs(cut) for s0 in rows[:6]]==[0,0,3*eps*U**2+4*eps*U+eps-U,0,0,0]
 a=v[6]
 vv,ss=jet(False,False,5,3,1,2)
 assert (vv[1][3],vv[3][5])==(eps,2*eps*y)
 assert ss[4][4]==C+5*eps*a and ss[5][5]==-10*eps*a*a-3*eps*y-C*a/2
 assert not any(ss[4][:4]+ss[5][:5]+vv[1][:3]+vv[3][:5])
 vv,ss=jet(False,True,5,5,1)
 assert (vv[1][4],vv[3][5])==(P,2*y*P) and ss[4][3]==C*v[5]+D
 assert not any(ss[4][:3]+vv[1][:4]+vv[3][:5])
 assert not any(2*ss[5][i]+ss[4][i] for i in range(5))
 assert 2*ss[5][5]+ss[4][5]+eps-Q==v[21]*(C*v[5]+D)
 for k0 in [0,1]:
  rows=rchart(False,k0)
  assert rows[6].derivative(22)==2*eps**2*U and rows[6].subs({0:0})==o/4
  wt={0:-9,1:6,2:7,3:4,4:8,5:3,6:2,35:17,**qa.phys}
  for row,n in zip(rows,[4,5,6,8,7,7,0]):
   assert all(sum(m[j0]*k for j0,k in wt.items())%(2 if k0 else 3)==n%(2 if k0 else 3) for m in row.monoms())
moments()

def orientation():
 a,U,W,L,G,E,z,r,tau,C,D,Y,P,Q=sp.symbols('a U W L G E z r tau C D Y P Q')
 for quad in [0,1]:
  rho=r if quad else z*r**2
  ep=r**5*E if quad else r**3*E
  k=rho**17*tau*ep
  b0=z/r**2 if quad else 1/rho**3
  a0=1/rho**2 if quad else r/rho**2
  coords=sp.Matrix([k/rho**8,U*k/rho**14,W*k/rho**15,L*k/rho**12,G*k*k/rho**24,b0,a0])
  alpha=rho**17*tau
  src=sp.factor(coords.jacobian([L,U,G,W,E,z,r]).det())
  # perm [0,2,3,5,1,4,6] + sign. quad E1, E4+E1/2. E1 primary col z, residual E4 col E=-1/2.
  fac=sp.factor(src*rho**344/alpha**26/ep**15/(r**8 if quad else r**9)*coords[0]**12*coords[1])
  assert fac==(2*E**3*U*r**49/tau**7 if quad else 3*E**3*U*r**77*z**36/tau**7)
  val=sp.Matrix([5*E+C*z*z,-10*E-3*E*z*Y-C*z*z/2]) if not quad else sp.Matrix([z*C+D,(Q-E)/2])
  sol={z:-D/C,E:Q,U:r**4*P} if quad else {z:-sp.Rational(5,2)/Y,E:-5*C/(4*Y**2),U:r**3*E}
  jac=sp.factor(val.jacobian([E,z]).det())
  assert jac.subs(sol).factor()==(C/2 if quad else 75*C/(4*Y))
  z0=sp.Rational(26 if quad else 33,4)
  jj=sp.factor(jac*z0/2/r/fac).subs(sol,simultaneous=True).subs(sol).factor()
  k0=coords[0].subs(sol).factor()
  mu=sp.factor(-tau/8/ep**2/U/rho**12*r**(26 if quad else 33)).subs(sol,simultaneous=True).subs(sol).factor()
  if quad:
   assert jj==13*C*tau**7/(16*P*Q**3*r**54)
   assert k0==Q*r**14*tau and mu==-tau/(8*P*Q**2)
  else:
   assert sp.cancel(jj*C**3*r**81/(Y**43*tau**7)).is_positive
   assert sp.cancel(k0*Y**11/(C*r**21*tau)).is_positive
   assert sp.cancel(mu*C**3/(Y**18*tau)).is_positive

if __name__=="__main__":
 moments()
 orientation()
 print("Oversized u excluded, both Hankel charts and signed orders 11 and 13 checked.")
