"""A pencil at dominant ell. Cubic centers, simultaneous stretches and signs."""
from a_ray_index import sign, eval1
import a_quadratic_quartic as qa
import a_linear_quartic as la
from a_uniform_axis import L
from a_real_finite_flag import cv,sy,sp
from itertools import combinations
from a_uniform_axis import V,v,E,p,q,J,eps,r,G,sub,o,zz
x=sy[4]
Y,H,Z=sp.symbols("Y H Z")

def descent(side):
    # Characters are the rho-weights modulo the physical root degree.
    h=2 if side else 3
    inputs=qa.rows+[qa.F5] if side else la.Ge+[la.F5]
    wt={0:-4,1:2,2:3,34:5,37:2,38:3,**qa.phys}
    deg=[5,2,3,5,5,5,7,9] if side else [5,2,3,5,5,5,7,8,9]
    for f,c in zip(inputs,deg):
        assert all((sum(mm[j]*k for j,k in wt.items())-c)%h==0 for mm in f.monoms())
    # The nonzero cubic uses physical slots of weights e,5,5,5 and delta.
    small=2 if side else 1
    m=38 if side else 37
    e=2 if side else 5
    wt={0:e,small:5,m:5,34:5,35:12+3*e,**qa.phys}
    rows=qa.rows if side else [sub(f,{18:J+3*v[20]*v[21]/4}) for f in la.Ge]
    for i in [0,1,2,3,4,5,6 if side else 7]:
        for mm in rows[i].monoms():
            a=sum(mm[j]*k for j,k in wt.items())-(5 if i!=3-small else 0)
            assert a>=0 and a%h==0
    assert rows[6 if side else 7].derivative(22)==2*eps**3*v[34]*v[3-small]

def quartic(side):
 if side:
  A=sy[1]
  B=sy[2]
  f=2/(x-1)
  rows=qa.rows
  rr=[cv(qa.head(rows[j])).subs({sy[20]:Z,sy[0]:1,sy[38]:Y,sy[40]:H,A:f}) for j in [2,0,3,4,5,6]]
 else:
  A=sy[2]
  B=sy[1]
  f=2/(x-1)
  def small(pp):
   val=sub(pp,{18:J+3*v[21]*v[20]/4})
   wt=lambda m:sum(m[j] for j in [0,1,34,37,40])
   return cv(V.from_dict({m:c for m,c in val.to_dict().items() if wt(m)==1}).subs({35:0,**{j:0 for j in range(7,34)}})).subs({sy[0]:Z,sy[37]:Y,sy[40]:H,A:f})
  rr=[small(la.Ge[j]) for j in [1,0,3,4,5,7]]
 b=sp.solve(rr[0],B)[0]
 a=sp.solve(rr[1].subs(B,b),sy[34])[0]
 res=[sp.factor(c.subs({B:b,sy[34]:a})) for c in rr[2:]]
 mat=sp.Matrix([a,*res]).jacobian([Y,H,Z])

 N=3*x**3-9*x**2-x-1
 assert not sp.cancel(mat[1:4,:].det()-(4 if side else 16)*x**4*(2*x+1)*N/(x-1)**5)
 assert sp.expand(a.subs(x,0)-H+Y)==0
 assert sp.expand(b.subs(x,0)-(Y/2+(Z/4 if side else -Z)))==0
 def rem(z):
  num,den=sp.cancel(z).as_numer_denom()
  return sp.rem(num*sp.invert(den,N,x),N,x)
 assert sp.gcd(N,N.diff(x),x)==1
 assert sp.gcd(N,rem(mat[[1,2],[0,2]].det()),x)==1
 aa=sp.solve([t0.subs(H,1) for t0 in res[:2]],(Y,Z))
 aa={j:rem(f0) for j,f0 in aa.items()}
 subs={H:1,**aa}
 assert not any(rem(v0.subs(subs)) for v0 in res[:3])
 ja=sp.Matrix(res[:3]).jacobian([Y,Z,x]).subs(subs)
 vals=[aa[Y],aa[Z],rem(f),rem(b.subs(subs)),rem(a.subs(subs)),rem(res[3].subs(subs)),rem(ja.det())]
 assert all(sp.gcd(N,k,x)==1 for k in vals)
 [(I,k)]=sp.Poly(N,x).intervals(eps=sp.Rational(1,10**16))
 assert k==1 and [sign(eval1(sp.Poly(c,x),I)) for c in vals]==[1,-1 if side else 1,1,-1,1,-1,-1]
 return vals


def wide_quadratic():
 initial={1:-o-eps,2:(3*eps-o)/4,34:-eps,4:zz}
 _,low,inv=qa.solve(qa.chart(False),{38:1},10,initial)
 inv0=[[kk.subs({0:1,3:1}) for kk in row] for row in inv]
 initial0={1:-2*o,2:o/2,34:-o,4:zz}
 _,high,_=qa.solve(qa.chart(True),{0:1},12,initial0,inv0)
 assert not any(low[4][:8]) and not any(low[5][:8])
 assert not any(high[4][:10]) and not any(high[5][:11])
 assert not qa.normal((2*eps-1)*low[5][8]-4*(1-eps)*low[4][8])
 assert not low[4][9] and not low[5][9]
 assert high[5][11]==eps*(4+q*q/8)*high[4][10]
 D=high[5][12]-2*eps*high[5][11]-eps*(4+q*q/8)*high[4][11]
 assert D.derivative(13)==eps**12*q**10
 assert high[4][10].derivative(14)==eps**10*q**8 and not high[4][10].derivative(13)
 assert set(mm[38] for mm in D.monoms())=={10,12}
 assert set(mm[38] for mm in high[4][10].monoms())=={8}
 print("Quadratic double stretch, E4 and the new E5 combination checked.")


def linlow():
 init={1:-eps,2:-2*o,34:zz,4:zz}
 rows=[pp.subs({35:0}) for pp in [la.Ee[j] for j in [0,1,2,3,4,5,7]]]
 wt={37:1,**qa.phys}
 mat=sp.Matrix([[cv(sub(pp.derivative(j),{**init,**{k:zz for k in wt}})) for j in init] for pp in rows[:4]])
 assert mat.det()==-64
 inv=[[sum((int(cc.p)*eps**int(mm[0])/int(cc.q) for mm,cc in sp.Poly(f,sy[0]).terms()),zz) for f in row] for row in mat.inv().tolist()]
 _,out,_=qa.solve(rows,wt,12,init,inv)

 def parts(i,j,k):
  return V.from_dict({m:c for m,c in out[i][j].to_dict().items() if m[0]+sum(m[t]*b for t,b in qa.phys.items())==k})

 C=parts(4,9,10)
 D=parts(5,10,12)

 # The diagonal parameter L below is -w = eps*p/rho.
 assert not any(out[5][:10]) and not any(out[6][:10])
 assert not any(out[4][:9])
 assert out[4][9]==C and out[5][10]==D and out[6][10]==2*D
 assert 4*eps*parts(5,11,11)==-p*D
 assert not parts(6,11,11)
 for i in (5,6):
  assert all(mm[0]+sum(mm[j]*b for j,b in qa.phys.items())>=11
             for row in out[i] for mm in row.monoms())
 def diag(g0):
  return V.from_dict({(0,0,0,int(m[37]),*m[4:37],0,*m[38:]):c for m,c in g0.to_dict().items()})
 pd=diag(C);qd=diag(D)
 hv=[o]
 for i in range(1,11):
  val=zz if i==1 else v[23-i]
  hv.append((val+L*(o if i==1 else v[35-i])-sum((hv[j]*hv[i-j] for j in range(1,i)),zz))/2)

 assert pd==-2*hv[9] and qd==4*hv[10]-L*pd
 assert qa.thin()==sub(pd.subs({3:0}),{18:J+3*v[20]*v[21]/4})
 print("P9, P10 and E7 linked to consecutive square-root coefficients.")


U,W,G,Q,Z,d,r,j0,A,tau,S=sp.symbols('U W G Q Z d r j0 A tau S')
def raw(qa,rho,ep,m,alpha,u,w,g):
 K=ep*alpha/rho**8
 u0=alpha*u/rho**14
 w0=alpha*w/rho**15
 coords=[K,u0,w0,alpha/rho**12,alpha**2*g/rho**24,
         -m/(4*rho**3) if qa else 1/rho**3,1/rho**2 if qa else -m/(4*rho**2)]
 return sp.Matrix(coords),K**12*(u0 if qa else w0)*rho**(344 if qa else 345)/alpha**26
def jac(qa):
 e=2 if qa else 5
 h=2 if qa else 3
 ep=r**e*j0*Z/(S if qa else 1)
 m=r**5*j0*Q
 alpha=r**12*tau/(j0*d)
 big=U
 small=W*r**5*j0
 u,w=(big,small) if qa else (small,big)
 coords,mul=raw(qa,r,ep,m,alpha,u,w,G)
 src=sp.factor(coords.jacobian([U,W,d,Q,Z,G,r]).det())
 factor=sp.factor(src*mul*(1 if qa else -1)*(r**5*j0)**(-6))
 assert sp.cancel(coords[0]-Z*r**(3*h)*tau/(d*(S if qa else 1)))==0
 expected=j0**16*U*Z**12*d**6*r**(39*h-1)/tau**7
 assert sp.cancel(factor-expected*(1/(2*S**13) if qa else -sp.Rational(3,4)))==0
 assert 12+3*e==9*h


def linear12():
 rho=sp.Symbol('rho')
 ep=rho**5*Z
 de=rho**9*d
 alpha=de/ep**3
 K0=de/ep**2/rho**8
 w=alpha*W/rho**15
 coords=[K0,alpha*U/rho**14,w,alpha/rho**12,alpha**2*G/rho**24,1/rho**3,-Q*rho**3/4]
 aux=sp.Symbol("r_aux")
 src=sp.factor(sp.Matrix([*coords,aux]).jacobian([U,W,aux,G,Q,Z,d,rho]).det())
 assert src==3*d**5/(4*Z**18*rho**105)
 # The auxiliary row is last and its independent variable is third.
 factor=sp.factor(src*K0**12*w*rho**345*alpha**(-26)*(-2/ep)*(-1)*rho**(-5-14*3))
 assert sp.cancel(factor-3*W*Z**32*rho**215/(2*d**8))==0
 ff=sp.Matrix([j0-Q,Z*A+d*(Z-Q-j0),d*(-9*Z+15*Q/4-3*j0/4)])
 sol={Q:j0,Z:j0/3,d:A/5}
 assert not any(ff.subs(sol).applyfunc(sp.factor)) and sp.factor(ff.jacobian([Q,Z,d]).det().subs(sol))==3*A*j0
 v=d*(-8*Z+4*Q-4*j0)
 lead=-4*Z**6/d
 assert sp.cancel((-v/lead).subs(sol)+486*A**2/(25*j0**5))==0
 assert sp.factor((-64)*ff.jacobian([Q,Z,d]).det()*(-36*v/rho)/factor).subs({W:-2,**sol}).factor()==sp.Rational(11384956040305711104,1953125)*A**10/(j0**30*rho**216)

def quad12():
 ep=r**2*Z/S
 de=r**6*d
 alpha=de/ep**3
 coords,mul=raw(True,r,ep,r**5*Q,alpha,U,W,G*r**6)
 aux=sp.Symbol("r_aux")
 src=sp.factor(sp.Matrix([*coords,aux]).jacobian([U,W,aux,G,Q,Z,d,r]).det())
 assert src==-S**17*d**5/(2*Z**18*r**66)
 factor=sp.factor(src*mul*(-2/ep)*r**(-5-11*3-9))
 ff=sp.Matrix([j0-Q,A*Z/S+G*(j0-Q)+d*(-2*Q-Z/4),G*(j0-Q-Z)+d*(11*Q/4+j0/4+5*Z/4),-4*(G+d)*S])
 sol={Q:j0,Z:-4*j0/3,G:4*A/(5*S),d:-4*A/(5*S)}
 v=-2*G*Z+d*(4*Q-4*j0)
 lead=-4*(Z/S)**6/d
 jac=sp.factor(ff.jacobian([G,Q,Z,d]).det().subs(sol))
 assert sp.cancel(factor-U*Z**32*r**143/(S**33*d**8))==0
 assert not any(ff.subs(sol).applyfunc(sp.factor)) and jac==12*A*j0
 assert sp.cancel((-v/lead).subs(sol)+243*A**2*S**4/(3200*j0**5))==0
 assert sp.factor(4*jac*(-24*v/r)/factor).subs({U:-2,**sol}).factor()==sp.Rational(5559060566555523,268435456000000000)*A**10*S**24/(j0**30*r**144)


def wide_sign():
 t,k,z=sp.symbols('t k z')
 ep=k*t
 rho=z*k*t**2
 alpha=rho**17*tau/d
 coords,mul=raw(False,rho,ep,t,alpha,U,W,G)
 src=sp.factor(coords.jacobian([U,W,d,G,z,k,t]).det())
 factor=sp.factor(src*mul*(-2/ep)*t**(-19-22*2))
 assert sp.cancel(factor+3*W*d**6*k**48*t**23*z**36/(2*tau**7))==0
 # E3=ep*rho^9*P9(z), E4=ep^2*rho^10*(1-p/4ep)*P10(z), E7=2ep^2*rho^10*P10(z)
 P,B=sp.symbols("P B")
 v=2*k**12*z**10*B
 lead=-4*k**15*z**12*(-1)/tau
 assert sp.cancel(-v/lead+B*tau/(2*k**3*z**2))==0
 assert sp.factor(-64*k**10*z**9*P*k**12*z**10*4*B*(-6*v/t)/factor).subs({W:-2,k:sp.Rational(1,4),d:-t}).factor()==274877906944*B**2*P*tau**7/(t**30*z**7)


if __name__=="__main__":
 descent(False)
 descent(True)
 a,b=quartic(False),quartic(True)
 assert all(sp.expand(y0-(-4 if i==1 else sp.Rational(1,4) if i==6 else 1)*x0)==0
            for i,(x0,y0) in enumerate(zip(a,b)))
 wide_quadratic()
 linlow()
 jac(False)
 jac(True)
 linear12()
 quad12()
 wide_sign()
 print("Two cubic sets of order nine, two order-twelve poles, nine quadratic poles; signed factors verified.")
