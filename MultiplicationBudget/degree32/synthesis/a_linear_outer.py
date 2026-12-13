"""Finite G, linear dominance, U not congruent to -1. Rational certificates."""
"""Classification and regular part of the monomial line for dominant b."""
from functools import lru_cache, reduce
from itertools import combinations
import sympy as sp
from a_joint_certificate import amplitude, heads
from a_shift_high import ee, twin, ctx, K, u, w, l, g, b, one, zero, S, R

def classify():
    variables=sp.symbols("x u w l g b a S0:15 R3:16")
    _,U,W,L,G,*_=variables
    r=variables[34]
    def convert(pp):
        return sum(sp.Rational(str(c))*sp.prod(a0**e for a0,e in zip(variables,m) if e)
                   for m,c in pp.subs({5:1,6:0,0:1}).to_dict().items())
    E=list(map(convert,heads))
    assert [sp.expand(pp.subs({U:-1,W:-2*L,r:0,G:0})) for pp in E]==[0]*8
    def check(lhs,rhs):
        assert sp.cancel(lhs-rhs)==0
    sub={L:0}
    check(E[0].subs(sub),2*U*W)
    check(E[1].subs(sub),2*U*G+W**2)
    sub[W]=0
    sub[G]=0
    check(E[2].subs(sub),3*U**2-U*r+4*U+1)
    check(E[6].subs(sub),2*U**3+2*U**2*r-4*U**2-3*U*r**2/2+12*U*r-14*U+r**3/4-3*r**2+10*r-8)
    check(E[6].subs(sub).subs(r,3*U+4+1/U),(U+1)**4*(5*U**2-4*U+1)/(4*U**3))
    opened=[pp.subs(W,W*L).subs(G,G*L**2) for pp in E]
    check(opened[0],L*(2*U*W+r-4))
    check(opened[1],L**2*(2*U*(G-1)+W**2-6))
    check(opened[3].subs({U:0,r:4}),L**2*(12*W+28))
    opened=[pp.subs(r,4-2*U*W).subs(G,1+(6-W**2)/(2*U)) for pp in opened]
    check(opened[3],L**2*(W+2)*(6*U-W**2+2*W+14))
    for change,var,want in [({W:-2},U,U*(U+1)**2),({U:(W**2-2*W-14)/6},W,(W+2)**4*(W**2-2*W-14))]:
        mat=[]
        for index in (2,4,5):
            reduced=opened[index]/(1 if index in (2,6) else L)
            nn,dd=sp.fraction(sp.cancel(reduced.subs(change)))
            assert not dd.has(L)
            nn=nn.expand()
            a0,b0=nn.coeff(L,3),nn.coeff(L,0)
            check(nn,a0*L**3+b0)
            mat.append((a0,b0))
        minors=[(aa*dd-bb*cc).expand() for (aa,bb),(cc,dd) in combinations(mat,2)]
        assert sp.Poly(reduce(sp.gcd,minors),var).monic()==sp.Poly(want,var,domain=sp.QQ)
    print("Line and quadratic, exact minor gcds on both charts.")


classify()
def cubic():
 from a_linear_head import G1
 from a_shift_zero import symbols,sp,names
 U,W,L,G,A,S,Y,J,R=(*names[1:5],names[6],names[21],names[33],names[32],names[34])
 def get(i,d):
  def weight(m):return m[2]+m[3]+2*(m[4]+m[6])+sum(m[j]*(23-j) for j in range(7,22))+sum(m[j]*(34-j) for j in range(22,34))
  return sum(sp.Rational(str(c))*sp.prod(x**k for x,k in zip(names,m) if k)*R**sum(m[22:34]) for m,c in G1[i].subs({0:0}).to_dict().items() if weight(m)==d)
 R0=3*U+4+1/U
 sol={R:R0}
 for i,dd,y in [(0,1,W),(1,2,G)]:sol[y]=sp.factor(sp.solve(get(i,dd).subs(sol),y)[0])

 M=sp.Matrix([get(i,1).subs(sol) for i in (4,5)]).jacobian([L,Y])
 N=30*U**3-35*U**2+12*U-3
 F=(U+1)**4*(5*U**2-4*U+1)/(4*U**3)
 a3=sp.factor(get(3,2).subs(sol).diff(A))
 l0=-M[0,1]/M[0,0]
 w0=sol[W].subs({Y:1,L:l0})
 b0=sp.factor(-M.det().diff(U))
 from a_ray_index import eval1,sign
 def rem(a):
  n,d=sp.cancel(a).as_numer_denom()
  return sp.rem(n*sp.invert(d,N,U),N,U)
 assert sp.cancel(a3+5*(U+1)**3*(3*U-1)/(2*U**2))==0
 assert sp.cancel(M.det()+(U+1)**7*(3*U+1)*N/(4*U**5))==0
 assert sp.cancel(M[0,0]+(U+1)**3*(9*U**2-12*U-1)/(2*U**2))==0
 assert sp.degree(sp.gcd(M[1,0].as_numer_denom()[0].expand(),9*U**2-12*U-1,U),U)==0
 assert sp.gcd(N,N.diff(U),U)==1
 [(I,k)]=sp.Poly(N,U).intervals(eps=sp.Rational(1,10**16))
 assert k==1
 assert [sign(eval1(sp.Poly(rem(x),U),I)) for x in (U,R0,w0,F,a3,b0)]==[1,1,1,1,-1,1]
 assert all(sp.gcd(rem(a0),N,U)==1 for a0 in [U,R0,w0,F,a3,b0])
 print("Off-axis cubic and signed pivots checked.")

from a_uniform_axis import E,U,W,L,G,r,V,sub,v,o,zz,delta,A
import a_quadratic_quartic as qa
from a_real_finite_flag import sp,sy,cv
rows=[sub(pp,{0:o,5:o,**{j:r*v[j] for j in range(22,34)}}) for pp in E]
def jets(plus,wt,n):
 if plus:
  init={2:zz,4:zz,34:8*o,3:zz}
  ids=[0,1,2,4,3,5,6]
  src=[sub(pp,{1:o/3+U}) for pp in rows]
 else:
  init={2:zz,4:zz,1:-o/3,3:zz,6:zz}
  ids=[0,1,2,4,3,5,6]
  src=rows
 cut={**{j:zz for j in wt},**init}
 src=[src[j] for j in ids]
 M=sp.Matrix([[cv(sub(pp.derivative(j),cut)) for j in init] for pp in src[:len(init)]])
 assert M.det()==sp.Rational(-512 if plus else -5120,81)
 inv=[[o*int(y.p)/int(y.q) for y in row] for row in M.inv().tolist()]
 vv,ss,_=qa.solve(src[:6],wt,n,init,inv)
 return vv,ss,sub(src[6],cut)

def poles():
 y=v[33]
 vv,ss,last=jets(False,{**qa.phys,35:2,34:3},4)
 assert not any(ss[5][:4]+vv[0][:4])
 phi=-28*v[19]/27+56*v[21]**2/135+3*v[21]*delta/5-637*delta**2/120
 assert ss[5][4]==phi-4*y*r and last==-104*o/27
 assert vv[0][4]==v[19]/6-v[21]**2/15-3*v[21]*delta/20+y*r/2+87*delta**2/80
 X=sy[35]
 assert sp.degree(sp.gcd(cv(phi),cv(vv[0][4].subs({34:0})),X),X)==0
 assert sp.degree(sp.gcd(cv(phi),cv(phi).diff(X),X),X)==0
 assert cv(vv[0][4]).subs({X:0,sy[34]:cv(phi.subs({35:0}))/(4*sy[33])}).expand()!=0
 vv,ss,last=jets(True,{**{j:2*k for j,k in qa.phys.items()},35:34,6:1,1:3},4)
 assert not any(ss[4][:4]+ss[5][:2]+vv[0][:2])
 assert ss[4][4]==-160*U*A-1520*A**4-64*v[21]/3+64*v[32]/3+320*y**2/9
 assert ss[5][2]==1024*y/27+3200*A**2/9
 assert vv[0][2]==-2*y and last==128*o/27
 assert rows[6].derivative(22)==2*U*r
 print("Both exceptional U fibers and all nonzero W slots checked.")


def source():
 import sympy as sp
 U,W,L,G,r,s,q,z,A,D,tau=sp.symbols('U W L G r s q z A D tau')
 for mode in range(4):
  u=U
  l=L
  a=A
  w=W
  g=G
  if mode==0:
   rho=s
   a=s*s*A
   l=s*D
   cols=[W,G,r,A,D,U,s]
   fac=s**(-4)
   rv=r
  elif mode==1:
   rho=s**2*z
   u=sp.Rational(1,3)+s**3*q
   a=s
   cols=[W,G,r,L,q,z,s]
   fac=-s**(-6)
   rv=r
  else:
   rho=s
   cols=[W,G,U,L,A,z,s]
   rv=s**3*z if mode==2 else s**15*tau/z
   fac=-s**(-4)
  k=rho**17*tau/rv
  coords=sp.Matrix([k/rho**8,k*u/rho**14,k*w/rho**15,k*l/rho**12,k*k*g/rho**24,1/rho**3,a/rho**2])
  src=sp.factor(coords.jacobian(cols).det())
  den=sp.factor(src*rho**344/k**26*fac*coords[0]**12*coords[1])
  wants=[-3*U*r**6*s**35/tau**7,-r**6*s**71*z**36*(3*q*s**3+1)/tau**7,
         3*U*s**53*z**6/tau**7,-3*U*s**137/z**8]
  assert den==wants[mode]

cubic()
poles()
source()
print("All four source determinants and row multipliers checked.")
