"""Optional cross-check ONLY. Requires msolve -P 2, see a-index-audit.md.
The independent algebraic lower-bound certificate is a_g_244.py.
"""
import a_reciprocal_g as ag
from flint import fmpq_mpoly_ctx, fmpq_poly,fmpq
from random import Random
V=fmpq_mpoly_ctx.get(("s","b","a"))
s,b,a=V.gens()
def data(seed=44):
 rnd=Random(seed)
 pt={j:rnd.choice([-3,-2,-1,1,2,3]) for j in range(7,35)}
 def val(x):return V.from_dict({(m[0],m[5],m[6]):c for m,c in x.subs(pt).to_dict().items()})
 eqs,jac=ag.lim()
 f,c,y=[val(m) for m in ag.project(eqs)]
 return f,c,y,val(ag.T),pt

import ast,sys,sympy as sp,flint
flint.ctx.prec=640
from flint import fmpz_poly as Z,arb
from math import lcm
def write_pol(p):return str(lcm(*(int(j.q) for j in p.coeffs()))*p).replace(" ","")
def test(seed):
 f,c,y,T,pt=data(seed)
 if sys.argv[1]=='prep':
  with open(f'g{seed}_0.in','w',encoding='ascii') as h:
   print('v,s,b,a',0,sep='\n',file=h)
   print(',\n'.join([write_pol(x) for x in [f,c,y]]+[write_pol(s*T).replace('s','v*s')+'-1']),file=h)
  return
 def sg(x):return 1 if x>0 else -1 if x<0 else 0
 x=sp.Symbol('x')
 A=(pt[21]-x)/4
 H=sp.Rational(pt[20]*pt[21])-sp.Rational(4*pt[18],3)
 B=(pt[20]-H/x)/4
 p0=sp.Poly(sum(sp.Rational(str(cc))*A**m[6]*B**m[5]*x**3 for m,cc in ag.B.subs(pt).to_dict().items()).expand(),x)
 assert H!=0 and p0.degree()==6 and p0.sqf_part().degree()==6
 n=int(p0.count_roots(-sp.oo,sp.oo))
 tau=pt[34]
 m=[1]
 for i in range(1,6):
  m.append(sp.Rational(pt[34-i],tau)-sum(pt[23-j]*m[i-j] for j in range(2,i+1)))
 C=m[2]-m[1]**2
 CQ=sp.Matrix([m[:3],m[1:4],[m[3+j]-m[1]*m[2+j] for j in range(3)]]).det()
 a0=ast.literal_eval(open(f'g{seed}.out').read().split(':')[0].strip())
 t=a0[1][-1][1]
 N,B=Z(t[0][1]),Z(t[1][1])
 assert N.degree()==244 and B==N.derivative() and N.gcd(B)==1
 _,(sn,sd),(bn,bd)= [(-Z(i[0][1]),i[1]) for i in t[2]]
 def poly(pp):return [(m,arb(str(c0))) for m,c0 in pp.to_dict().items()]
 jac=[[poly(pol.derivative(k)) for k in range(3)] for pol in (f,c,y)]
 pp=[poly(p) for p in (f,c,y,T)]
 res=[]
 flint.ctx.prec=640
 for a1,mul in N.complex_roots():
  assert mul==1
  if not a1.imag.contains(0):continue
  assert a1.imag.is_zero()
  x=a1.real
  si=sn(x)/(sd*B(x));bi=bn(x)/(bd*B(x))
  assert sg(si)
  if si<0:continue
  pw=[[arb(1)] for j in range(3)]
  for j,u0 in enumerate([si,bi,x]):
   for k in range(30):pw[j].append(pw[j][-1]*u0)
  def val(p0):
   return sum(c0*pw[0][i]*pw[1][j]*pw[2][k] for (i,j,k),c0 in p0)
  assert all(val(p).contains(0) for p in pp[:3])
  det=flint.arb_mat([[val(z) for z in row] for row in jac]).det()
  assert sg(det) and sg(val(pp[-1]))
  res.append((-sg(det),-sg(det)*sg(val(pp[-1]))))
 g0,g1=map(sum,zip(*res)) if res else (0,0)
 old=-sg(CQ)+(2+n)*sg(H)+sg(C*tau)
 pred=(n-2)*sg(H)
 print('seed, n, sign H, G0, G1, old twice G1, new twice G1',
       seed,n,sg(H),g0,g1,old,pred,flush=True)
 assert 2*g1==pred


if __name__=="__main__":
 assert sys.argv[1] in ('prep','test')
 for j in (44,45,46,47,48,49,50,52,53,54):
  test(j)
