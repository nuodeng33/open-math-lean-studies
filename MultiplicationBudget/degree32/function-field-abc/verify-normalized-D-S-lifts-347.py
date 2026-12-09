from pathlib import Path
import re,ast,json
from sympy import Poly,symbols,sympify
from sympy.polys.agca.extensions import FiniteExtension
p=10009
r,b=symbols('r b')
F=json.loads(Path('normalized-low-matrix-347.json').read_text())
R=[]
for s in Path('normalized-guard-strata-343.log').read_text().splitlines():
 m=re.match(r"339 GUARD FIBRE (\d+) (.*) \('D', 'S'\) (\[.*\])$",s)
 if not m:continue
 n=int(m[1]); f=Poly(sympify(m[2]),r,modulus=p)
 assert n==f.degree()
 bl=ast.literal_eval(m[3]); assert len(bl)==2 and bl[1]=='1'
 U=FiniteExtension(f); br= -U.convert(sympify(bl[0]))
 rr=U.generator
 def E(X):
    if not F[X]:return U.zero
    P=Poly.from_dict({(i,j):int(c) for i,j,c in F[X]},(b,r),modulus=p)
    if P.is_zero:return U.zero
    B=P.eval(b,0) # establish coefficient orientation separately
    cols={i:{} for i,j in P.monoms()}
    for (i,j),c in P.terms():cols[i][j]=int(c)
    acc=U.zero
    for i in range(P.degree(b),-1,-1):
      pp=Poly.from_dict({(j,):c for j,c in cols.get(i,{}).items()},(r,),modulus=p).rem(f)
      acc=acc*br+U.convert(pp.as_expr())
    return acc
 A,D,L,I,Nh,Nk,Nv,Nj,S=map(E,('A','D','L','I','Nh','Nk','Nv','Nj','S'))
 assert A and L+2*A and not D and not S and not Nh
 M=[[E(f'm{ii}{jj}') for jj in range(4)]+[-A*E(f'src{ii}')] for ii in range(4)]
 piv=[]
 for col in range(5):
    j=next((j for j in range(len(piv),4) if M[j][col]),None)
    if j is None: continue
    h0=len(piv); M[h0],M[j]=M[j],M[h0]
    inv=U.one/M[h0][col]; M[h0]=[inv*z for z in M[h0]]
    for j in range(4):
      if j!=h0:
       a0=M[j][col]
       M[j]=[y-a0*x for x,y in zip(M[h0],M[j])]
    piv.append(col)
 c=[z for z in range(4) if z not in piv]
 if len(piv)==3 and 4 not in piv:
    v=[U.zero]*4
    v[c[0]]=U.one
    for j,m0 in enumerate(piv):v[m0]=-M[j][c[0]]
    v[3]=v[3]/A
    if v[0]:
      d,e,f0=[x/v[0] for x in v[1:]]
      l=L/A
      qi=(36-6*l-6*d+2*f0)/U.convert(80)
      zl=-80*qi*(3-qi)+96-12*l-6*(2+l)*d
      from sympy.polys.rings import ring
      P,Q=ring('Q',U)
      def c(x,y=1):return U.convert(x)/U.convert(y)
      part=[U.zero]*4
      for j,m0 in enumerate(piv):part[m0]=M[j][4]
      part[3]=part[3]/A
      h0,k0,j0,v0=[x-part[0]*y/v[0] for x,y in zip(part,v)]
      z0=P(Q*(3-Q)-6*(2+l)*k0-c(3,2))
      z1=P(-80*Q*(3-Q)+96-12*l-6*(2+l)*d)
      h0p=P(Q-6*k0+2*v0)
      h1p=P(-80*Q+36-6*l-6*d+2*f0)
      # E18 gives t(q) without any H-dependent coefficients.
      i0=I/A
      Tp=P((-10+72*Q-120*Q**2+64*Q**3-6*Q*rr +(15-36*Q+20*Q**2)*l+2*Q*i0)*(U.one/(c(3)*(2+l))))
      fac=(Q-1)*(2*Q-1)*c(5,2)
      w0=P(fac+Tp*(-Q*c(3,2)+24*k0+c(3,2)))
      w1=P(-80*fac+Tp*(120*Q+24*(l-1+d)))
      def gc(a,b):
        while b:
          v=U.one/b.LC
          while a and a.degree()>=b.degree():
             a-=b*Q**(a.degree()-b.degree())*(a.LC*v)
          a,b=b,a
        return a
      G=gc(z0*h1p-z1*h0p,w0*h1p-w1*h0p)
      assert G.degree()==0 and bool(zl)
      print('346 integral D,S degree',n,'GCD degree',G.degree(),'simultaneous H23 zero',gc(h0p,h1p).degree(),flush=True)
      print('345 D,S rank three degree',n,'pole H obstruction unit',bool(zl),flush=True)
    else:print('345 D,S rank three but H=0 on kernel, degree',n,flush=True)
 else:print('345 D,S other rank degree',n,'pivots',piv,flush=True)
 R.append(n)
assert sum(R)==61
