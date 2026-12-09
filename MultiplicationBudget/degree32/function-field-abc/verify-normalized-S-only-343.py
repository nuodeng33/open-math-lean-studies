from pathlib import Path
import re,ast,json
from sympy import Poly,symbols,sympify
from sympy.polys.agca.extensions import FiniteExtension
p=10009
r,b=symbols('r b')
F=json.loads(Path('normalized-low-cramer-343.json').read_text())
R=[]
for s in Path('normalized-guard-strata-343.log').read_text().splitlines():
 m=re.match(r"339 GUARD FIBRE (\d+) (.*) \('S',\) (\[.*\])$",s)
 if not m:continue
 n=int(m[1]); f=Poly(sympify(m[2]),r,modulus=p)
 assert n==f.degree()
 bl=ast.literal_eval(m[3]); assert len(bl)==2 and bl[1]=='1'
 U=FiniteExtension(f); br= -U.convert(sympify(bl[0]))
 rr=U.generator
 def E(X):
    P=Poly.from_dict({(i,j):int(c) for i,j,c in F[X]},(b,r),modulus=p)
    B=P.eval(b,0) # establish coefficient orientation separately
    cols={i:{} for i,j in P.monoms()}
    for (i,j),c in P.terms():cols[i][j]=int(c)
    acc=U.zero
    for i in range(P.degree(b),-1,-1):
      pp=Poly.from_dict({(j,):c for j,c in cols.get(i,{}).items()},(r,),modulus=p).rem(f)
      acc=acc*br+U.convert(pp.as_expr())
    return acc
 A,D,L,I,Nh,Nk,Nv,Nj,S=map(E,('A','D','L','I','Nh','Nk','Nv','Nj','S'))
 assert A and D and L+2*A and not S
 a,l,i,H,K,V,J=U.one,L/A,I/A,Nh/D,Nk/D,Nv/D,Nj/D
 assert 80*H==U.one
 def C(a,b=1):return U.convert(a)/U.convert(b)
 z=(C(96)-12*l)*H-6*(2+l)*K-C(3,2)
 B=(C(36)-6*l)*H-6*K+2*V
 R.append((n,bool(z),bool(B)))
 print('342 S-only residue degree',n,'Z constant nonzero',bool(z),'H23 constant nonzero',bool(B),flush=True)
assert sum(r[0] for r in R)==60
assert all(z for (n,z,h) in R)
print('342 counts surviving bounded point equations',sum(n for n,z,h in R if not(z or h)))
