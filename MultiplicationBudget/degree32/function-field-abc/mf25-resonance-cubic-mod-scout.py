"""Apply two affine q equations, then a guarded cubic-residue diagnostic."""
import sympy as S
from pickle import load
from sys import argv
rf,det,rows=load(open('/tmp/mf25-resonance-cubic-high-reduce.pkl','rb'))
r,A,F,U,h,k,q,t,w=S.symbols('r A F U h k q t w')
p=int(argv[1]) if len(argv)>1 else 65539
roots=[a for a in range(p) if (3*a**3-6*a*a+9*a-4)%p==0]
if len(argv)>2:roots=roots[:1]
def conv(x,root):
 y=S.Poly(x.subs({A:2,F:1,U:1}),h,k,q,t,r)
 terms={}
 for a,c in y.terms():
  j=a[:-1];v=int(c.p)*pow(int(c.q),-1,p)%p
  terms[j]=(terms.get(j,0)+v*pow(root,a[-1],p))%p
 return S.Poly.from_dict(terms,(h,k,q,t),modulus=p)
for root in roots:
 R={i:conv(j,root) for i,j in rows.items()}
 D=conv(det,root)
 print('root',root,'total degrees',[(i,v.total_degree()) for i,v in R.items()],flush=True)
 V1=R[23].as_expr();V2=R[19].as_expr()
 deg=[S.degree(v,q) for v in (V1,V2)]
 print('affine q degrees',deg,flush=True)
 g=S.groebner([x.as_expr() for x in R.values()]+[w*D.as_expr()-1],h,k,q,t,w,modulus=p,order='grevlex',method='f5b')
 print('saturated affine cubic diagnostic',len(g),g.is_zero_dimensional,[z.total_degree() for z in g.polys],flush=True)
