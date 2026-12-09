from pickle import load
import sympy as S
f,det,H=load(open('/tmp/mf25-resonance-cubic-high-reduce.pkl','rb'))
r,A,F,U,h,k,q,t,w=S.symbols('r A F U h k q t w')
rc=S.CRootOf(f,0); C=S.QQ.algebraic_field(rc)
def ev(P):return S.Poly(P.subs({A:0,U:1,F:1,r:rc}),h,k,q,t,w,domain=C).as_expr()
for n,m in {17:(3,0),18:(1,1),19:(2,1),23:(2,1)}.items():
 assert {(sum(e[:3]),e[3],e[4]) for e,_ in S.Poly(H[n],h,k,U,F,A,q,t).terms()}=={(*m,0)}
assert {sum(e) for e,_ in S.Poly(det,h,k,U).terms()}=={2}
P={n:ev(H[n]) for n in (17,18,19,23)}
assert all(not P[n].has(t) and S.degree(P[n],q)<=1 for n in (19,23))
G=ev(det)
def c(F,x,j):return S.expand(F).coeff(x,j)
for mode in ('qfast','tfast','qintegral','critical'):
 B={n:c(P[n],q,1) if mode!='qintegral' else P[n] for n in (19,23)}
 for n in (17,18):
  z=c(c(P[n],t,0),q,3);p=c(P[n],t,1)
  B[n]=z if mode=='qfast' else (p if mode!='critical' else z+t*p)
 order=([t] if mode=='critical' else ([q] if mode=='qintegral' else []))+[h,k,w]
 g=S.groebner([*B.values(),w*G-1],*order,domain=C)
 print(mode,'is unit',g.contains(S.Rational(1)), 'basis len',len(g),flush=True)
 assert g.contains(S.Rational(1)),mode
