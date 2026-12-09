"""On the cubic, compatible singular low 2x2 block pins h,k by linear equations."""
from pathlib import Path
x=Path(__file__).with_name('mf25-resonance-cubic-second-low.py').read_text()
exec(x[:x.index('drift=')])
assert all(R(y.subs({aa:aa+3*A/8,ll:ll+A/4,F:F+7*A*U/8},simultaneous=True)-y.subs(A,0))==0 for y in (m,n))
assert all(S.Poly(y.coeff(z),h,k,U).total_degree()==1 and all(sum(e)==1 for e,c in S.Poly(y.coeff(z),h,k,U).terms()) for y in (m,n) for z in (aa,ll))
m0=R(m.subs({A:0,F:1,U:1})); n0=R(n.subs({A:0,F:1,U:1}))
d0=m0.subs({aa:0,ll:0}); d1=n0.subs({aa:0,ll:0})
assert R(d0-d1)==0 and S.gcd(d0,f,r)==1
Z=[R((m0-n0).coeff(z)) for z in (aa,ll)]
M=S.Matrix([[z.coeff(v) for v in (h,k)] for z in Z])
rhs=S.Matrix([-z.subs({h:0,k:0}) for z in Z])
D=R(M.det()); print('singular compatible h/k determinant',D,flush=True)
assert S.gcd(D,f,r)==1
v=M.adjugate()*rhs
hk=[R(c*S.invert(D,f,r)) for c in v]
print('singular compatible h,k divided U',hk,flush=True)
assert all(R(z.subs(dict(zip((h,k),hk))))==0 for z in Z)
X=[R(m0.coeff(z).subs(dict(zip((h,k),hk)))) for z in (aa,ll)]
print('low coeffs at singular h,k',X,flush=True)
if all(not z for z in X):
 print('inconsistent: both columns vanish but right hand side is a unit',flush=True)
else:
 from pickle import dump
 dump((f,hk,X,d0),open('/tmp/mf25-resonance-cubic-lowdet-zero.pkl','wb'))
