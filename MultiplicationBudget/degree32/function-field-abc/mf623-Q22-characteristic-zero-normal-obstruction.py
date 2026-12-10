"""Replay the genuine Q22 mod-7 witness and five-/six-minor normal ranks."""
from pathlib import Path
from itertools import combinations
from sympy import Poly, Matrix, expand, gcd, sympify, together
from sympy.polys.domains import QQ
p=Path(__file__).resolve().parent
replay=p/'mf622-simultaneous-rescaled-weight-gap.py'
scope={'__file__':str(replay)}
exec(compile(replay.read_text(),str(replay),'exec'),scope)
P,S,L,K,W,R=(scope[t] for t in ('Pp','S0','L','K','W','Rr'))
B=scope['Bb']
xs=(P,S,L,K,W,R)
F=scope['base']
G=[expand(B*f) for f in scope['diffs']]
Q22=Poly(sympify((p/'mf607-simultaneous-Q22.txt').read_text()),P,S,domain=QQ).monic()
Qbar=Q22.clear_denoms()[1].primitive()[1]
prime=7
pt=(0,3,4,0,0,3)
subs=dict(zip(xs,pt))
def mod(c):
 n,d=c.as_numer_denom()
 assert int(d)%prime!=0,(n,d)
 return int(n)*pow(int(d),-1,prime)%prime
def v(f):return mod(f.subs(subs))
assert v(Qbar.as_expr())==0
grad=[v(Qbar.diff(x).as_expr()) for x in (P,S)]
assert grad==[4,6]
assert v(S*(30*P**2+10*P*S-50*P-45*S-3))!=0
den=F[0].coeff(K)
num=-F[0].subs(K,0)
A=F[1:4]
piv=[v(den),v(A[0].coeff(W)),v(F[4].coeff(R))]
assert all(piv)
red=[]
for j in [1,2]:
 minor=expand(A[0].coeff(W)*A[j].subs(W,0)-A[j].coeff(W)*A[0].subs(W,0))
 f=together(minor.subs(K,num/den)).as_numer_denom()[0]
 f=Poly(f,L,P,S,domain=QQ).primitive()[1]
 assert f.degree(L)==6
 z=Poly(f.as_expr().subs({P:0,S:3}),L,domain=QQ)
 assert z.degree()==6 and all(int(c.q)%7 for c in z.all_coeffs()) and mod(z.LC())!=0
 red.append(Poly.from_list([mod(c) for c in z.all_coeffs()],L,modulus=7).monic())
assert gcd(*red)==Poly(L+3,L,modulus=7)
assert all(v(f)==0 for f in F)
J=Matrix([[v(f.diff(x)) for x in xs] for f in F])
g=Matrix([v(f) for f in G])
M=J.row_join(g)
assert list(g)==[1,4,2,4,6,2,4]
assert all(mod(J[list(rows),:].det())==0 for rows in combinations(range(7),6))
j0=next((rows,cols,mod(J[list(rows),list(cols)].det())) for rows in combinations(range(7),5) for cols in combinations(range(6),5) if mod(J[list(rows),list(cols)].det()))
m0=next((rows,cols,mod(M[list(rows),list(cols)].det())) for rows in combinations(range(7),6) for cols in combinations(range(7),6) if mod(M[list(rows),list(cols)].det()))
print("Q22 gradient",grad,"K W R pivots",piv)
print("mod 7 monic high minors",[f.as_expr() for f in red],"gcd",gcd(*red).as_expr())
print("point",pt,"normal column",list(g),"nonzero rank witnesses",j0,m0)
print("MF25_Q22_CHAR0_NORMAL_OBSTRUCTION_623_OK")
