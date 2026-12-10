#!/usr/bin/env python3
"""Exact QQ[P,S]/(Q22) arithmetic for both cubic jet systems."""
from pathlib import Path
p=Path(__file__).resolve().parent
src=p/'mf607-Q22-projection-and-infinity.py'
s=src.read_text()
exec(compile(s[:s.index('\nR0=')],str(src),"exec"))
print("formed exact high minors in L", [Poly(g,L).degree() for g in out],flush=True)
ss=subresultants(out[0],out[1],L)
print("subresultant degrees",[(Poly(q,L).degree(),len(Poly(q,L,Pp,S0).terms())) for q in ss],flush=True)
q1=next(q for q in ss if Poly(q,L).degree()==1)
q1=Poly(q1,L,Pp,S0,domain=QQ).primitive()[1].as_expr()
from sympy.polys.rings import ring as pring
QQR,pp,sp=pring((Pp,S0),QQ,order='lex')
qq=QQR.from_expr(Q22.as_expr())
ln=QQR.from_expr(-q1.subs(L,0))
ld=QQR.from_expr(expand(q1).coeff(L))
gg=ln.gcd(ld)
print("common subresultant content",len(gg),"pre simplified",len(ln),len(ld),flush=True)
ln=ln.exquo(gg).rem([qq])
ld=ld.exquo(gg).rem([qq])

assert ld
print("L coefficients normalized",len(ln),len(ld),flush=True)
def reduce_f(expr):
    expr=Poly(expr,L)
    out=QQR.zero
    pwr=QQR.one
    for c in expr.all_coeffs():
        p0=QQR.from_expr(expand(c)).rem([qq])
        out=(ln*out+(pwr*p0).rem([qq])).rem([qq])
        pwr=(pwr*ld).rem([qq])
    return out
def numerator(g):
 return together(g.subs(K,num/den)).as_numer_denom()[0]
piv=[den,H[0].coeff(W),O[0].coeff(Rr)]
for i,p0 in enumerate(piv):
 z0=reduce_f(numerator(p0))
 print('pivot',i,'nonzero',bool(z0),len(z0),flush=True)
 assert z0
for name,arr,vv in [('high',H,W),('low',O,Rr)]:
 for j in (1,2):
    h0=arr[0].coeff(vv)*arr[j].subs(vv,0)-arr[j].coeff(vv)*arr[0].subs(vv,0)
    rr=reduce_f(numerator(h0))
    assert not rr,(name,j,len(rr))
    print(name,j,'generic remainder exactly zero',flush=True)
print("MF25_Q22_ALL_CUBIC_JETS_RATIONAL_RECOVERY_611_OK",flush=True)
