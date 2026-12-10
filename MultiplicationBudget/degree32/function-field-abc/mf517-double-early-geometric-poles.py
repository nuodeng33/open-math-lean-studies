#!/usr/bin/env python3
"""Original-row certificates for simultaneous early inputs at geometric poles."""
from pathlib import Path
import sys
from sympy import Poly, QQ, Rational, expand, groebner, symbols

here = Path(__file__).resolve().parent
sys.argv[1:] = [str(here)]
text = (here / "mf506-early-both-weights.py").read_text()
exec(text[:text.index("Q,Q3,T=(1,0)")])
Q, Q3, T = (1,0),(3,0),(0,1)
tables = {key: table(key) for key in ('lt','eq','gt')}
assert expand(C[5].subs(d[5],D7exact).subs({Y[2]:0,Y[3]:0,Y[5]:0})-10*d[2]*d[3])==0

# Exact low row coefficient extraction by monic division.
x = symbols('x')
P = lambda f: Poly(f,x)
D = P(x**12+p*x**8+r*x**4+b)
O,E = P(h*x**9+k*x**5),P(a*x**10+l*x**6+i*x**2)
V = P(-2*a*h*x**7+v*x**3)
Q0,Z0 = P(x**32).div(D)
Qe,Ze = (-E*Q0).div(D)
Qo,Zo = (-O*Q0).div(D)
Qoo,Zoo = (-O*Qo).div(D)
Zooo = (-O*Qoo).rem(D)
Zm = (-O*Qe-E*Qo-V*Q0).rem(D)
R5 = Zo.nth(5)+2*h*Z0.nth(8)
R9 = Zo.nth(9)
R6 = Ze.nth(6)+2*a*Z0.nth(8)
M = [Zm.nth(11), Zm.nth(7), Zm.nth(3)-10*a*h*Z0.nth(8)]
Bv = [z.diff(v) for z in M]
assert Bv == [2*b+4*p**3-6*p*r,-4*b*p-p**4+6*p**2*r-3*r**2,
              6*b*p**2-4*b*r+p**5-4*p**3*r+3*p*r**2]
regs = [('p',{p:1}),('r',{p:0,r:1}),('b',{p:0,r:0,b:1})]
for key,reg in regs:
    base = [z.subs(reg) for z in Bv]
    assert list(groebner(base,r,b,domain=QQ)) == [1]
    print('d9 push works on support',key,flush=True)

for tag,g in tables.items():
    assert g[17,Q3]==-64*h and expand(g[17,T]-3*(2*p*h+k))==0
    if tag=='lt':
        assert g[18,Q3]==0 and g[18,T]==3*h**2
        continue
    eq = tag=='eq'
    assert g[18,Q3]==-64*a and expand(g[18,T]-3*(2*p*a+l+(h**2 if eq else 0)))==0
    assert g[23,Q]==-80*a*h
    assert expand(g[19,Q].subs({h:0,a:0})-2*v)==0
    assert expand(g[19,Q].subs({a:0,l:0})-2*(v-(18*h**3 if eq else 0)))==0
    if eq:
        sub={a:0,l:-h**2,v:15*h**3}
        assert expand(g[19,Q].subs(sub,simultaneous=True))==0
        assert g[15,Q3].subs(sub,simultaneous=True)==0
        assert expand(g[15,T].subs(sub,simultaneous=True)-40*h**3)==0
    sub={h:1,k:-2*p,l:-2*p*a-int(eq),v:10*p*a+(Rational(5,3) if eq else 0)}
    assert expand(g[15,T].subs(sub,simultaneous=True))==0

def basis(rows,profile,reg,norm=None):
    fs=[expand(z.subs(profile,simultaneous=True).subs(reg).subs(norm or {})) for z in rows]
    return list(groebner(fs,r,b,a,l,i,k,domain=QQ,order='grevlex'))

lo_lt = [R5,R9,Zoo.nth(6)]
lo_eq = [R5,R9,R6+Zoo.nth(6)]+[z+Zooo.nth(j) for z,j in zip(M,(11,7,3))]
lo_gt = [R5,R6]+M
for key,reg in regs:
    for label,rows,prof in [
        ('q faster 2sigma<e',lo_lt,{h:0,k:1}),
        ('q faster 2sigma=e',lo_eq,{h:0,k:1,a:0,v:0}),
        ('t faster 2sigma=e',lo_eq,{h:1,k:-2*p,l:-2*p*a-1,v:10*p*a+Rational(5,3)}),
        ('tied 2sigma>e',lo_gt,{h:1,i:1,a:0,l:0,v:0}),
    ]:
        assert basis(rows,prof,reg)==[1],(key,label)
        print(key,label,'[1]',flush=True)
    for c in (l,i):
        assert basis(lo_gt,{h:0,k:1,a:0,v:0},reg,{c:1})==[1]
    for c in (a,i):
        result = basis(lo_gt,{h:1,k:-2*p,l:-2*p*a,v:10*p*a},reg,{c:1})
        assert result==([i] if key=='b' and c==a else [1]),(key,c,result)
    print(key,'strict mixed faster q/t: [1] with only faster-t b-only exception (i=0)' if key=='b'
          else 'strict mixed faster q/t: all [1]',flush=True)
print('MF25_DOUBLE_EARLY_GEOMETRIC_POLE_CERTIFICATE_OK',flush=True)
