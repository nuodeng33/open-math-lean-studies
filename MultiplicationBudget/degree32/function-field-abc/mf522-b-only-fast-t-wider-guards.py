#!/usr/bin/env python3
"""Exact normalized expressions and the wider fast-t angular parity proof."""
from pathlib import Path
from sympy import expand, Poly, Rational, solve, factorint
base=Path(__file__).with_name('mf521-b-only-faster-t-quadratic-jet.py').read_text()
base=base[:base.index('lin=lambda')]
base=base.replace('if ix+iy+sum(idx[2:])>stage:','if stage is not None and ix+iy+sum(idx[2:])>stage:')
base=base.replace('if ix+iy+sum(idx[2:-1])>N:','if N is not None and ix+iy+sum(idx[2:-1])>N:')
# The extraction functions still assert integrality for every full monomial.
base=base.replace(',deg,2)',',deg,None)').replace("    print('H',n,high[n],flush=True)",'').replace(
    "    print('R',n,low[n],flush=True)",'')
exec(base)
fast=(Pp,K,L,V,q,X,S0)
late=(Rr,I,J,W)
angles=fast+late
P0={z:0 for z in fast}
get0=lambda z:expand(z.subs(P0,simultaneous=True))
lin=lambda z:expand(sum(v*z.diff(v).subs({s:0 for s in angles},simultaneous=True) for v in angles))
assert all(get0(high[j])==0 for j in (17,18,15,23,19))
assert not high[19].has(*late) and lin(high[19])==0
assert not high[23].has(W) and not low[11].has(W)
assert get0(low[11])==expand(2*(I-3*Rr)*(J-3*Rr))
base_low={7:-4*Bb*(I+J-6*Rr),9:2*Bb*(J-3*Rr),10:2*Bb*(I-3*Rr)}
for row,v in base_low.items():
    assert get0(low[row])==expand(v)
    assert lin(low[row]-v)==0
    print('exact factored low baseline',row,v,flush=True)
sln=solve([lin(high[j]) for j in (17,18,15,23)],(K,L,V,q),dict=True)[0]
assert sln=={K:-2*Pp+3*X,L:-2*Pp-S0-X/3,V:10*Pp+5*S0/3-10*X/3,q:Pp+S0/6-5*X/6}
h19=Poly(high[19],*fast)
H2=sum(cc*__import__('math').prod(v**p for v,p in zip(fast,i))
       for i,cc in h19.terms() if sum(i)==2)
m=sln.copy(); del m[q]
assert expand(H2.subs(m,simultaneous=True).subs(Pp,q-S0/6+5*X/6)
              +Rational(2,3)*(60*q*q+5*S0*S0+220*S0*X+143*X*X))==0
assert expand(lin(low[11])-Bb*(lin(high[23])+80*q))==0
assert 220**2-4*5*143==36*1265
assert factorint(1265)=={5:1,11:1,23:1}
assert Rational(-143,60)==Rational(-2145,900)
assert factorint(2145)=={3:1,5:1,11:1,13:1}
print('exact full H19 independent of r,I,J,1/t; angular relation 60q²+5κ²+220κλ+143λ²',flush=True)

# Keep every frozen term in the exact H19, not just an initial Taylor jet.
Fz={j:symbols('f'+str(j)) for j in range(2,13)}
fs={Y[j]:(A if j%4==2 else Hh if j%4==3 else A*Hh if j%4==1 else 1)*Fz[j]
    for j in Fz}
diag=(Pp,K,L,V,q,Rr,I,J,W)+tuple(Fz.values())
U19=Poly(H[19].subs(d[5],D7exact).subs(Dsub).subs(fs),A,Hh,*diag)
checked=0
for (ex,ey,*idx),c in U19.terms():
    if not sum(idx[9:]):continue
    assert ey>=1 and (ey-1)%2==0
    ky=(ey-1)//2
    nx=ex-1+ky
    assert nx>=0 and nx%2==0
    if sum(idx[11:]):continue # frozen normalized index >=4
    # With only F2/F3, every monomial has at least two main powers,
    # no transverse factor, and normalized nonnegative exponents.
    assert not any(idx[5:9]) and nx//2+ky+sum(idx[:5])>=2
    checked+=1
assert checked>0
print('frozen H19 exact monomials with only scaled Y2/Y3 have at least two main powers:',checked,flush=True)
print('MF25_B_ONLY_FAST_T_WIDER_GUARDS_CERTIFICATE_OK',flush=True)
