from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-punit-high-unit-pivot.py').read_text())

jscale=symbols('jscale')
horizontal=Hmix.subs({a:jscale*a,l:jscale*l,i:jscale*i},simultaneous=True)*Matrix([Hh/jscale,Kh/jscale,Jh/jscale,Vh])+src
original=Hmix*Matrix([Hh,Kh,Jh,Vh])+src
assert all(cancel(x-y)==0 for x,y in zip(horizontal, [original[0]/jscale,*original[1:]]))

M0=Matrix([e6,e10]).jacobian((a,l,i))
A0,L0,I0=M0[0,:].cross(M0[1,:]).applyfunc(expand)
Mix=Hmix.subs({a:A0,l:L0,i:I0},simultaneous=True)
F=Poly(Mix.det(method='domain-ge'),b,r,domain=QQ).primitive()[1].as_expr()
assert Poly(F,b,r).total_degree()==16
print('272 original even rank-two low determinant degree',Poly(F,b,r).total_degree(),flush=True)
Xs=[]
for j in range(4):
    Z0=Mix.copy()
    Z0[:,j]=-src
    Xj=Poly(Z0.det(method='domain-ge'),b,r,domain=QQ).primitive()[1].as_expr()
    Xs.append(Xj)
    Pj=resultant(F,Xj,b)
    pj=Poly(Pj,r,domain=QQ)
    print('272 augmented col',j,'degree',Poly(Xj,b,r).total_degree(),'resultant degree',pj.degree(),flush=True)
    if j==0: pg=pj
    else: pg=pg.gcd(pj)
    print('272 gcd degree now',pg.degree(),flush=True)
assert not pg.is_zero
fac=pg.sqf_part().factor_list()[1]
print('272 joint projection factors',[(P.degree(),e) for P,e in fac],flush=True)
assert [P.degree() for P,_ in fac]==[3,6,61]
assert fac[0][0].monic()==Poly(P3r,r,domain=QQ).monic()
assert fac[1][0].monic()==Poly(P6r,r,domain=QQ).monic()
I1=groebner([F,*Xs,P3r],b,r,domain=QQ)
assert I1.reduce(A0)[1]==0
from hashlib import sha256
P61=fac[-1][0].monic()
print('272 degree-61 monic coefficient SHA256',sha256(','.join(map(str,P61.all_coeffs())).encode()).hexdigest())
print('272 cubic excluded at even rank two; only the degree-61 low-pivot-loss projection remains for odd places.')
