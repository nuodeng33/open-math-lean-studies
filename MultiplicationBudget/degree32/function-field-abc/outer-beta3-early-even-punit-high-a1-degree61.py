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
from sympy import subresultants
pp=next(P.monic() for P,_ in fac if P.degree()==61)
R=lambda x:Poly(x,r,domain=QQ).rem(pp)
for j,Xj in enumerate(Xs):
    ss=subresultants(F,Xj,b)
    print("277 subresultant degrees",j,[Poly(B,b).degree() for B in ss],flush=True)
    for W in reversed(ss):
        terms=[(k[0],R(c)) for k,c in Poly(W,b).terms()]
        terms=[(k,c) for k,c in terms if not c.is_zero]
        if not terms:continue
        deg=max(k for k,_ in terms)
        print("277 first nonzero at degree61",j,deg,flush=True)
        if deg != 1: break
        pa=dict(terms)
        den=pa[1]
        num=-pa.get(0,R(0))
        def scaled(E):
            ep=Poly(E,b)
            cs=ep.all_coeffs()
            val,fac0=R(cs[0]),R(1)
            for co in cs[1:]:
                fac0=(fac0*den).rem(pp)
                val=(num*val+R(co)*fac0).rem(pp)
            return val
        results=[scaled(Z).is_zero for Z in [F,*Xs]]
        print("277 linear b and exact compatibility",results,"cross A nonzero",not scaled(A0).is_zero,flush=True)
        assert all(results)
        assert not scaled(A0).is_zero
        # A compatible 4x4 matrix with nonzero 3x3 minor has rank three.
        # Nonvanishing over QQ[r]/P61 is proved by mapping integral-at-p
        # coefficients of that minor to a finite field where its image is nonzero.
        from itertools import combinations
        from sympy import primerange
        def rational_mod(q0,p):
            q0=QQ.convert(q0)
            return int(q0.numerator)*pow(int(q0.denominator),-1,p)%p
        def up_eval(poly,p,r0):
            v=0
            for c in poly.all_coeffs():
                v=(r0*v+rational_mod(c,p))%p
            return v
        def bipoly_eval(P,p,r0,b0):
            return sum(rational_mod(c,p)*pow(b0,e[0],p)*pow(r0,e[1],p)
                       for e,c in Poly(P,b,r,domain=QQ).terms())%p
        found=None
        for p in primerange(101,3000):
            try:
                for r0 in range(p):
                    if up_eval(pp,p,r0)!=0:continue
                    dp=up_eval(den,p,r0)
                    if not dp:continue
                    b0=up_eval(num,p,r0)*pow(dp,-1,p)%p
                    data=Matrix(4,4,lambda j,k:bipoly_eval(Mix[j,k],p,r0,b0))
                    for js in combinations(range(4),3):
                        for ks in combinations(range(4),3):
                            dd=int(data.extract(js,ks).det())%p
                            if dd:
                                found=(p,r0,b0,js,ks,dd)
                                break
                        if found:break
                    if found:break
            except ValueError:
                continue
            if found:break
        assert found is not None
        print("277 rank-three minor witness",found,flush=True)
        if all(results):
            from json import dumps
            enc=lambda P:[str(c) for c in P.all_coeffs()]
            Path('mf277-exact-linear-b.json').write_text(dumps({'P61':enc(pp),'num':enc(num),'den':enc(den)},indent=2))
        raise SystemExit(0)
