from pathlib import Path
from sympy import resultant, together
exec(Path(__file__).with_name('outer-beta3-early-even-punit-high-unit-pivot.py').read_text())

sub0={a:0,l:1}
even=[expand(f.subs(sub0,simultaneous=True)) for f in [e6,e10]]
A10=even[1].coeff(b)
assert A10==2*i-6
P2=-3*r*r-6*r+7
assert expand(even[1].subs(i,3)-P2)==0 and Poly(P2,r,domain=QQ).is_irreducible
xbase=-even[1].subs(b,0)/A10
numer=lambda f:cancel(f).as_numer_denom()[0]
Y1=numer(even[0].subs(b,xbase))
M=Hmix.subs(sub0,simultaneous=True)
Bv=-src.subs(sub0,simultaneous=True)
F0=factor(M.det(method='domain-ge'))
assert F0!=0
Vs=[]
for j in range(4):
    Mj=M.copy()
    Mj[:,j]=Bv
    Vs.append(factor(Mj.det(method='domain-ge')))

Fd=Poly(numer(F0.subs(b,xbase)),i,r,domain=QQ)
Dres=Poly(resultant(Y1,Fd.as_expr(),i),r,domain=QQ)
print('275 singular a=0 F degrees',Fd.total_degree(),Dres.degree(),flush=True)
Vproj=Dres
shift=[]
for j,V0 in enumerate(Vs):
    N0=Poly(numer(V0.subs(b,xbase)),i,r,domain=QQ)
    shift.append(N0)
    P=Poly(resultant(Y1,N0.as_expr(),i),r,domain=QQ)
    Vproj=Vproj.gcd(P)
    print('275 singular a=0 augmented',j,P.degree(),'gcd deg',Vproj.degree(),flush=True)
Fproj=Vproj.sqf_part().factor_list()[1]
print('275 singular a=0 projection irreducibles',[(f.monic().as_expr(),f.degree()) for f,_ in Fproj],flush=True)

guard=Poly(i-3,i,r,domain=QQ)
for pp,ee in Fproj:
    if pp.degree()%2:
        G=groebner([Y1,Fd,*shift,pp.as_expr()],i,r,domain=QQ)
        z0=G.reduce(guard.as_expr())[1]
        z1=1
        for k0 in range(1,6):
            z1=G.reduce(expand(z1*guard.as_expr()))[1]
            if z1==0:break
        print('275 singular a=0 odd projection',pp.degree(),'guard gone',z1==0,'basis',len(G),flush=True)
print('275 singular a=0 finished',flush=True)

# Exact normal forms over QQ(r) for speed, but project original numerator
# using a resultant after clearing only denominators from the leading coefficient.
YY=Poly(Y1,i,domain=QQ.frac_field(r))
print("276 even polynomial",YY.as_expr(), "LC", factor(YY.LC()),flush=True)
for x in [*v0,diff[17].subs(sub0,simultaneous=True)]:
    print("276 constraint",x,flush=True)
assert expand(YY.LC()-P2)==0
def red(u):
    return Poly(u,i,domain=QQ.frac_field(r)).rem(YY)
def mul(*us):
    out=red(1)
    for u in us:
        out=(out*u).rem(YY)
    return out
def power(u,e):
    return mul(*([u]*e))
def rat_pair(u):
    nu,de=cancel(u).as_numer_denom()
    return red(nu),red(de)
H0,K0,J0,V0=[rat_pair((g/F0).subs(b,xbase)) for g in Vs]
def rac_add(x,y):
    return mul(x[0],y[1])+mul(y[0],x[1]),mul(x[1],y[1])
def rac_mul(x,y):
    return tuple(mul(k,j) for k,j in zip(x,y))
def rac_const(c):
    return red(c),red(1)
def rac_scale(c,x):
    return rac_mul(rac_const(c),x)
Q0=rac_add(rac_scale(6,H0),rac_scale(-2,V0))
T0=rac_scale(Q(1,3),rac_add(rac_add(rac_scale(2*i-36,Q0),rac_scale(20,rac_mul(Q0,Q0))),rac_const(15)))
parts=[H0,K0,J0,V0,Q0,T0]
def clear_reduce(expr):
    pp=Poly(expr,Hh,Kh,Jh,Vh,q,t)
    ds=[max(j[i0] for j,_ in pp.terms()) for i0 in range(len(parts))]
    out=red(0)
    for jj,cc in pp.terms():
        out+=mul(red(cc),*(mul(power(N,k),power(D,d-k)) for (N,D),d,k in zip(parts,ds,jj)))
    return Poly(together(out.as_expr()).as_numer_denom()[0],i,r,domain=QQ).primitive()[1].as_expr()
# Check Cramer denominators can vanish only on guards (F=0, i=3).
guards=Poly((i-3)*Fd.as_expr(),i,r,domain=QQ)
for g in Vs:
    de=Poly(cancel((g/F0).subs(b,xbase)).as_numer_denom()[1],i,r,domain=QQ)
    while True:
        gg=de.gcd(guards)
        if gg.total_degree()==0: break
        de=de.exquo(gg)
    assert de.total_degree()==0
assert clear_reduce(E18.subs(sub0,simultaneous=True))==0
proj=Poly(0,r,domain=QQ)
regular_rows=[]
for f in [*v0,diff[17].subs(sub0,simultaneous=True)]:
    rr=clear_reduce(f)
    regular_rows.append(rr)
    res=Poly(resultant(Y1,rr,i),r,domain=QQ)
    proj=proj.gcd(res)
    print('276 regular a=0 row and projection',Poly(rr,i,r).total_degree(),res.degree(),proj.degree(),flush=True)
print('276 factors',[(gg.monic().as_expr(),gg.degree(),nn) for gg,nn in proj.factor_list()[1]],flush=True)
orig23=high23.subs(sub0,simultaneous=True)
assert expand(orig23.subs(q,6*Hh-2*Vh))==0
# For the sole odd projection factor, specialize the residual constraints
# to its residue field without constructing an approximate algebraic root.
for ff,_ in proj.factor_list()[1]:
    if ff.degree()%2==0: continue
    def remr(u): return Poly(u,r,domain=QQ).rem(ff).as_expr()
    def rrmod(p):
        return sum(remr(c)*i**ee[0] for ee,c in Poly(p,i).terms())
    implied=[]
    for rr in regular_rows:
        ss=rrmod(rr)
        print("276 specialize odd",ff.degree(),"row degree",Poly(ss,i).degree(),flush=True)
        if ss==0: continue
        if not ss.has(i):
            implied.append("nonzero constant")
            continue
        assert Poly(ss,i).degree()==1
        assert remr(Poly(ss,i).LC())!=0
        ss_poly=Poly(ss,i)
        # Evaluate at -A/B in QQ[r]/(ff) while scaling by B^degree;
        # B is nonzero so this has the same vanishing test as a resultant.
        B=Poly(ss_poly.LC(),r,domain=QQ).rem(ff)
        A=Poly(-ss_poly.nth(0),r,domain=QQ).rem(ff)
        assert not B.is_zero
        def scaled_eval(poly):
            coeffs=Poly(poly,i).all_coeffs()
            w=Poly(coeffs[0],r,domain=QQ).rem(ff)
            scale=Poly(1,r,domain=QQ)
            for c in coeffs[1:]:
                scale=(scale*B).rem(ff)
                w=(A*w+Poly(c,r,domain=QQ)*scale).rem(ff)
            return w
        if scaled_eval(Fd.as_expr()).is_zero:
            implied.append("low determinant zero")
        if not scaled_eval(Y1).is_zero:
            implied.append("even equation impossible")
        print("276 checked specialized row",implied,flush=True)
        if implied: break
    print("276 odd implications",implied,flush=True)
    assert implied
print("276 all regular a=0 odd high-e double-unit places excluded by exact specialization.",flush=True)
