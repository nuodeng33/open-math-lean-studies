from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-bounded-frozen-obstruction.py').read_text())
# Pure source with frozen terms Y2,Y5 omitted. Work before setting p=0.
eqs=[];ers=[];ors=[]
QE=p0(0);QO=p0(0)
for idx in range(4):
    se0=p0(x**32) if idx==0 else -Eq*QE
    QE,RE=divmod(se0,Dq);eqs.append(QE);ers.append(RE)
    so0=(p0(UU*x**29) if idx==0 else -Eq*QO)-Hq*QE
    if idx>0:so0-=Tq*eqs[idx-1]
    QO,RO=divmod(so0,Dq);ors.append(RO)
lowSrc={
 5:ors[2].nth(5)-UU*ers[2].nth(8)/4,
 7:ors[3].nth(7)-UU*ers[3].nth(10)/4,
 11:ors[3].nth(11),
 3:ors[3].nth(3)+UU*aa*ers[2].nth(8)/4
      -UU*(ers[3].nth(6)+2*aa*ers[2].nth(8))/8,
}
ps={pp:0,rr:r,bb:b,aa:a,ll:l,ii:i,UU:1}
lowSrc={j:expand(rep(Ff,ps)) for j,Ff in lowSrc.items()}
for j in (17,23,19):
    val=0
    Wt=checks['weights']
    for (qq,tt),c0 in Pexact[j].terms():
        z0=expand(c0.subs(fix,simultaneous=True))
        for ex,cc in Poly(z0,*Wt).terms():
            if not cc:continue
            n0=sum(w[0]*n for w,n in zip(Wt.values(),ex))
            n1=sum(w[1]*n for w,n in zip(Wt.values(),ex))
            k0=2 if j==17 else 3
            assert n0>=3 and 3*n0+2*n1>=9+2*k0
            if (n0,n1)==(3,k0):
                for name,nn in zip(Wt,ex):cc*=name**nn
                val+=cc*q**qq*t**tt
    ps0={D0[2]:a,D0[4]:0,D0[6]:l,D0[8]:r,D0[10]:i,D0[12]:b,Y0[3]:1}
    lowSrc[j]=expand(rep(val,ps0))
loeq={j:lin(LL[j])+lowSrc[j] for j in (3,5,7,11)}
loeq.update({j:lin(high(j))+lowSrc[j] for j in (17,19,23)})
rg={j:cancel(rep(f,ev).subs(t,solve(Dt,t)[0])) for j,f in loeq.items()}
d0={j:cancel(rep(rep(f,{a:0,i:-2*b*l/r,t:tD}),se)) for j,f in loeq.items()}
b0={j:cancel(f.subs({b:0,q:0,l:0,i:a*r/3})) for j,f in loeq.items()}

from itertools import combinations
from sympy import groebner
from sympy.polys.domains import QQ
order=(3,5,7,11,17,19,23)
vars0=(MA,KA,JA,VA)
cub={j:cancel(f.subs({r:1,a:1})) for j,f in rg.items()}
froz={j:cancel(f.subs({r:1,a:1})) for j,f in reg.items()}
M,C=linear_eq_to_matrix([cub[j] for j in order],vars0)
Mf,Fc=linear_eq_to_matrix([froz[j] for j in order],vars0)
assert all(cancel(xx0)==0 for xx0 in M-Mf)
M=M.applyfunc(cancel); C=C.applyfunc(cancel); Fc=Fc.applyfunc(cancel)
ss,BB,QQ0=symbols("ss BB QQ0",nonzero=True)
S0={r:ss**2,b:ss**3*BB,q:ss*QQ0,MA:a*a*MA/ss,KA:a*a*KA,JA:a*a*ss*JA,VA:a**3*VA}
R0={3:a**3*ss**5,5:a*a*ss**5,7:a**3*ss**4,11:a**3*ss**3,17:a*a*ss**2,19:a**3*ss,23:a**3}
for j in order:
    assert cancel(rep(rg[j],S0)-R0[j]*rep(cub[j],{b:BB,q:QQ0}))==0
    assert cancel(rep(reg[j].subs(dict.fromkeys(vars0,0)),S0)-R0[j]*ss/a**3*rep(froz[j].subs(dict.fromkeys(vars0,0)),{b:BB,q:QQ0}))==0
Z=M.row_join(C).row_join(Fc)
Xc0,Yc0,wi=symbols('Xc0 Yc0 wi')
def intr(f):
    f=Poly(fraction(cancel(f.subs(q,Yc0/b)))[0],b)
    ex=[e[0] for e,c in f.terms() if c]
    assert len({x%2 for x in ex})==1
    return expand(sum(c*Xc0**(j[0]//2) for j,c in f.terms()))
g0=[]
for ix in combinations(range(7),6):
    m=cancel(Z[list(ix),:].det(method='domain-ge'))
    if not m: continue
    pp0=intr(m)
    g0.append(pp0)
gd=Xc0*Yc0*(4*Xc0+3)*(12*Yc0**2-Xc0)
# Remove only factors supported on the actual guards to keep the basis small.
gte=[]
for p0 in g0:
    while True:
        h0=gcd(p0,gd)
        if Poly(h0,Xc0,Yc0).total_degree()==0:break
        p0=cancel(p0/h0)
    gte.append(p0)
gb=groebner(gte+[wi*gd-1],wi,Yc0,Xc0,domain=QQ)
p=gb.polys[-1].as_expr()
assert p.free_symbols=={Xc0}
p27=Poly(p,Xc0,domain=QQ).clear_denoms()[1].primitive()[1]
assert p27.degree()==27
assert gb.reduce(p27.as_expr())[1]==0
p619=Poly(p27.as_expr(),Xc0,modulus=619)
assert p619.degree()==27 and p619.is_irreducible
print("251: Gröbner leading monomials:",[ff.LM(order=gb.order).exponents for ff in gb.polys])
print('251: intrinsic mixed critical polynomial, primitive coefficients:',p27.all_coeffs())
print('251: regular critical residue has a necessary degree-27 constant subfield, not a parity conclusion.')
