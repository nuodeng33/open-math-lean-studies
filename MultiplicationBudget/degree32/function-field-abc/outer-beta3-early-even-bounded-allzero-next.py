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

from sympy import solve
spec0={b:0,q:0,t:0,l:0,i:a*r/3}
Bzero={j:cancel(f.subs(spec0)) for j,f in loeq.items()}
cor=solve([Bzero[j] for j in (5,7,11,23)],(MA,KA,JA,VA))
assert cor=={JA:0,KA:-Q(17,72)*a**2,MA:0,VA:-Q(11,24)*a**3}
assert ors[0].nth(9)==0
Q1z=p0(MA*x**9+KA*x**5+JA*x)
dR9=(-Q1z*QB0).rem(Dq).nth(9)
LR9=expand(rep(ors[2].nth(9)+dR9,ps).subs(spec0).subs(cor))
assert expand(LR9-Q(7,36)*a*a*r*r)==0
assert expand(ers[1].nth(10).subs({pp:0,bb:0})+3*ll*rr**2)==0
# Check H18 below the first p,b or cubic-even scale; p,d6 may drift.
Bb=checks['boxes']
tri=((0,0),(Q(2,3),0),(Q(2,3),Q(4,3)))
def test_box(expr,mu,strict_level):
    for ex,cc in Poly(expand(expr),*Bb).terms():
        if not cc:continue
        i0=sum(w[0]*n for w,n in zip(Bb.values(),ex))
        i1=sum(w[1]*n for w,n in zip(Bb.values(),ex))
        i2=ex[list(Bb).index(D0[4])]+ex[list(Bb).index(D0[6])]
        g=[i0+(i1-1)*ee+(i2-mu)*mm for ee,mm in tri]
        assert min(g)>=0
        if strict_level: assert g[2]>0
P18=Pexact[18]
test_box(P18.coeff_monomial(1),1,True)
test_box(P18.coeff_monomial(t0s),1,False)
test_box(P18.coeff_monomial(q0)-6*D0[2]*D0[8]+2*D0[10],0,True)
test_box(P18.coeff_monomial(q0**2),0,False)
test_box(P18.coeff_monomial(q0**3),0,False)
print('255: bounded low-e allzero corrections, exact R10 order, and delayed q checked.')
