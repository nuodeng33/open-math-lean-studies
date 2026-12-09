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

from sympy import gcd
hr=high(19)-q*high(23)
spect=solve(Dt,t)[0]
def reg12(f):return cancel(rep(f,ev).subs(t,spect).subs(r,12*q*q))
def res0(f):return cancel(f.subs({b:0,l:0,i:a*r/3}).subs(r,12*q*q))
def lg(f,n):return factor(linear_eq_to_matrix(f,n)[0].det())
B0=symbols('B0')
u3=5*B0**4-26784*B0**2+27806976
u11=-5*B0**6+28944*B0**4+27806976*B0**2+7497805824
BB0=b/q**3
assert cancel(lg(list(map(reg12,(LL[5],hr,L3))),(h,k,J0))
              -512*a*a*b*q**14*u3.subs(B0,BB0)/(b*b+1296*q**6))==0
assert cancel(lg(list(map(reg12,(LL[5],hr,L11))),(h,k,J0))
              -64*a*a*b*q**18*u11.subs(B0,BB0)/(3*(b*b+1296*q**6)**2))==0
assert gcd(u3,u11)==1
cl={j:reg12(f) for j,f in loeq.items()}
fl={j:reg12(f) for j,f in rows.items()}
lr={j:cancel(f.subs({a:1,q:1})) for j,f in cl.items()}
fr={j:cancel(f.subs({a:1,q:1})) for j,f in fl.items()}
# Scaling is in the original residue field (s=q), no extracted root.
ss=symbols('ss',nonzero=True)
vs=(MA,KA,JA,VA)
zz0=dict.fromkeys(vs,0)
S0={b:ss**3*B0,q:ss,MA:a*a*MA/ss,KA:a*a*KA,JA:a*a*ss*JA,VA:a**3*VA}
sc={3:a**3*ss**5,5:a*a*ss**5,7:a**3*ss**4,11:a**3*ss**3,17:a*a*ss**2,19:a**3*ss,23:a**3}
for j in sc:
    assert cancel(rep(cl[j],S0)-sc[j]*lr[j].subs(b,B0))==0
    assert cancel(rep(fl[j].subs(zz0),S0)-sc[j]*ss/a**3*fr[j].subs(zz0).subs(b,B0))==0
seq=[(5,7,23,19,j) for j in (3,11,17)]
lc=[aug(lr,ix) for ix in seq]; fc=[aug(fr,ix) for ix in seq]
def num(f):return fraction(cancel(f))[0]
assert fc[2]==0
assert Poly(gcd(num(fc[0]),num(fc[1])),b).degree()==0
assert Poly(gcd(num(lc[2]),num(lc[0])),b).degree()==0
crit=Poly(gcd(num(lc[2]),num(lc[0]*fc[1]-lc[1]*fc[0])),b).primitive()[1]
P6=5*b**6-28944*b**4+1866240*b**3-72596736*b**2+2418647040*b-3627970560
assert crit.as_expr()==P6
assert Poly(P6,b,modulus=7).degree()==6 and Poly(P6,b,modulus=7).is_irreducible

CB={j:res0(f) for j,f in loeq.items()}; FB={j:res0(f) for j,f in rows.items()}
assert expand(lg([CB[j] for j in (5,7,23,19)],vs)-19906560*a**2*q**10)==0
assert expand(aug(CB,seq[0])-24843386880*a**5*q**15)==0
assert aug(CB,(5,7,23,3,11))==0
assert expand(aug(FB,(5,7,23,3,11))-293534171136*a**2*q**18)==0
print('254: bounded r=12q² resonance has no odd-degree place; critical degree-six descent checked.')
