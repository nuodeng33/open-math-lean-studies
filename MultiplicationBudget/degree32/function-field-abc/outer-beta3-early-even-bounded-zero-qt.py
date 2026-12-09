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
basej=(5,7,19,23)
def rzero(f):return cancel(rep(f,ev).subs({q:0,t:0}))
def dzero(f):return cancel(rep(rep(f,{a:0,i:-2*b*l/r,t:0,q:0}),se))
def bzero(f):return cancel(f.subs({b:0,q:0,t:0,l:0,i:a*r/3}))
def ld(f,n):
    return linear_eq_to_matrix(f,n)[0].det()
m3=ld(list(map(rzero,[LL[5],high(19),L3])),(h,k,J0))
m11=ld(list(map(rzero,[LL[5],high(19),L11])),(h,k,J0))
assert cancel(m3-256*a**2*b*r**4*(-16*b**2+13*r**3)/(3*D))==0
T2=4*b**4+7*b**2*r**3+6*r**6
assert cancel(m11-2048*a**2*b*r**3*T2/(3*D**2))==0
aa0=symbols('aa0')
assert gcd(-16*aa0+13,4*aa0**2+7*aa0+6)==1
assert expand(ld(list(map(dzero,[LL[5],high(19),L11])),(h,k,J0))-3888*l**2*z**7)==0

CR={j:rzero(f) for j,f in loeq.items()}
FR={j:rzero(f) for j,f in rows.items()}
assert aug(FR,basej+(17,))==0 and aug(FR,basej+(11,))==0
assert cancel(aug(CR,basej+(17,))-65536*a**4*b**4*r**9*(4*b**2+7*r**3)/(3*D**4))==0
A3=7616*b**6+49904*b**4*r**3+19188*b**2*r**6+1053*r**9
assert cancel(aug(CR,basej+(11,))-4096*a**5*b*r**11*A3/(27*D**5))==0
assert (7616*aa0**3+49904*aa0**2+19188*aa0+1053).subs(aa0,-Q(7,4))!=0
assert cancel(aug(FR,basej+(3,))-2048*a**2*b**2*r**8*(4*b**2+7*r**3)/(3*D**2))==0
assert cancel(aug(FR,(5,7,19,11,3))-2048*a**2*b*r**8*T2/(3*D**2))==0

CD={j:dzero(f) for j,f in loeq.items()}
FD={j:dzero(f) for j,f in rows.items()}
assert aug(FD,basej+(11,))==0
assert expand(aug(CD,basej+(11,))+58320*l**5*z**8)==0
assert expand(aug(FD,basej+(3,))+209952*l**2*z**14)==0

CB={j:bzero(f) for j,f in loeq.items()}
FB={j:bzero(f) for j,f in rows.items()}
assert expand(ld([CB[j] for j in (5,7,23,11)],(MA,KA,JA,VA))-512*a**2*r**6/3)==0
assert aug(CB,(5,7,23,3,11))==0
assert expand(aug(FB,(5,7,23,3,11))-512*a**2*r**9/9)==0
print('253: bounded q=t=0 residues are excluded for b unit, and for b=0 when e>=2/3.')
