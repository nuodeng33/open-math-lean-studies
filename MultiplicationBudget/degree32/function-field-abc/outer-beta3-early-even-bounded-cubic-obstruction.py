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
from sympy import groebner
from sympy.polys.domains import QQ
# Check the only normalization used in the regular chart by homogeneity.
ss,BB,QQ0=symbols('ss BB QQ0', nonzero=True)
r1={j:cancel(f.subs({r:1,a:1})) for j,f in rg.items()}
ff=[]
for j,weight in [(3,16),(11,14),(19,12)]:
    poly=aug(r1,main+(j,))
    assert cancel(rep(aug(rg,main+(j,)),{r:ss**2,b:ss**3*BB,q:ss*QQ0})
                  -a**4*ss**weight*rep(poly,{b:BB,q:QQ0}))==0
    ff.append(fraction(cancel(poly))[0])
w0=symbols('w0')
gb=groebner(ff+[w0*b*q*(4*b*b+3)*(12*q*q-1)-1],w0,q,b,domain=QQ)
X9=symbols('X9')
c8=(6746112000*X9**8-12409856000*X9**7-22449920000*X9**6
    -19953446400*X9**5-13301573760*X9**4-7372535328*X9**3
    -3412596744*X9**2-865616058*X9-57572775)
assert gb.reduce(c8.subs(X9,b*b))[1]==0
assert Poly(c8,X9).primitive()[0]==1
p7=Poly(c8,X9,modulus=7)
assert p7.degree()==8 and p7.is_irreducible
assert expand(aug(d0,main+(11,))-131220*l**4*z**9*(q-z))==0
assert expand(aug(d0,main+(3,)).subs(q,z)+393660*l**4*z**12)==0
# b=q=0: H17 fixes the k correction, then R7 and H23 disagree.
# The three frozen entries on these specific rows are zero even at equality.
assert not expand((rows[23]-lin(high(23))).subs(q,0))
assert expand(rows[7]-lin(LL[7]))==0
assert expand(rows[17]-lin(high(17)))==0
Kfix=solve(b0[17],KA)[0]
Vfix=solve(b0[7].subs(KA,Kfix),VA)[0]
assert cancel(b0[23].subs({KA:Kfix,VA:Vfix})+Q(13,27)*a**3)==0
print('249: cubic-even bounded rank gaps give degree-eight descent or an original-row contradiction.')
