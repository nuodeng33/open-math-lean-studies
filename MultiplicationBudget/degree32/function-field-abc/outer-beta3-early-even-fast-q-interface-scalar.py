"""Order-five factorization on the nonexceptional q² interface."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-fast-q-on-q2-resonance.py').read_text())
def first_e_only(expr):
    zz=0
    for ex,cc in Poly(expr,*weights).terms():
        if not cc: continue
        u=sum(w[0]*n for w,n in zip(weights.values(),ex))
        v=sum(w[1]*n for w,n in zip(weights.values(),ex))
        assert u>=0 and u+2*v>=2
        if (u,v)==(0,1):
            for name,jj in zip(weights,ex): cc*=name**jj
            zz+=cc
    return expand(zz)
assert expand(first_e_only(Poly(Z2,m).nth(1)).subs(fastq)-20*d[6])==0
assert expand(first_e_only(c17.xreplace(change)).subs(fastq)-8*d[6])==0
kk,kap0,al=symbols('kk kap0 al')
S0=-16/(al*kk)
D0=10+S0
R5=(Q(64,5)*D0-Q(44,5)*S0-Q(3,2)*kap0*S0
    +Q(1280,3)/kk+20/al+64/(al*kk))
assert cancel((R5-128*kap0*(kk+4)/kk**2).subs(al,3*kk/64).subs(kap0,kk+Q(20,3)))==0
assert V.nth(0).free_symbols <= {d[2],d[4],*Y.values()}-{0,1}
lower(V.nth(0),ends_C)
lower(V.nth(1),ends_e)
xx0,rr0,bb0,ll0,KV,JV=symbols('xx0 rr0 bb0 ll0 KV JV')
def Pd(expr):
    return Poly(expr,xx0)
Dr=Pd(xx0**12+rr0*xx0**4+bb0)
Qr,Rr=divmod(Pd(xx0**32),Dr)
Er=Pd(ll0*(xx0**6-2*bb0*xx0**2/rr0))
Hr=Pd(KV*xx0**5+JV*xx0/8)
EQr=(-Er*Qr).quo(Dr)
HQr,HRr=divmod(-Hr*Qr,Dr)
assert expand(HRr.nth(5)+6*bb0*rr0*KV+Q(3,8)*rr0**2*JV)==0
RLr=(-Hr*EQr-Er*HQr).rem(Dr).nth(11)
residual=cancel(RLr.subs(JV,-16*bb0*KV/rr0))
assert cancel(residual+12*rr0*ll0*KV-2*ll0*KV*(4*bb0**2+3*rr0**3)/rr0**2)==0
print('240: original R11 excludes the frozen-scale nonexceptional q² interface.')
