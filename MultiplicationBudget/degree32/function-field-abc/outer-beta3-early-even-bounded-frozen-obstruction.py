"""The bounded high-e frozen obstruction, by augmented minors."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-bounded-feedback-gap.py').read_text())
A,F=V["A"],V["F"]
MA,KA,JA,VA=symbols('MA KA JA VA')
pres={h:MA,k:KA,J0:JA,v:VA,u:-2*a*MA}
def lin(f): return expand(rep(f.subs(U,0),pres))
# Exact source at the frozen order after subtracting the full baselines.
AP,AR=divmod(p0(A*x**30),Dq)
TF=p0((F/3-7*A*UU/24)*x**7)
RF=(p0(F*x**27)-Hq*AP-TF*QB0).rem(Dq)
dF=(7*A*UU-8*F)/12
c3F=F-2*(F/3-7*A*UU/24)-3*A*UU/4
assert expand((RF.nth(7)-UU*AR.nth(10)/4).subs(pp,0))==0
assert expand(RF.nth(11).subs(pp,0))==0
exc=expand((RF.nth(3)-c3F*RB0.nth(8)-UU*(AR.nth(6)-A*RB0.nth(8))/8).subs(pp,0))
assert expand(exc+rr**3*dF/2)==0
Pexact=checks['P']
pold=D0[4]
DH=(7*Y0[2]*Y0[3]-8*Y0[5])/12
# Bound H23,H19 at the exact odd baseline, before setting p=0.
# Vertices retain all ties; only weight (5,0) survives inside 2/3<e<2.
for j in (23,19):
    for mon,c0 in Pexact[j].terms():
        z0=expand(c0.subs(fix,simultaneous=True))
        w5=0
        Wt=checks['weights']
        for ex,cc in Poly(z0,*Wt).terms():
            if not cc:continue
            n0=sum(z[0]*n for z,n in zip(Wt.values(),ex))
            n1=sum(z[1]*n for z,n in zip(Wt.values(),ex))
            assert n0+Q(2,3)*n1>=5 and n0+2*n1>=5
            if (n0,n1)==(5,0):
                for vv,n in zip(Wt,ex):cc*=vv**n
                w5+=cc
        assert expand(expand(w5).subs(pold,0)-(DH if j==23 and mon==(1,0) else 0))==0
# Delta is nonzero, so solve the affine consistency test using A=0,F=1.
rows={j:lin(LL[j]) for j in (3,5,7,11)}
rows.update({j:lin(high(j)) for j in (17,19,23)})
rows[3]+=r**3/3
rows[23]-=2*q/3
def aug(eq,ids):
    M,C=linear_eq_to_matrix([eq[j] for j in ids],(MA,KA,JA,VA))
    return factor(M.row_join(C).det())
reg={j:cancel(rep(f,ev).subs(t,solve(Dt,t)[0])) for j,f in rows.items()}
main=(5,17,7,23)
P3=40*b**4*q-10*b**3*r**2+24*b**2*q*r**3-3*b*r**5+9*q*r**6
P19=10*b**2*q-3*b*r**2+3*q*r**3
fact=a*q*r**4*(12*q*q-r)/(3*D)
assert cancel(aug(reg,main+(3,))+512*fact*r*P3/b)==0
assert cancel(aug(reg,main+(11,))-256*fact*q*N11/b)==0
assert cancel(aug(reg,main+(19,))-1024*fact*q*P19)==0
xv,yv=symbols('xv yv')
rr1=40*xv**2+9
rr2=40*xv**2+24*xv+9
rr3=10*xv+3
assert expand(3*rr2-rr3**2-(20*xv**2+12*xv+18))==0
assert resultant(rr1,20*xv**2+12*xv+18,xv)!=0
rd={j:cancel(rep(rep(f,{a:0,i:-2*b*l/r,t:tD}),se)) for j,f in rows.items()}
assert expand(aug(rd,main+(11,))+489888*l*q**2*z**10*(4*q*q+z*z))==0
rz={j:cancel(f.subs({b:0,q:0,l:0,i:a*r/3})) for j,f in rows.items()}
assert expand(aug(rz,(5,17,7,3,11))-128*a*r**9*t)==0
print('248: the nonzero frozen input excludes every high-e bounded feedback-gap subchart.')
