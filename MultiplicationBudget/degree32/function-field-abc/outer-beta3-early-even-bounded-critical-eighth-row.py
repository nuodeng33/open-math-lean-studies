from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-bounded-critical-degree27.py').read_text())
Eraw=checks['E'].as_expr()
Bbox=checks['boxes']
def trunc(expr,target,order):
 out=0
 for ex,cc in Poly(expand(expr),*Bbox).terms():
    if not cc:continue
    n0=sum(w[0]*n for w,n in zip(Bbox.values(),ex))
    n1=sum(w[1]*n for w,n in zip(Bbox.values(),ex))
    assert 3*n0+2*n1>=order,(n0,n1,target,cc)
    if 3*n0+2*n1==order:
       assert (n0,n1) in target,(n0,n1,target,cc)
       for nm,n in zip(Bbox,ex):cc*=nm**n
       out+=cc
 return expand(out)
# Evaluate the exact centered odd baseline before taking p=0.
cb=trunc(Eraw.subs(fix,simultaneous=True),{(3,3),(5,0)},15)
cp=cb.subs(D0[4],0)
fpoly=trunc(Eraw.subs(fix,simultaneous=True).subs({D0[2]:0,D0[6]:0,D0[10]:0}),{(5,0)},15)
resp=0
for slot,U0,wd in [(3,MA,2),(7,KA,2),(11,JA,2),(9,VA,0)]:
 cc=Eraw.diff(D0[slot]).subs(fix,simultaneous=True)
 resp+=U0*trunc(cc,{(0,wd//2)},wd)
def residue(f):
 return expand(rep(f,{D0[2]:a,D0[4]:0,D0[6]:l,D0[8]:r,D0[10]:i,D0[12]:b,Y0[3]:1,q0:q,t0s:t}))
Cnew=residue(cp-fpoly.subs(D0[4],0))
Fnew=residue(fpoly.subs(D0[4],0)).subs({Y0[2]:0,Y0[5]:1})
Lnew=residue(resp)
sub=solve(Dt,t)[0]
def nv(f): return cancel(rep(f,ev).subs(t,sub).subs({a:1,r:1}))
Mn,Cn=linear_eq_to_matrix([nv(Lnew+Cnew)],vars0)
_,Fn=linear_eq_to_matrix([nv(Lnew+Fnew)],vars0)
Z1=Z.col_join(Mn.row_join(Cn).row_join(Fn))
assert expand(fpoly.subs(D0[4],0)-4*q0**3*DH)==0
def actual(f): return cancel(rep(f,ev).subs(t,sub))
assert cancel(rep(actual(Lnew+Cnew),S0)-a**3*ss**2*rep(nv(Lnew+Cnew),{b:BB,q:QQ0}))==0
assert cancel(rep(actual(Fnew),S0)-ss**3*rep(nv(Fnew),{b:BB,q:QQ0}))==0
znew=cancel(Z1[[0,1,2,3,4,7],:].det(method='domain-ge'))
assert znew!=0
np=intr(znew)
rem=gb.reduce(np)[1]
assert rem.free_symbols=={Xc0}
assert Poly(rem,Xc0).degree()==26
assert gcd(p27.as_expr(),rem)==1
print('252: eighth-row augmented minor contradicts the intrinsic degree-27 critical polynomial.')
