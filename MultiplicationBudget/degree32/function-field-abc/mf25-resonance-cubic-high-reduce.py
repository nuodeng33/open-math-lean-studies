"""Cubic subchart: reduced high rows with eta^5 low regular pivot."""
from pathlib import Path
s=Path(__file__).with_name('mf25-resonance-cubic-second-low.py').read_text()
exec(s[:s.index("drift=")])
def c0(y):return y.subs({aa:0,ll:0,ii:0,uu:0,vv:0},simultaneous=True)
d0=m.subs({aa:0,ll:0});d1=n.subs({aa:0,ll:0})
na=R(m.coeff(ll)*d1-n.coeff(ll)*d0)
nl=R(n.coeff(aa)*d0-m.coeff(aa)*d1)
ni=R(ic*det)
def lin(v):
 return R(c0(v)*det+v.coeff(aa)*na+v.coeff(ll)*nl+v.coeff(ii)*ni)
nv=lin(vc);nu0=lin(uc)
Z={}
for n,d in H0.items():
 y=e(d)
 assert all(y.coeff(t,j)==0 for j in range(2,(S.degree(y,t) or 0)+1))
 y0=R(lin(y)+y.coeff(uu)*nu0+y.coeff(vv)*nv)
 ZA=R(y0.subs(F,F+7*A*U/8))
 CA=ZA.coeff(A);CF=ZA.coeff(F)
 print('row',n,'A terms',len(S.Add.make_args(CA)) if CA else 0,'F terms',len(S.Add.make_args(CF)) if CF else 0,flush=True)
 Z[n]=ZA
from pickle import dump
dump((f,det,Z),open('/tmp/mf25-resonance-cubic-high-reduce.pkl','wb'))
