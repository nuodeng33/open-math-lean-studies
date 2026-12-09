"""Exact cubic residue q,t compatibility, no conflation with modular counts."""
import sympy as S
from pickle import load,dump
f,det,H=load(open('/tmp/mf25-resonance-cubic-high-reduce.pkl','rb'))
r,A,F,U,h,k,q,t=S.symbols('r A F U h k q t')
P=S.QQ.frac_field(h,k,q,t)
def red(g):return S.rem(S.expand(g),f,r,domain=P).expand()
V={i:red(z.subs({A:0,F:1,U:1})) for i,z in H.items()}
def cf(g,x,d):return g.coeff(x,d)
def sub(e,x,a,b):
 deg=S.degree(e,x)
 return red(sum((cf(e,x,i)*(-b)**i*a**(deg-i) for i in range(deg+1)),S.Integer(0)))
a,b=(cf(V[23],q,i) for i in (1,0))
assert a and b
W={i:sub(V[i],q,a,b) for i in (19,18,17)}
t1,t0=(cf(W[17],t,i) for i in (1,0))
assert t1
R0=W[19];R1=sub(W[18],t,t1,t0)
# Necessary R0=R1=0 for the ordinary q,t pivots; keep the two exact guards.
print('q slope degrees',S.degree(a,h),S.degree(a,k),'t slope',S.degree(t1,h),S.degree(t1,k),flush=True)
print('two exact bivariate rows',[(S.degree(g,h),S.degree(g,k),len(S.Add.make_args(g))) for g in (R0,R1)],flush=True)
dump((f,red(det.subs(U,1)),a,b,t1,t0,R0,R1),open('/tmp/mf25-resonance-cubic-qt-exact.pkl','wb'))
