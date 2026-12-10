from pathlib import Path
from sympy import *
from sympy.polys.fields import field
from functools import reduce
f=Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
__file__=str(f)
s=f.read_text();exec(s[:s.index('for key,reg in regs:\n    for label')])
Y=(a,l,i,v)
H=[sum(c*q**j*t**u for (m,(j,u)),c in tables['eq'].items() if m==n) for n in (17,18,23,19,15)]
S={p:1,h:1,r:2*k-3*k*k}
Lf=[expand(z.subs(S,simultaneous=True)) for z in lo_eq]
B=cancel(solve(Lf[1],b)[0])
assert cancel(Lf[0].subs(b,B))==0
assert Poly(Lf[1],b).degree()==1
assert not gcd(Lf[1].coeff(b),Lf[1].subs(b,0)).has(k)
print('b pivot cannot vanish at a genuine point',flush=True)
M,C=linear_eq_to_matrix(Lf[2:],Y)
D=denom(B)
M=M.applyfunc(lambda z:cancel(z.subs(b,B)*D))
C=C.applyfunc(lambda z:cancel(z.subs(b,B)*D))
d=expand(M.det())
Ns=[expand(x) for x in M.adjugate()*C]
assert all(expand(z)==0 for z in M*Matrix(Ns)-d*C)
assert d!=0 and not gcd(d,reduce(gcd,Ns)).has(k)
print('Cramer augmented minors exclude every determinant-zero point',flush=True)
K,x=field(k,QQ)
cv=K.from_expr
dd=cv(d)
nn=[cv(n)/dd for n in Ns]
def ev(F, syms, vals):
    ans=K.zero
    pol=Poly(F,*syms)
    for ps, coeff in pol.terms():
        tmp=cv(coeff)
        for val,j in zip(vals,ps):
            if j:tmp*=val**j
        ans+=tmp
    return ans
Hf=[expand(z.subs(S,simultaneous=True)) for z in H]
syms=(b,*Y,q,t)
vals=(cv(B),*nn)
def lin(j, pos, fix):
    v0=ev(Hf[j],syms,(*vals,*fix(K.zero)))
    v1=ev(Hf[j],syms,(*vals,*fix(K.one)))
    assert v1!=v0 and v0.numer.gcd((v1-v0).numer).degree()==0
    print("high pivot singularity impossible",j,flush=True)
    return -v0/(v1-v0)
assert Poly(Hf[2],q,t).degree(q)==1 and Poly(Hf[2],q,t).degree(t)==0
qv=lin(2,0,lambda z:(z,K.zero))
assert Poly(Hf[0],t).degree()==1
tv=lin(0,1,lambda z:(qv,z))
out=[]
for j in (1,3,4):
    nnr = ev(Hf[j],syms,(*vals,qv,tv)).numer
    print('remaining high',j,'numerator degree',nnr.degree(),flush=True)
    out.append(nnr)
assert reduce(lambda a,b:a.gcd(b),out).degree()==0
print('remaining three high residuals give unit gcd over QQ[k]')
print('MF25_EQUAL_P_UNIT_H_ONE_PARABOLA_NO_GEOMETRIC_POINTS_649_OK')
