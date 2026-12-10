from pathlib import Path
from sympy import *
f=Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
__file__=str(f)
s=f.read_text();exec(s[:s.index('for key,reg in regs:\n    for label')])
S={p:1,h:1}
H=[expand(sum(c*q**j*t**u for (m,(j,u)),c in tables['gt'].items() if m==n).subs(S)) for n in (17,18,23,19,15)]
L=[expand(f0.subs(S)) for f0 in lo_gt]
assert H[2].coeff(v)==2
v0=solve(H[2],v)[0]
hh=[expand(z.subs(v,v0)) for z in H]
ll=[expand(z.subs(v,v0)) for z in L]
print('v',v0,'H19',factor(hh[3]),'H17 t coeff',hh[0].coeff(t),flush=True)
assert expand(hh[3].coeff(l)+6*(k+2))==0
l0=solve(hh[3],l)[0]
assert expand(hh[0].coeff(t)-3*(k+2))==0
assert hh[1].coeff(i)==-2*q
t0=solve(hh[0],t)[0]

print('l0',factor(l0),'t0',factor(t0),flush=True)

rho={l:l0,t:t0}
i0=cancel(solve(hh[1].subs(rho),i)[0])


F15=cancel(hh[4].subs(rho).subs(i,i0)/a)
assert Poly(numer(F15),r).degree()==1
M0=3*k*k+15*k*q-3*k+40*q*q-90*q+42
R0=cancel(solve(F15,r)[0])
assert cancel(denom(R0)/(q*M0)) in QQ
assert cancel(F15.subs(r,R0))==0
print('r guard',factor(denom(R0)),flush=True)
from sympy.polys.fields import field
K,Q,K0=field((q,k),QQ)
C=K.from_expr
RR=C(R0)
def eval_field(f0, syms, configs):
    out=K.zero
    for mm,c in Poly(expand(f0),*syms).terms():
        w=C(c)
        for xx,j in zip(configs,mm):
            if j:w*=xx**j
        out+=w
    return out
assert expand(ll[0].coeff(b)+2*(3*k*(r-1)-2))==0
b0=solve(ll[0],b)[0]
bb=eval_field(numer(b0),(r,),(RR,))/eval_field(denom(b0),(r,),(RR,))
aa=K.one
def div_ev(expr):
 n,d=fraction(cancel(expr))
 return eval_field(n,(r,a),(RR,aa))/eval_field(d,(r,a),(RR,aa))
ll0=div_ev(l0)
tt=div_ev(t0)
ii=div_ev(i0)
print('b pivot degrees',bb.denom.degree(),flush=True)
out=[]
for fl in ll[1:]:
    ff=eval_field(fl,(r,b,a,l,i),(RR,bb,aa,ll0,ii))
    xx=ff.numer
    print('low degree',xx.degree(),len(xx),flush=True)
    out.append(xx)
from functools import reduce
com=reduce(lambda a,b:a.gcd(b),out)
print('common numerator factor',com,flush=True)
u0=[]
for pp in out:
    if com and com.degree()>0:pp=pp.exquo(com)
    u0.append(pp.as_expr())

from sympy.polys.rings import ring
guard=q*(k+2)*denom(R0)*eval_field(denom(b0),(r,),(RR,)).numer.as_expr()


from sympy.polys.euclidtools import dup_resultant
from math import factorial
B0=[Poly(f,k,q,domain=QQ).clear_denoms(convert=True)[1] for f in u0]
def arr_at_q(f):
    return [f.as_poly(k).nth(j) for j in range(f.degree(k),-1,-1)]
def coefficients(f):
    expr=f.as_expr()
    return [tuple(map(int,Poly(expr.coeff(k,j) if j else expr.subs(k,0),q).all_coeffs()))
            for j in range(f.degree(k),-1,-1)]
def eval_at(cf,x):
    z=0
    for a in cf:z=z*x+a
    return z
def resultant_by_interp(f,g):
    p,r=coefficients(f),coefficients(g)
    D=f.degree(k)*g.degree(q)+g.degree(k)*f.degree(q)
    for v0 in range(2,100):
        if all(eval_at(p[0],v)*eval_at(r[0],v)!=0 for v in range(v0,v0+D+1)):break
    else:raise RuntimeError('no consecutive degree-preserving interval')
    print('bound degree/first sample',D,v0,flush=True)
    S=[]
    for v in range(v0,v0+D+1):
        S.append(int(dup_resultant([ZZ(c) for c in (eval_at(u,v) for u in p)],
                                  [ZZ(c) for c in (eval_at(u,v) for u in r)],ZZ)))
    samples=S.copy()
    ans=Poly(0,q,domain=ZZ)
    pp=Poly(1,q,domain=ZZ)
    for d in range(D+1):
        c,r0=divmod(S[0],factorial(d))
        assert r0==0
        if c:ans+=pp.mul_ground(c)
        pp*=Poly(q-(v0+d),q,domain=ZZ)
        S=[v-u for u,v in zip(S,S[1:])]
    assert ans.degree()<=D
    a0=tuple(map(int,ans.all_coeffs()))
    assert all(eval_at(a0,v0+j)==z for j,z in enumerate(samples))
    return ans
Q0=None

for ia,ib in ((0,1),(1,2)):
    E=resultant_by_interp(B0[ia],B0[ib])
    assert not E.is_zero
    Q0=E.primitive()[1] if Q0 is None else Q0.gcd(E)
    print('exact resultant pair',ia,ib,'q gcd now',Q0.degree(),flush=True)
assert Q0.degree()==144
c0,QS=factor_list(Q0)
assert sorted((g.degree(),e) for g,e in QS)==[(1,18),(1,24),(1,24),(2,3),(2,26),(5,1),(15,1)]
assert reduce(lambda x,t:x*t[0]**t[1],QS,Poly(c0,q,domain=ZZ))==Q0
assert all(g.is_irreducible for g,e in QS)
from sympy.polys.rings import ring
for p0,e0 in QS:
    if p0.degree()==15:
        # The explicit common guarded linear factor, checked by Horner
        # in QQ[q]/p0. A tiny rank certificate gives the opposite bound.
        bbp=eval_field(denom(b0),(r,),(RR,)).numer.as_expr()
        sc=subresultants(9*k**3+18*k*k+6*k+4,bbp,k)
        ss=next(z for z in sc if degree(z,k)==1)
        QQq=p0.monic().as_expr()
        red=lambda z:rem(expand(z),QQq,q)
        L,C=red(expand(ss).coeff(k)),red(expand(ss).coeff(k,0))
        assert gcd(L,QQq)==1
        k0=red(-C*invert(L,QQq,q))
        def at(g):
            v=0
            for c in Poly(g,k).all_coeffs():v=red(v*k0+c)
            return v
        assert at(bbp)==0 and at(guard)==0 and all(at(g)==0 for g in u0)
        from sympy import isprime
        p1,qa=107,3
        assert isprime(p1)
        aa=Poly(p0.as_expr(),q,modulus=p1)
        assert aa.degree()==15 and int(aa.eval(qa))%p1==0
        Fp=[Poly(f0.as_expr().subs(q,qa),k,modulus=p1) for f0 in B0]
        assert [zz.degree() for zz in Fp]==[zz.degree(k) for zz in B0]==[14,10,14,14]
        assert reduce(lambda f,g:f.gcd(g),Fp).degree()==1
        print('q degree 15: exact guarded linear divisor; rank upper bound 1 at 107',flush=True)
        continue
    Q=QQ.alg_field_from_poly(p0.monic(),alias='alpha') if p0.degree()>1 else QQ
    R,z0=ring(k,Q)
    a0=Q.unit if p0.degree()>1 else Q.convert(-p0.nth(0)/p0.nth(1))
    def spec(g):
        G=Poly(g,k,q,domain=QQ)
        out={}
        ps=[a0**i for i in range(G.degree(q)+1)]
        for (ke,qe),coef in G.terms():
            mk=(ke,)
            out[mk]=out.get(mk,Q.zero)+Q.convert(coef)*ps[qe]
        return R.from_dict({z:v for z,v in out.items() if v})
    s0=spec(guard)
    if not s0:
        assert p0.as_expr()==q
        print('zero q is excluded by the actual guard',flush=True)
        continue
    acc=reduce(lambda a,b:a.gcd(b),[spec(u) for u in u0])
    before=acc.degree()
    assert acc
    while (gg:=acc.gcd(s0)).degree()>0:
        acc=acc.exquo(gg)
    assert acc.degree()==0
    print('q field degree',p0.degree(),'all k roots on guards or absent; initial gcd degree',before,flush=True)
print('MF25_P_UNIT_STRICT_FORWARD_GENERIC_CHART_EMPTY_654_OK')
