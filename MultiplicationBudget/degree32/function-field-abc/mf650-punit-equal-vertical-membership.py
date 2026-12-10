from pathlib import Path
from sympy import *
from sympy.polys.fields import field
from itertools import permutations
from functools import reduce
f=Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
__file__=str(f)
s=f.read_text();exec(s[:s.index('for key,reg in regs:\n    for label')])
R=3*r**3-6*r**2+9*r-4
assert Poly(R,r).is_irreducible
rho=CRootOf(R,r,0)
D=QQ.algebraic_field(rho)
K,z=field(k,D)
rh=K.from_expr(rho)
S={p:1,h:1}
Y=(a,l,i,v)
H=[sum(c*q**j*t**u for (m,(j,u)),c in tables['eq'].items() if m==n) for n in (17,18,23,19,15)]
def ev(F,syms,vals):
    total=K.zero
    for pw,c in Poly(expand(F),*syms).terms():
        x=K(c)
        for y,j in zip(vals,pw):
            if j:x *= y**j
        total+=x
    return total
F=[expand(z0.subs(S,simultaneous=True)) for z0 in lo_eq]
bb=tuple(ev(f0,(b,k,r),(K.zero,z,rh)) for f0 in F[:2])
bp=tuple(ev(f0,(b,k,r),(K.one,z,rh))-b0 for f0,b0 in zip(F[:2],bb))
assert bb[0]*bp[1]==bb[1]*bp[0]
assert all(Poly(f0,b).degree()==1 for f0 in F[:2])
assert bp[1].numer.gcd(bb[1].numer).gcd(bp[0].numer).gcd(bb[0].numer).degree()==0
print('b charts jointly exhaustive',flush=True)
for ix in (0,1):
    B=-bb[ix]/bp[ix]
    print('b chart',ix,flush=True)
    M,C=linear_eq_to_matrix(F[2:],Y)
    M=[[ev(m,(b,k,r),(B,z,rh)) for m in row] for row in M.tolist()]
    C=[ev(m,(b,k,r),(B,z,rh)) for m in C]
    def det(G):
        out=K.zero
        for ps in permutations(range(4)):
            term=K.one
            for j in range(4):term*=G[j][ps[j]]
            out+= (-1)**sum(ps[j]>ps[l] for j in range(4) for l in range(j+1,4))*term
        return out
    dd=det(M)
    ns=[det([[C[i] if j==ix0 else M[i][j] for j in range(4)] for i in range(4)]) for ix0 in range(4)]
    assert dd and reduce(lambda a,b:a.gcd(b),[dd.numer]+[u.numer for u in ns]).degree()==0
    assert all(not (sum((z0*n for z0,n in zip(row,ns)),K.zero)-dd*w0).numer for row,w0 in zip(M,C))
    print('Cramer consistency excludes singularity',flush=True)
    y=tuple(u/dd for u in ns)
    HH=[expand(ha.subs(S,simultaneous=True)) for ha in H]
    def evh(ii,qv,tv):return ev(HH[ii],(b,k,r,*Y,q,t),(B,z,rh,*y,qv,tv))
    def linear(ii,make):
        c=evh(ii,*make(K.zero))
        sl=evh(ii,*make(K.one))-c
        assert sl and c.numer.gcd(sl.numer).degree()==0
        print('high23 pivot singularity excluded',flush=True)
        return -c/sl
    assert Poly(HH[2],q,t).degree(q)==1 and Poly(HH[2],q,t).degree(t)==0
    qv=linear(2,lambda w:(w,K.zero))

    P=K.ring
    def box(F,syms,vals):
        P0=Poly(F,*syms,t)
        powers=[P0.degree(j) for j in syms]
        ops=[[w.numer**u*w.denom**(d-u) for u in range(d+1)] for d,w in zip(powers,vals)]
        ret=[P.zero,P.zero]
        for ps,c in P0.terms():
            v0=P(P.domain.convert(c))
            for u,ls in zip(ps[:-1],ops):
                v0*=ls[u]
            ret[ps[-1]]+=v0
        return ret
    polys=[box(HH[j],(b,k,r,*Y,q),(B,z,rh,*y,qv)) for j in (0,1,3,4)]
    assert not polys[2][1]
    aa=polys[2][0]
    assert aa
    print("high19 raw numerator degree",aa.degree(),flush=True)
    print("high19 after discarding denominators",flush=True)
    for factor in (B.denom,dd.numer,qv.denom,*[a.denom for a in y]):
        if not factor:continue
        while (g:=aa.gcd(factor)).degree()>0:
            aa=aa.exquo(g)
    print("high19 guarded numerator degree",aa.degree(),flush=True)
    for j in (1,3):
        c,l=polys[j]
        rem=(polys[0][0]*l-polys[0][1]*c).rem([aa]) if aa.degree()>0 else P.zero
        aa=aa.gcd(rem)
        print("remaining gcd degree after eliminating t against H",j,aa.degree(),flush=True)
    assert aa.degree()==0
print('MF25_EQUAL_P_UNIT_VERTICAL_CUBIC_BOTH_CHARTS_EMPTY_650_OK')
