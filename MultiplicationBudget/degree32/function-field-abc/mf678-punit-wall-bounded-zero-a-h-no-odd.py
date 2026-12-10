#!/usr/bin/env python3
"""Exact parity exclusion of bounded wall h=0 or a=0 using the true H23 constant."""
from flint import fmpz_mpoly_ctx
from pathlib import Path
from sympy import *
from itertools import combinations
from functools import reduce
f=Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
__file__=str(f);s=f.read_text();exec(s[:s.index('for key,reg in regs:\n    for label')])
OJ=P(h*x**9+k*x**5+J*x);QoJ,ZoJ=(-OJ*Q0).div(D)
Zmix=(-OJ*Qe-E*QoJ-V*Q0).rem(D)
T0={p:1,J:1}
L=[Ze.nth(6)+2*a*Z0.nth(8)]+[Zmix.nth(n)-(10*a*h*Z0.nth(8) if n==3 else 0) for n in (11,7,3)]
F=[expand(z.subs(T0,simultaneous=True)) for z in L]
V0={d[j]:c for j,c in {2:(a,0,1),3:(h,1,1),4:(p,0,0),6:(l,0,1),7:(k,1,1),8:(r,0,0),9:(v,1,2),10:(i,0,1),11:(J,1,1),12:(b,0,0)}.items()}
V0.update({Y[j]:(symbols('Y'+str(j)),j,0) for j in range(2,13)})
def lead(n,m):
 G=Poly(H[n].subs(d[5],D7exact),q,t);ans=0
 if n in (19,23):assert set(G.monoms())=={(1,0),(0,0)}
 for (i0,j0),cc in G.terms():
    S0=0
    for ex,co in Poly(cc,*V0).terms():
        x0,x1=[sum(w[ii+1]*l0 for w,l0 in zip(V0.values(),ex)) for ii in range(2)]
        Z=[x0-m[0],x0-m[0]+2*(x1-m[1])]
        assert min(Z)>=0
        if not any(Z):
            for w,l0 in zip(V0.values(),ex):co*=w[0]**l0
            S0+=co
    ans+=S0*q**i0*t**j0
 return expand(ans.subs(T0,simultaneous=True))
W=[lead(n,j) for n,j in [(17,(1,1)),(18,(0,1)),(23,(1,2)),(19,(1,2)),(15,(1,2))]]



assert expand(W[2].coeff(q)+80*a*h)==0
R5=expand((ZoJ.nth(5)+2*h*Z0.nth(8)).subs(T0,simultaneous=True))

from itertools import permutations

def h_zero():
    KH=R5.subs(h,0).expand()
    AA,CC=KH.coeff(k),KH.subs(k,0)
    print('wall q-pole h=0 k pivot bidegrees',Poly(AA,r,b).degree_list(),Poly(CC,r,b).degree_list(),flush=True)
    O0=F+[W[2].subs(q,0)]
    Z=[cancel(z.subs(h,0).subs(k,-CC/AA)) for z in O0]
    M,C=linear_eq_to_matrix(Z,(a,l,i,v))
    assert not any(C)

    from flint import fmpz_mpoly_ctx
    FF=fmpz_mpoly_ctx.get(('r','b'))
    def po(z):return Poly(cancel(z).as_numer_denom()[0],r,b,domain=QQ)
    def cv(f):
     P0=f.clear_denoms(convert=True)[1]
     return FF.from_dict({ms:int(c) for ms,c in P0.terms()})
    def rp(a0,b0):
     z=cv(a0).resultant(cv(b0),'b')
     assert all(j==0 for _,j in z.to_dict())
     return Poly.from_dict({(i,):int(c) for (i,j),c in z.to_dict().items()},r,domain=ZZ)
    def sat(z,D):
     while (dg:=z.gcd(D)).total_degree()>0:z=z.exquo(dg)
     return z
    Y0=po(AA)
    Z0=[sat(pol,Y0) for js in combinations(range(5),4) if not (pol:=po(M[list(js),:].det())).is_zero]
    R1=rp(po(AA),po(CC))
    print('wall q-pole h=0 k pivot singular r factors',[(g.degree(),m) for g,m in factor_list(R1)[1]],flush=True)
    R0=None
    for x0,y0 in combinations(Z0,2):
     r0=rp(x0,y0)
     if r0.is_zero:continue
     R0=r0 if R0 is None else R0.gcd(r0)
     print('wall q-pole h=0 regular r factors from true low',[(g.degree(),m) for g,m in factor_list(R0)[1]],flush=True)
    from functools import reduce
    L0=next(z for z,m in factor_list(R1)[1] if z.degree()==1)
    rho=-L0.nth(0)/L0.nth(1)
    assert rho==Rational(1,3)
    assert sorted(z.degree() for z,m in factor_list(R0)[1])==[1,2,28]
    assert sorted(z.degree() for z,m in factor_list(R1)[1])==[1,2]
    assert all(z.monic()==L0.monic() for G0 in (R0,R1) for z,m in factor_list(G0)[1] if z.degree()%2)
    print('wall h=0 odd r value',rho,'same?',all(z.monic()==L0.monic() for G0 in (R0,R1) for z,m in factor_list(G0)[1] if z.degree()%2),flush=True)
    def spec(F0):
     if isinstance(F0,Poly):F0=F0.as_expr()
     return Poly(F0.subs(r,rho),b,domain=QQ)
    GG=reduce(lambda A,B:A.gcd(B),map(spec,Z0))
    GS=spec(AA).gcd(spec(CC))
    print('wall h=0 regular b gcd',GG.as_expr(),flush=True)
    print('wall h=0 singular b gcd',GS.as_expr(),flush=True)
    D=spec(AA)
    assert not D.is_zero and GS.monic().as_expr()==b-Rational(1,6)
    if not D.is_zero:
     while (dg:=GG.gcd(D)).degree()>0:GG=GG.exquo(dg)
     print('wall h=0 regular b gcd after guard',GG.as_expr(),flush=True)
    for f0,m0 in factor_list(GS)[1]:
     if f0.degree()!=1:continue
     beta=-f0.nth(0)/f0.nth(1)
     x=[expand(z.subs({h:0,r:rho,b:beta},simultaneous=True)) for z in O0]
     M1,C1=linear_eq_to_matrix(x,(a,l,i,v))
     assert not any(C1)
     Gs=reduce(lambda A,B:A.gcd(B),[Poly(M1[list(rows),:].det(),k,domain=QQ) for rows in combinations(range(5),4)])
     assert Gs.degree()==0
     print('wall h=0 singular low-slope k gcd at beta',beta,Gs.as_expr(),flush=True)

    assert GG.monic().as_expr()==b-Rational(1,3)
    S0={h:0,r:rho,b:Rational(1,3)}
    k0=solve(R5.subs(S0),k)[0]
    assert k0==1
    S0[k]=k0
    M0,C0=linear_eq_to_matrix([expand(z.subs(S0,simultaneous=True)) for z in O0],(a,l,i,v))
    assert not any(C0)
    assert M0.nullspace()==[Matrix([0,1,1,0])]
    S0.update({a:0,i:l,v:0})
    assert expand(W[3].subs(S0,simultaneous=True))==-6*l
    print('sole odd q-slope-zero centre has bounded-q H19 constant -6*l, l nonzero',flush=True)
    T1={**T0,**S0,l:1,i:1}
    assert [expand(z.subs(T1,simultaneous=True)) for z in (ZoJ.nth(9),Ze.nth(10))]==[Rational(-2,3)]*2


def a_zero():
    M,C=linear_eq_to_matrix([expand(z.subs(a,0)) for z in F+[W[2].subs(q,0)]],(l,i,v))
    assert not any(C)
    assert not M[0,2] and all(not z.has(h,k) for z in M[0,:])
    assert all(not z.has(h,k) for z in M[:,2])
    FF=fmpz_mpoly_ctx.get(('r','b','h','k'))
    def pol(expr):return Poly(expr,r,b,h,k,domain=QQ)
    def cv(f):
     f=Poly(f,r,b,h,k,domain=ZZ)
     return FF.from_dict({m:int(c) for m,c in f.terms()})
    def det(A0):
     dim=A0.rows; ans=FF.constant(0)
     E=[[cv(A0[i,j]) for j in range(dim)] for i in range(dim)]
     for P in permutations(range(dim)):
      z=FF.constant((-1)**sum(P[i]>P[j] for i in range(dim) for j in range(i+1,dim)))
      for i in range(dim):z*=E[i][P[i]]
      ans+=z
     return Poly.from_dict(ans.to_dict(),r,b,h,k,domain=QQ).as_expr()
    Ls=[R5]+[det(M[list(rows),:]) for rows in [(0,j,i) for j,i in combinations(range(1,5),2)]]
    assert all(max(sum(m) for m,c in Poly(z,h,k).terms())<=1 for z in Ls)
    U,C0=linear_eq_to_matrix(Ls,(h,k))
    print('wall q-pole a=0: low5 and three rank minors linear in (h,k), exact r,b degrees',[[Poly(z,r,b).total_degree() for z in [*U[j,:],C0[j]]] for j in range(U.rows)],flush=True)
    # All four augmented 3x3 minors are necessary, regardless of any h/k pivot.
    G3=[Poly(det(U.row_join(C0)[list(rows),:]),r,b,domain=QQ) for rows in combinations(range(U.rows),3)]
    G3=list(dict.fromkeys(f.monic() for f in G3 if not f.is_zero))
    Gg=G3[0]
    for f0 in G3[1:]:Gg=Gg.gcd(f0)
    assert Gg.total_degree()==0
    print('wall a=0 augmented-minor gcd factors',[(p.degree_list(),m) for p,m in factor_list(Gg)[1]],flush=True)
    G4=[f0.exquo(Gg) for f0 in G3]
    S= fmpz_mpoly_ctx.get(('r','b'))
    def p2(z):
     zz=z.clear_denoms(convert=True)[1]
     return S.from_dict({u:int(c) for u,c in zz.terms()})
    def rp(a,b0):
     z=p2(a).resultant(p2(b0),'b')
     assert all(j==0 for _,j in z.to_dict())
     return Poly.from_dict({(i,):int(c) for (i,j),c in z.to_dict().items()},r,domain=ZZ)
    g=None
    for pa,pb in combinations(G4,2):
     if g is not None and g.degree()==0:break
     rr=rp(pa,pb)
     if rr.is_zero:continue
     g=rr if g is None else g.gcd(rr)
     print('wall a=0 r-factor degrees off common gcd',[(z.degree(),j) for z,j in factor_list(g)[1]],flush=True)
    from functools import reduce
    L0=next(z for z,m in factor_list(g)[1] if z.degree()==1)
    rho=-L0.nth(0)/L0.nth(1)
    assert rho==Rational(1,3) and sorted(z.degree() for z,e0 in factor_list(g)[1])==[1,2,28]
    G0=reduce(lambda A,B:A.gcd(B),[Poly(f.as_expr().subs(r,rho),b,domain=QQ) for f in G3])
    assert G0.monic().as_expr()==expand((b-Rational(1,3))*(b-Rational(1,6))**2)
    print('wall a=0 exact b candidates at r=1/3',G0.as_expr(),[(z.as_expr(),e0) for z,e0 in factor_list(G0)[1]],flush=True)
    for B0,e0 in factor_list(G0)[1]:
     if B0.degree()!=1:continue
     beta=-B0.nth(0)/B0.nth(1)
     S0={r:rho,b:beta}
     X=[expand(z.subs(S0,simultaneous=True)) for z in Ls]
     values=list(linsolve(X,(h,k)))
     assert values==([(0,1)] if beta==Rational(1,3) else [(0,k)])
     print('wall a=0 r,b',rho,beta,'exact h/k laws:',values,flush=True)


h_zero()
a_zero()
print("MF25_TIED_D11_P_UNIT_WALL_BOUNDED_ZERO_A_H_NO_ODD_678_OK",flush=True)
