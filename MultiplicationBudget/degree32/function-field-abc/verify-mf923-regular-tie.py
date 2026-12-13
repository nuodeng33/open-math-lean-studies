"""§923. MF-25, original AK tie. Exact, characteristic zero.
Fast replay: python3 verify-mf923-regular-tie.py [path/to/function-field-abc]
--full: additionally recompute the §919 seven-row recovery from original
monic low remainder and high equations, not the stored §856 coefficient log.
"""
from hashlib import sha256
from pathlib import Path
import sys
from sympy import (symbols, sympify, Poly, QQ, cancel, expand, factor,
                   gcd, groebner, resultant, primefactors, isprime)

BASE = "7cfae041d9af4871f644e9f0d3865952ed68d4cc"
DIGEST = {
 "mf856-AKsmall-late-tR-four-row/run.log": "4306ca8826e682ae221dc8046658b3db4711cd68aea6db3ab3942c56837789ef",
 "outer-beta3-exact-high-weights.py": "26d9285816ed6abd90a0578f9f4c6f61a34f0dae2e8d698f29e0c0098ccb3a48",
 "mf698-q-falls-generic/high.py": "f95dfd2195019c3f831907ed2376b7fb3c12d7a18ac955cec342bd2ea69401b1",
 "mf910-AK-second-late-axis/generate.py": "862996b3572bf25b8552463dc31a4846fd0f737564f7513f33740ae1628094ec",
 "mf890-AK-actual-moving-angle-strip/scout.py": "0c4048fe684c83a80a515bc8a9a185a3696ac2d9d81c22261f930606c131bec3",
 "verify-mf919-angle-curve.py": "7cbbfd7503b7e8a4d8271461331100f86612e3a1df9b75136dfcf3437f98753b",
}
A,K,D,L,P,t,R,U,B = symbols("A KK11 DD LL PP t RR U B")
s = 3*A + L + 6*P

def read(scope, name):
    src = (scope / name).read_bytes()
    assert sha256(src).hexdigest() == DIGEST[name], name
    return src.decode()

def leading(scope):
    ctx = {str(x):x for x in (A,K,D,L,P,t,R,U,B)}
    e = {}
    for ln in read(scope, next(iter(DIGEST))).splitlines():
        if not ln.startswith("MF856_T_R_LATE_WEIGHTED "):
            continue
        _,n,j,v = ln.split(" ",3)
        if not ((n=="19" and j=="2") or (n in ("15","17","18","L3","L5","L6") and j=="3")):
            continue
        assert n not in e
        # After this substitution D, K denote D/U, K/U respectively.
        row = sympify(v,locals=ctx).subs({D:D*U,K:K*U},simultaneous=True)
        scale = (U if n not in ("18","L6") else 1)*(B if n.startswith("L") else 1)
        e[n] = cancel(row/scale)
        assert not (e[n].free_symbols & {B,U})
    assert len(e)==7
    sol = {}
    for n,x,c in (("19",K,-2*s),("18",t,s),("L6",R,-2*s)):
        assert expand(e[n].diff(x)-c)==0
        sol[x] = -e[n].subs(x,0)/c
    E = {n:cancel(v.subs(sol,simultaneous=True)) for n,v in e.items()}
    assert all(E[n]==0 for n in ("19","18","L6"))
    assert cancel(E["L5"]-E["17"])==cancel(E["L3"]-E["15"]+E["17"])==0
    assert all(x.subs({L:0,P:0,A:1})==0 for x in sol.values())
    T = cancel(s**2*(E["15"]+4*E["17"]))
    H = cancel(2*s**2*E["17"])
    for z in T,H:
        assert Poly(z,D).degree()==1 and Poly(z,A,L,P).homogeneous_order()==5
    return T,H

def irreducible(z,x,n,q):
    # Rabin criterion over F_q with explicit degree and modular powering.
    assert isprime(q)
    r = Poly(z,x,modulus=q)
    assert r.degree()==n
    X = Poly(x,x,modulus=q)
    h = X
    tests = {n//d for d in primefactors(n)}
    for i in range(1,n+1):
        a,b,k = h,X.one,q
        while k:
            if k%2: b = (a*b).rem(r)
            a = (a*a).rem(r)
            k //= 2
        h = b
        if i in tests: assert gcd(r,h-X).degree()==0
    assert h==X
    print("PASS irreducible degree",n,"mod",q,flush=True)

def check(T,H):
    f = 48*P**3-24*A*P**2+10*A**2*P-3*A**3
    q = 16*P**2-4*A*P-A**2
    assert expand(T.subs(L,0)+45*P**2*(8*D-3)*f)==0
    assert expand(H.subs(L,0)+90*P**3*(8*D-3)*q)==0
    assert gcd(f.subs(A,1),q.subs(A,1))==1
    G = cancel(resultant(T,H,D)/(2*L*s))
    assert Poly(G,A,L,P).homogeneous_order()==8
    assert G.subs({A:0,P:0,L:1})==2469
    irreducible(G.subs({A:0,P:1}),L,8,11)
    irreducible(cancel(G.subs({A:1,P:0})/(3*L)),L,7,43)
    g = 256*P**3+606*P**2+324*P+45
    f,q = f.subs(A,1),q.subs(A,1)
    for name,z,r,divisor,prime in (
            ("T",T,f,-51597803520*P**2*f*g**2,43),
            ("H",H,q,6635520*P**3*q*g**2,307)):
        z = z.subs(A,1)
        x,y = z.diff(D),z.subs(D,0)
        Rz = Poly(resultant(x,y,L),P,domain=QQ)
        rem = Rz.exquo(Poly(divisor,P,domain=QQ))
        assert rem.as_expr().is_polynomial(P)
        assert all(c.is_Integer for c in rem.all_coeffs())
        irreducible(rem.as_expr(),P,14,prime)
        assert Poly(gcd(x.subs(P,0),y.subs(P,0)),L).monic().as_expr()==L
        for cond,target in ((r,L),(g,s.subs(A,1))):
            basis = groebner([x,y,cond],L,P,order="lex",domain=QQ)
            assert basis.reduce(target)[1]==0
        print("PASS",name,"singular fibers: p=0 or own exceptional factor => l=0; g => s=0")
    # Independent compact certificate for the formerly unresolved odd cubic.
    a1 = T.subs(A,1).diff(D)
    a0 = T.subs({A:1,D:0})
    J = groebner([a1,a0,f,H.subs(A,1)],D,L,P,order="lex",domain=QQ)
    assert J.reduce(8*D-3)[1]==0
    assert gcd(720*P**2-530*P+105,f)==1
    assert Poly(H.subs({A:1,L:0})-(720*P**2-530*P+105)*(D-QQ(3,8)),P).rem(Poly(f,P)).is_zero
    print("PASS exact cubic contradiction; T and H slopes are units on odd-residue regular tie")

def full(scope,T,H):
    # Reuse the original §919 generator and add equalities in its own coordinates.
    for name in DIGEST: read(scope,name)
    src = read(scope,"verify-mf919-angle-curve.py")
    needle = "print('Closed angular polynomial',G)"
    assert src.count(needle)==1
    extra = """
from sympy import sympify
ctx={'LL':l0,'PP':p0,'DD':D/U}
s0=l0+6*p0+3
assert cancel(ma.det()+320*B**4*(8*D-3*U)*s0**2)==0
assert cancel(pivot.diff(k0)+2*s0)==0
assert cancel(s0**2*T/U-sympify(%r,locals=ctx))==0
assert cancel(2*s0**2*H0/U-sympify(%r,locals=ctx))==0
assert cancel(at(n0[8])-B*T)==0
L5=Poly(lo[5].subs(frozen,simultaneous=True).subs(sub,simultaneous=True),a).nth(3)
assert cancel(at(L5)-B*H0)==0
print('PASS independent untruncated §919 reconstruction including H17, C, L5 and pivots')
""" % (str(T.subs(A,1)),str(H.subs(A,1)))
    ns = {"__name__":"checked_mf919"}
    exec(compile(src.replace(needle,extra),"checked_mf919","exec"),ns)
    ns["main"](scope)

if __name__=="__main__":
    if not __debug__: raise RuntimeError("assertions required")
    args = [a for a in sys.argv[1:] if a!="--full"]
    scope = Path(args[0]).resolve() if args else Path(__file__).resolve().parent
    T,H = leading(scope)
    check(T,H)
    if "--full" in sys.argv: full(scope,T,H)
