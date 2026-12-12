"""The joint infinity mass modulo two is supported on c=p=r=0."""
from sympy import Matrix, Poly, cancel, expand, factor, fraction, resultant, symbols
from flint import fmpq_mpoly_ctx, fmpq
from eighth_cubic import c, k, p, r, t, f, m, n, d5, d6, W, v0, z, bc, bd, M3
from eighth_block import mix

g,h,L=symbols('g h L')
B=c**2-2*c*p-2*p**2
D=3*c*n+8*B
U=expand(bc+z*bd+(c+2*p)*bd/2)


def self_rows(es):
    es={**es,d6:0,d5:0}
    V=tuple(q.subs(es) for q in v0)
    T=expand(mix(V,V))
    T=expand(T-T.coeff(z,6)*(bc+z*bd)/3)
    T=expand(T-T.coeff(z,5)*bd/2+g*U)
    assert T.coeff(z,6)==3*g and T.coeff(z,5)==0
    return [expand(q.subs(es)) for q in W]+[T.coeff(z,i) for i in range(4,-1,-1)]


S=[expand(q.subs({g:h-40,n:n-2*p,f:L+3*r})) for q in self_rows({m:1})]


def check_head():
    assert expand(2*S[3]-h*B+12*n**2)==0
    assert expand(-2*(S[4]-8*S[2])-c*h*(2*c**2+c*p-3*k+p**2)+24*c*n**2+96*k*n)==0
    assert S[2].diff(L)==c+2*p
    assert expand(S[5].diff(t)+h*(c+2*p))==0
    cut={c:0,p:0,n:0}
    assert expand(S[0].subs(cut)-r**2*(3*L+8*r))==0
    assert S[5].subs(cut)==-2*L**2
    assert cancel(S[2].subs({p:1,c:-2,k:10*n/(48-6*n)})-20*(n-4)**2/(n-8))==0
    print("Head conic, mixed elimination, exceptional denominator c=-2 and c=p=0 checked.")


# Arithmetic over Q[c,n,r] for p=1.
ctx=fmpq_mpoly_ctx.get(('c','n','r'))
C,N,R=ctx.gens()


def pol(e):
    return ctx.from_dict({mm:fmpq(int(co.p),int(co.q)) for mm,co in Poly(e,c,n,r,domain='QQ').terms()})


def substitute(eq,subs):
    """Evaluate and clear exactly the listed denominators to the individual degrees."""
    vs=list(subs)
    x0=Poly(eq,*vs)
    powers=x0.degree_list()
    total=ctx.constant(0)
    for mon,co in x0.terms():
        term=pol(co)
        for j0,v in enumerate(vs):
            u0,q0=subs[v]
            term*=u0**mon[j0]*q0**(int(powers[j0])-mon[j0])
        total+=term
    return total


def regular():
    den=pol(D.subs(p,1))
    H=(12*N**2,pol(B.subs(p,1)))
    K=(5*C*(C+1)*N,den)
    eq=[e.subs(p,1) for e in S]
    L0=(-substitute(eq[2].subs(L,0),{k:K}),(C+2)*den)
    T=(substitute(eq[5].subs(t,0),{h:H,k:K,L:L0}),12*N**2*den*L0[1]**2*(C+2))
    subs={h:H,k:K,L:L0,t:T}
    assert all(not substitute(eq[i],subs) for i in (2,3,4,5))
    xx=[substitute(eq[i],subs) for i in (1,0,6)]
    assert [e.degrees()[2] for e in xx]==[2,3,2]
    assert not xx[0].derivative(2).derivative(2).is_zero()
    assert xx[0].derivative(2).derivative(2)==6*N*L0[1]*T[1]
    u0,v0=[xx[0].resultant(q,2) for q in xx[1:]]
    assert [e.degrees() for e in (u0,v0)]==[(81,35,0),(76,34,0)]
    quotient,rr=divmod(u0.gcd(v0),N**4*(C+2)**8*den**11)
    assert not rr and quotient and quotient.is_constant()
    print("Resultant gcd up to a scalar: n^4 (c+2)^8 D^11. Only finitely many allowed pairs.")


def small_charts():
    # p=0,c=1. The h and L substitutions have no n-dependent poles.
    E=[q.subs({p:0,c:1,k:0,h:12*n**2,L:-8-5*n}) for q in S]
    T=cancel(E[5].subs(t,0)/(12*n**2))
    assert all(cancel(E[j].subs(t,T))==0 for j in (2,3,4,5))
    pair=[fraction(cancel(E[j].subs(t,T))) for j in (1,0)]
    assert all(set(d.free_symbols)<={n} and d.subs(n,1) for _,d in pair)
    assert Poly(resultant(pair[0][0],pair[1][0],r),n).degree()==13

    # m=0, n=1. Normalize p to 1 except on a constant direction.
    E=self_rows({m:0,n:1})
    assert expand(2*E[3]-g*B+12)==0
    assert expand(2*E[4]+c*(g*(2*c**2+c*p-3*k+p**2)-24))==0
    sub={g:12/(c**2-2*c-2),k:5*(c+1)/3,f:-(5*c**2-3*c-6)/(c+2)}
    E=[q.subs(p,1) for q in E]
    sub[t]=cancel(E[5].subs(sub).subs(t,0)/((c+2)*sub[g]))
    assert all(cancel(E[j].subs(sub))==0 for j in (2,3,4,5))
    pair=[fraction(cancel(E[j].subs(sub))) for j in (0,1)]
    assert all(set(d.free_symbols)<={c} and d.subs(c,1) for _,d in pair)
    assert Poly(resultant(pair[0][0],pair[1][0],r),c).degree()==26

    # Only the f slot remains.
    E=self_rows({m:0,n:0,f:1})
    assert E[2]==c+2*p and expand(2*E[3]-g*B)==0
    assert E[5].subs({c:0,p:0})==-2
    print("Two univariate resultants have degrees 13 and 26. The f-only direction is impossible.")


def rank_six():
    es={p:0,r:0,t:0,c:1}
    assert M3[:,:3].subs(es)==Matrix([[0,0,0],[0,0,0],[1,5-3*k,8]])
    V=tuple(q.subs({**es,d6:0,d5:0,f:(3*k-5)*n-8*m}).expand() for q in v0)
    N0,M0=[tuple(v.coeff(i) for v in V) for i in (n,m)]
    A0=[mix(N0,N0),mix(N0,M0),mix(M0,M0),bc+z*bd,bd]
    data=Matrix([[expand(q.subs(es)).coeff(z,i) for q in A0] for i in range(7)])
    assert (data[2,:]-Matrix([[-2*(3*k-5)**2,16*(3*k-5),-128,0,0]])).applyfunc(expand).is_zero_matrix
    V1=data[:,:3]*Matrix([64,16*(3*k-5),(3*k-5)**2])
    assert factor(Matrix.hstack(V1,data[:,3:])[3:6,:].det())==384*k*(3*k-2)
    print("At D=z^3 and c=1, the z^2 row is -2*f1*f2.")


if __name__=="__main__":
    check_head()
    regular()
    small_charts()
    rank_six()
