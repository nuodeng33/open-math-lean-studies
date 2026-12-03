"""The common normalized sextic shapes forced by the zero-tenth slice in residue two."""
from flint import nmod_mpoly_ctx


def remainder(f,g):
    h=f[:]
    for i in reversed(range(len(f)-len(g)+1)):
        for j in range(len(g)-1):
            h[i+j]-=h[i+len(g)-1]*g[j]
    return h[:len(g)-1]


def main():
    ring=nmod_mpoly_ctx.get(("a","b","c","v","t","r"),2)
    a,b,c,v,t,r=ring.gens()
    zero,one=ring.constant(0),ring.constant(1)
    source=[zero]*16+[one]
    sextic=[t,v,c,b,a,zero,one]
    K=remainder(source,sextic)
    H=a**4+b*v+c**2
    assert K[5]==b*H and K[3]==(a*b+v)*H
    # After translating the unique possible critical point to zero.
    D=[t,zero,a*a,b,a,zero,one]
    A=remainder(source,D)
    assert A[1]==b**3*t
    assert A[2]==a*b*b*(a**3+t)
    assert A[4]==a**6+b**4+b*b*t+t*t
    assert A[0]==a*a*t*(b*b+t)
    sextic[5]=one
    q=remainder(source,sextic)
    assert q[5].subs({1:1})==(a+c+v+1)**2
    xx=list(ring.gens());xx[3]=(b+1)*r+a+b+c
    D=[g.compose(*xx) for g in sextic]
    rem=remainder(D,[r,one,one])
    assert not rem[1]
    assert q[3].compose(*xx)+(a+r)*q[5].compose(*xx)==(b+1)**2*rem[0]
    print("Both leading sextic charts: true remainder factorizations and the translated additive coefficients.")


if __name__=="__main__":
    main()
