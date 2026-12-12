"""Finite rational tests for FORCED-REVERSAL-BUDGET and ADDITIVE-REVERSAL-CHARGE.

The update uses prescribed residuals in their algebraic range. These are
not logistic orbits and do not verify the infinite-time compactness step.
"""
from fractions import Fraction as Q
from random import Random

from verify_o8_quiet_stretches import grid, advance, dot, norm2


def local_constants():
    for L in range(4, 65):
        B = 2*L + 1
        assert Q(1, 256*B*B) + (Q(9,128*B) + Q(81*(B-1),128))/(8*B) < Q(1,8)
        for H in (4, 134):
            for K in (1, 10**6):
                lam = 4*K*K*B*B*(1+Q(H,2))**2
                eta = min(1/(4*K*lam), Q(1, K*H**2*B**2))
                assert K*lam*eta/2 <= Q(1,8)
                assert (2*K*K*B**4*(1+Q(H,2))**2/lam
                        + K*H*H*B**4*eta/2 <= B*B)
        # Test both endpoint overshoot bounds with rational square roots.
        for s in (Q(1,5), Q(1,16), Q(1,1000)):
            assert s*s*(1+(2+s)**2) < 10*s*s
            assert 2*(2+s) < 5 and s < Q(1,4)
    print("Penalty, excursion and band constants: L=4..64")


def step(a, u, x, beta, eta):
    z = [max(0,dot(u,p)) for p in x]
    b = [r*(1 if p[2] > p[1] else -1) if t else 0
         for p,t,r in zip(x,z,beta,strict=True)]
    R = sum(map(abs,b))
    h = tuple(sum(r*p[j] for p,r in zip(x,b,strict=True)) for j in range(3))
    g = dot(h,u)
    ap = a + eta*g
    up = advance(u,eta*a,h)
    assert norm2(up)-ap**2 == norm2(u)-a*a + eta**2*(a*a*norm2(h)-g*g)
    return R, [a*t for t in z], [ap*max(0,dot(up,p)) for p in x], up


def check_partners():
    rng = Random(406183)
    for L in (4,5,6,11):
        B = 2*L+1
        eta = Q(1,512*B**3)
        for swap in (False,True):
            x = grid(L,swap)
            for trial in range(24):
                beta = [Q(rng.randrange(1,15),15*L**2) for p in x]
                total = [0]*len(x)
                future = [0]*len(x)
                growth = charge = 0
                for j in range(1+trial%4):
                    sign = (-1)**(j+trial)
                    t = Q(rng.randrange(1,61),7)
                    a = sign*t*Q(rng.randrange(1,3*B+1),2)
                    u1 = Q(rng.randrange(-20,21),20)*t
                    u = Q(rng.randrange(-20,21),20)*t,u1,u1+sign*t
                    R, out, new, up = step(a,u,x,beta,eta)
                    Y = norm2(u)+a*a
                    tp = sign*(up[2]-up[1])
                    assert eta*t*t*R <= tp*tp-t*t <= t*t
                    assert Y <= 4*B*B*t*t
                    charge += Y*R
                    growth += tp*tp-t*t
                    total = advance(total,1,out)
                    future = advance(future,1,new)
                movement = max(map(abs,advance(future,-1,total)))
                mass = dot(beta,list(map(abs,total)))
                assert movement <= 3*B*B*eta*charge
                assert mass <= B*charge/2
                assert eta*charge <= 4*B*B*growth
    print("Simultaneous partner updates and additive charges: 192 configurations")


def shifted_gates():
    count = 0
    for M in (Q(5),Q(123),Q(12345)):
        for ratio in (Q(1,2),Q(1),Q(5)):
            A = M*ratio
            rho, delta = Q(1,25), Q(1,400)
            for c in (-100,-1,0,1,100):
                base = M*M*c
                shift = 4*abs(base)/M
                for offset in (base-delta*M*M,base,base+delta*M*M):
                    z = shift + rho*M
                    assert A*z-abs(offset) >= abs(base)+(rho/2-delta)*M*M
                    assert A*shift <= 20*(abs(offset)+delta*M*M)
                    assert shift <= 4*abs(offset)/M + 4*delta*M
                    count += 1
    print("Gate threshold, perturbation and residual-cost bounds:",count)


def perturbations():
    # Rational odds multiplier s = exp(y b). For 1/8 <= s <= 8 use
    # |s-1| as a proxy for |b| in this finite sigmoid-ratio check.
    for odds in (Q(1,10**8), Q(1,10), Q(1), Q(53), Q(10**9)):
        for s in (Q(1,8), Q(1,3), Q(1), Q(5,4), Q(8)):
            old = 1/(1+odds)
            new = 1/(1+s*odds)
            assert abs(old-new) <= new*abs(s-1)
    count = 0
    for g in map(Q, (-100, -2, 0, 1, 5)):
        for E in (Q(0), Q(1,37), Q(2)):
            for ar in (Q(1,89),Q(1),Q(201)):
                for B in (9,13,51):
                    # At the stated lambda the mixed coefficient equals B/4.
                    assert (B*ar*(abs(g)+E)/4
                            <= g*g/16 + B*B*ar**2/2 + E**2/16)
                    count += 1
    print("Perturbation checks: 25 sigmoid ratios and", count, "mixed costs")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    local_constants()
    check_partners()
    shifted_gates()
    perturbations()
