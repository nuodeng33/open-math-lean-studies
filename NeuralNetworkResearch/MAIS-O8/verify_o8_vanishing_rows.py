"""Finite rational checks for the activation cap and the single-row estimate.

No test of nullity or infinite-time convergence. Residual perturbations are
prescribed rational values satisfying upper bounds, not a logistic orbit.
"""
from fractions import Fraction as Q
from random import Random
from verify_o8_quiet_stretches import dot, grid, norm2


def displacement_constants():
    for L in range(4, 65):
        B = 2*L+1
        # D <= 4 R + 4 B^2 D0 + 2 eta B^2 M. Bound the geometric sum.
        factor = 4*B**2
        K = factor*(factor**(L*L+1)-1)//(factor-1)
        assert K >= 4 and K >= 2*B**2
        # H/R = 4K+4. Test the maximum of K*(R/M+eta)/(H/R).
        assert K*(1+Q(1,4*K+4))/(4*K+4) < Q(1,2)
    print("Activation-only excursion bounds for L=4..64")


def residual_tests():
    rng = Random(184032)
    tested = 0
    for length in (4,5,6,11):
        X = grid(length,False)
        B = 2*length+1
        for face in ((0,0,0),(1,0,-1),(0,-1,0),(-length,1,0)):
            assert all(dot(face,x) <= 0 for x in X)
            tied = [x for x in X if dot(face,x)==0]
            assert tied
            for _ in range(32):
                v = tuple(Q(rng.randrange(-15,16),1024*length) for _ in range(3))
                a = Q(rng.randrange(-10,11),512)
                s2 = norm2(v)+a*a
                # An arbitrarily large inactive depth does not change the active terms.
                u = tuple(t*2**90+h for t,h in zip(face,v,strict=True))
                active = [x for x in X if dot(u,x)>0]
                assert active == [x for x in tied if dot(v,x)>0]
                assert all(dot(u,x)==dot(v,x) for x in active)
                if not active:
                    continue
                weight = Q(1,len(X))
                signs = [1 if x[2]>x[1] else -1 for x in active]
                h = tuple(sum(y*x[j] for x,y in zip(active,signs,strict=True))*weight/2
                          for j in range(3))
                tau = Q(1,rng.randrange(4,50))
                err = [tau*weight*Q(rng.randrange(-10,11),10) for x in active]
                diff = tuple(sum(d*y*x[j] for x,y,d in zip(active,signs,err,strict=True))
                             for j in range(3))
                assert h[2]-h[1] >= weight/2
                assert norm2(diff) <= B*B*tau*tau
                assert dot(v,diff)**2+a*a*norm2(diff) <= B*B*tau*tau*s2
                H = dot(v,h)
                assert 2*abs(a*H) <= a*a+H*H
                tested += 1
    print("Local half-gradient and relative-error bounds:",tested)


def modified_energy():
    # Exact algebra of U=E+A D and its batched square-sum estimate. Use
    # D'=(1-d h)D with rational d (the effective one-block decay rate).
    count = 0
    for n in (1,3,5,11,30):
        h = Q(2,2*n+1)
        assert 1 <= (n+1)*h <= 2
        for d in (Q(1,5),Q(1,2)):
            for C in (1,4):
                A = (C+1)/d
                c1 = Q(1,11)
                c2 = min(2*c1,1/A)
                for D in (Q(0),Q(1,3),Q(18)):
                    for M in range(9):
                        E = Q(M*M,2)
                        U = E+A*D
                        nxt = E-c1*h*M*M+C*h*D+A*(1-d*h)*D
                        assert U-nxt == h*(c1*M*M+D)
                        assert nxt <= (1-c2*h)*U
                        count += 1
    print("Modified energy inequalities:",count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    displacement_constants()
    residual_tests()
    modified_energy()
