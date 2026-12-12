"""Exact checks for the growth estimates, using controlled residuals."""
from fractions import Fraction as Q
from random import Random

from verify_o8_quiet_stretches import dot, grid, norm2


def constants():
    for L in range(4, 65):
        B = 2*L+1
        k = 4+4*B**2+3*B**3
        c1 = k*(k**(L*L+1)-1)//(k-1)
        c0 = 1+Q(3, 2)*B**3
        cw = c0+2*B*B*c1*(c0+2)
        eta = 1/(16*L*(2*L+3)*cw)
        assert 4*L*c1*eta <= Q(1, 2)
        assert (1+2*eta*B**2)**2 <= 2
        for width in (1, 2, 10, 100):
            gain = Q(1, 16*L*width)
            zeta = gain/(16*B)
            c = gain/2
            assert 4*B*zeta < c and gain-B*zeta/2 >= c
            norm_bound = 4*B**2
            nu = Q(1,32*norm_bound)
            assert 4*norm_bound*nu < Q(1,2)
            assert (1+eta*B)**2 < 2
    print("Historical-stretch constants and minority comparison: L=4..64")


def recurrence():
    rng = Random(561317)
    count = rises = falls = 0
    for L in (4, 5, 6, 10):
        B = 2*L+1
        eta = Q(1,512*B**3)
        for reverse in (False,True):
            X = grid(L, reverse)
            for _ in range(160):
                u = [Q(rng.randint(1,50),31),Q(rng.randint(1,30),26),Q(rng.randint(-8,20),19)]
                a = Q(rng.choice((-1,1))*rng.randint(1,40),41)
                z = [dot(u,x) for x in X]
                w = [i for i,x in enumerate(X) if x[1] > x[2] and z[i]>0]
                r = [i for i,x in enumerate(X) if x[1] < x[2] and z[i]>0]
                if not w:
                    continue
                # Positive residuals all tiny compared to the minimum wrong one.
                residual = [Q(rng.randint(1,8), 16*len(X)) for x in X]
                b = min(residual)
                for i,x in enumerate(X):
                    if x[1]<x[2]:
                        residual[i] *= b/(4*B**2)
                P = sum(v for x,v in zip(X,residual) if x[1]<x[2])
                RW = sum(residual[i] for i in w)
                g = tuple(sum(X[i][j]*residual[i] for i in r)
                          -sum(X[i][j]*residual[i] for i in w) for j in range(3))
                assert 2*B**2*P <= b <= RW
                assert min(-dot(x,g) for x in X) >= RW/2
                assert norm2(g) <= 4*B**2*RW**2
                up = tuple(x+eta*a*y for x,y in zip(u,g))
                W = max(z[i] for i in w)
                Wp = max(dot(up,x) for x in X if x[1]>x[2])
                assert Wp>0 and (Wp-W)*a < 0
                assert (eta*a)**2*norm2(g) <= (4*B*(Wp-W))**2
                assert norm2(up)-(a+eta*dot(u,g))**2 == (
                    norm2(u)-a*a+eta**2*(a*a*norm2(g)-dot(u,g)**2))
                rises += a<0
                falls += a>0
                count += 1
    assert rises > 0 and falls > 0
    print("Controlled residual steps",count,"increasing/decreasing maxima",rises,falls)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    constants()
    recurrence()
