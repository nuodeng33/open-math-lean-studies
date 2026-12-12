"""Exact checks for QUIET-STRETCH-EXCLUSION and INTERACTING-BOUNDED-SURVIVORS.

Use Python 3.10+ with assertions enabled. All finite computations use
integers or Fractions. Controlled residual schedules test inequalities,
not full logistic trajectories. The infinite-time and volume arguments
are in the notes.
"""

from fractions import Fraction as Q
from random import Random

if not __debug__:
    raise RuntimeError("Assertions are required")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def norm2(x):
    return dot(x, x)


def advance(x, a, y):
    return tuple(u+a*v for u, v in zip(x, y, strict=True))


def grid(length, swap):
    return [(1, c, p) if swap else (1, p, c)
            for p in range(length+1) for c in range(1, length+1) if p != c]


def geometry():
    count = 0
    for length in range(4, 65):
        B, N = 2*length+1, length**2
        X = (1, length, length-1)
        M = Q(3*B, 2)
        eta = Q(1, 512*B**3)
        xi = Q(1, 16*length*(2*length+3))
        # Test the dimensionless coverage inequalities at the largest xi.
        assert Q(1, 2*length) - (2*length+3)*xi > Q(1, 4*length)
        assert 1-8*length*xi > Q(1, 4*length)
        assert (Q(1, 4*length)-xi)/(1+xi) > Q(1, 8*length)

        # The two additive terms in w+b+eta at b=eta are both charged.
        K = int(4 + 4*B**2 + 2*M*B**2)
        C1 = K*(K**(N+1)-1)//(K-1)
        C0 = 1+M*B**2
        CW = C0+2*B**2*C1*(C0+2)
        assert CW >= 1+M*B**2
        assert 2*B**2*C1*(C0+1+1) == CW-C0
        assert xi/CW <= eta

        for swap in (False, True):
            xs = grid(length, swap)
            assert len(xs) == N and (1, 2, 1) in xs and X in xs
            for x in xs:
                _, p, c = x
                y = 1 if p < c else -1
                assert p+c >= 1
                if swap:
                    assert p >= 1 and c >= 0
                else:
                    assert p >= 0 and c >= 1
                if y == 1:
                    assert c >= 1
                assert y*(1-c) <= 0 or (y == -1 and c >= 2)
                assert dot(X, x) <= norm2(X)
                if y == 1 or x == X:
                    gain = y+Q(abs(c-p), 2)-y*Q(dot(X, x), norm2(X))
                    assert gain >= Q(1, 2)
                if y == -1 and x != X:
                    assert 2*length*(Q(2*length-1, p+c)-1) > 1
                if y == -1 and c >= 2:
                    assert 1-Q(3, 2*c+1) >= Q(2, 5)
                    assert (1+Q(1, 2*c+1))*Q(5, 2) <= 3
                count += 1

            # Check the lower-intercept comparison at the activation
            # threshold. The margin must include 1-Y/t even at c=0.
            for _, p, c in xs:
                if p <= c:
                    continue
                Y = -2*length*xi  # normalized by t
                b = Y-Q(1, 2)
                r = -(b+c)/(p+c)
                assert r+Q(1, 2) >= (1-Y)/(p+c)
                zx = b+length-1+(2*length-1)*r
                assert zx >= (1-Y)*(Q(2*length-1, p+c)-1)
                assert (4*(b-Q(1, 2)) == (b+1+3*r)+3*(b-1-r))
                if p+c < 2*length-1:
                    assert zx > xi

        for eps in (Q(1), Q(1, 5), Q(1, 10**5)):
            d = eps/(2*N)
            ell, small, large = d/(2*B), eta*d/4, 4*B/d
            assert large**2*ell*d > 2*B
            assert ell*d > small**2*B and small*eta*B < 1
            assert eta*(B+1) < Q(1, 2)

            # A data-only choice in the product estimate. Use
            # log(1+x) >= x/2 on 0 <= x <= 1.
            C = 8*(1+B**2)**2
            Cp = C*B**4
            step = min(xi/CW, d/(8*Cp))
            assert step*d <= 1 and Cp*step < d/4
            delta = Q(1, 4*(1+(1+B)**2))
            assert (1-delta)/(1+B)-(1+B)*delta >= Q(1, 2*(1+B))
    print("Training inputs across both orientations", count)


def isolated_activation(length, swap):
    """Create an isolated activation with a genuine positive readout loss.

    The following recharge uses a prescribed constant hidden increment
    along one correct input. Its squared gain is bounded below by an
    arithmetic sum, without iterating through the very long interval.
    """
    xs = grid(length, swap)
    correct = [x for x in xs if x[2] > x[1]]
    wrong = [x for x in xs if x[1] > x[2]]
    N, B = length**2, 2*length+1
    eta = Q(1, 512*B**3)
    beta = Q(1, 8*N)
    c = beta/4
    P = c**2/(32*N*B**6)
    u = (1-eta*P/2, -1, 1)
    assert max(dot(u, x) for x in wrong) < 0
    assert min(dot(u, x) for x in correct) > 0
    g = tuple(P*sum(x[j] for x in correct)/len(correct) for j in range(3))
    A, u = 1+eta*dot(g, u), advance(u, eta, g)
    active = [x for x in wrong if dot(u, x) > 0]
    assert active and 1 <= A
    assert max(dot(u, x) for x in active) <= eta*P*B**2
    # All active wrong inputs have residual beta here.
    g = tuple(-beta*sum(x[j] for x in active) +
              P*eta**2*sum(x[j] for x in correct)/len(correct)
              for j in range(3))
    assert max(dot(g, x) for x in xs) <= -beta/2
    after, u = A+eta*dot(g, u), advance(u, eta*A, g)
    assert 0 < after < A
    loss = A*A-after*after
    assert loss <= 2*eta**2*A**2*B**2*P
    assert max(dot(u, x) for x in wrong) <= -c*eta*A
    y = (1, 1, 2)
    assert y in correct and dot(u, y) > 0
    d = c*eta*A/(4*N*B**2)
    steps = min((-dot(u, x))//(d*dot(x, y))+1 for x in wrong)
    D = steps*d
    assert max(dot(advance(u, D-d, y), x) for x in wrong) <= 0
    assert max(dot(advance(u, D, y), x) for x in wrong) > 0
    assert D >= c*eta*A/B**2 and d <= D/(2*N)
    gain = 2*d*steps*dot(u, y)+steps*(steps-1)*d*d*norm2(y)
    assert gain >= D*D-steps*d*d >= D*D/N-D*d >= D*D/(2*N)
    assert gain-loss >= c*c*eta**2*A**2/(4*N*B**4)


def distributed_recharge(rng):
    """Check the quadratic charging identity with several correct inputs."""
    count = 0
    for length in (4, 5, 6, 10):
        for swap in (False, True):
            xs = [x for x in grid(length, swap) if x[2] > x[1]]
            for _ in range(24):
                u = (Q(1), Q(-1), Q(1))
                totals = [Q(0)]*len(xs)
                gain = squares = biggest = Q(0)
                for _ in range(9):
                    ds = [Q(rng.randrange(13), 10000) for x in xs]
                    for i, (x, d) in enumerate(zip(xs, ds, strict=True)):
                        assert dot(x, u) >= totals[i]
                        gain += 2*d*dot(x, u)
                        totals[i] += d
                        squares += d*d
                        biggest = max(biggest, d)
                    for x, d in zip(xs, ds, strict=True):
                        u = advance(u, d, x)
                D = sum(totals)
                assert gain >= norm2(totals)-squares >= D*D/length**2-D*biggest
                count += 1
    print("Distributed recharge intervals", count)


def matvec(M, z):
    return tuple(dot(row, z) for row in M)


def mul(M, N):
    cols = tuple(zip(*N, strict=True))
    return tuple(tuple(dot(row, col) for col in cols) for row in M)


def ident():
    return tuple(tuple(Q(i == j) for j in range(4)) for i in range(4))


def H(g, eta):
    return tuple(tuple(Q(i == j) + (eta*g[i+j-1] if (i == 0) != (j == 0)
                                     else 0)
                       for j in range(4)) for i in range(4))


def mask_products(rng):
    """Test the readout column, terminal-zero subspace and rank-one error."""
    count = 0
    for length in (4, 6, 10):
        B = 2*length+1
        C = 8*(1+B**2)**2
        # These algebraic checks use eta*B < 1/2, not a convergence claim.
        eta = Q(1, 4*B)
        d = Q(1, 2*length**2)
        for swap in (False, True):
            xs = [x for x in grid(length, swap) if x[1] > x[2]]
            for n in (1, 2, 5, 12, 24):
                for _ in range(5):
                    gs = []
                    M = ident()
                    for _ in range(n):
                        active = [x for x in xs if rng.getrandbits(1)] or xs[:1]
                        g = tuple(d*sum(x[j] for x in active) for j in range(3))
                        assert g[0] >= d and norm2(g) <= (B*g[0])**2
                        M = mul(H(g, eta), M)
                        gs.append(g)
                    m = M[0][0]
                    assert 2*m >= (1+eta*d)**n
                    column = tuple(row[0] for row in M)
                    for z in (column, M[0]):
                        assert min(z) >= 0 and norm2(z[1:]) <= B**2*m*m
                        assert norm2(z) <= ((1+B)*m)**2
                    error2 = Q(0)
                    for j in range(4):
                        z = tuple(Q(i == j)-(M[0][j]/m if i == 0 else 0)
                                  for i in range(4))
                        bound = norm2(z[1:])
                        for g in gs:
                            a, v = z[0], z[1:]
                            assert a*a <= B**2*norm2(v)
                            assert norm2(v) <= C*bound
                            w = matvec(H(g, eta), z)
                            assert (norm2(w[1:])-w[0]**2 - norm2(v)+a*a ==
                                    eta**2*(a*a*norm2(g)-dot(g, v)**2))
                            if w[0]*a <= 0:
                                assert norm2(v) <= 2*bound
                            bound += eta**2*B**2*a*a
                            z = w
                        assert z[0] == 0
                        residual = tuple(row[j]-row[0]*M[0][j]/m for row in M)
                        assert residual == z
                        error2 += norm2(z)
                    assert error2 <= 3*C*(1+C*B**4*eta**2)**n
                    count += 1
    print("Exact varying-mask matrix products", count)


def simultaneous_switch():
    """The dominant component can change between blocks.

    Use two exact constant-mask block products for a visible finite example.
    No estimate of the asymptotic block length uses this example.
    """
    xs = [x for x in grid(4, False) if x[1] > x[2]]
    eta = Q(1, 36)
    fast = H(tuple(Q(sum(x[j] for x in xs), 32) for j in range(3)), eta)
    slow = H(tuple(Q(xs[0][j], 32) for j in range(3)), eta)
    for _ in range(9):
        fast = mul(fast, fast)
        slow = mul(slow, slow)
    e = (Q(1), Q(0), Q(0), Q(0))
    first = (matvec(fast, e), matvec(slow, e))
    second = tuple(matvec(block, z) for block, z in zip((slow, fast), first, strict=True))
    third = tuple(matvec(block, z) for block, z in zip((slow, fast), second, strict=True))
    assert norm2(first[0]) > norm2(first[1])
    assert norm2(third[0]) < norm2(third[1])
    for z, w in zip([e, first, second], [first, second, third], strict=True):
        before = 1 if z is e else max(map(norm2, z))
        assert max(map(norm2, w)) > 4*before
        assert all(min(v) >= 0 and norm2(v) <= 100*v[0]**2 for v in w)
    print("Dominant unit switch over three 512-step blocks passed")


def main():
    rng = Random(20261212)
    geometry()
    for length in (4, 5, 6, 8, 16):
        for swap in (False, True):
            isolated_activation(length, swap)
    print("Isolated wrong-activation and recharge checks", 10)
    distributed_recharge(rng)
    mask_products(rng)
    simultaneous_switch()


if __name__ == "__main__":
    main()
