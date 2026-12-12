"""Finite replay for TWO-REVERSERS-LARGE-READOUTS.md.

Run python -B verify_o8_two_reversers.py with assertions enabled.
The seeded floating-point tests use one actual simultaneous logistic
step. The projection and episode tests use exact arithmetic on artificial
paths satisfying only their respective local hypotheses. These finite
checks do not test compactness, derive a uniform step bound, or give
examples of infinite reversal or unbounded training.
"""
from fractions import Fraction as Q
from itertools import product
from math import e, exp, isclose
from random import Random


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def norm2(u):
    return dot(u, u)


def add(u, v, c=1):
    return tuple(a+c*b for a, b in zip(u, v))


def grid(L):
    return [(1, p, c) for p in range(L+1) for c in range(1, L+1) if c != p]


def sigmoid_negative(t):
    # Return 1/(1+exp(t)) without overflowing on large positive margins.
    y = exp(-abs(t))
    return (y if t >= 0 else 1)/(1+y)


def close(x, y):
    return isclose(x, y, rel_tol=2e-12, abs_tol=2e-12)


def logistic_steps():
    rng = Random(5959)
    total = opposite = small = 0
    for L, epsilon in product((4, 5, 6, 8), (1, .05)):
        B = 2*L+1
        eta = 1/(200*B**3)
        data = [(x, 1 if x[2] > x[1] else -1,
                 epsilon/L**2 + (1-epsilon)*(x[2] == L)/L) for x in grid(L)]
        min_weight = min(w for x, y, w in data)
        for trial in range(300):
            # Store readouts and hidden vectors in units of M. Hence the
            # sigmoid uses M^2 times each normalized margin. No trajectory
            # assumptions are needed in (4), (5), (13) and (18).
            a = [rng.uniform(.35, 1.5),
                 rng.uniform(-1, 1)*(1 if trial % 2 else .15)]
            u = [tuple(rng.uniform(-1, 1) for _ in range(3)) for j in range(2)]
            M = rng.choice([1, 3, 100, 10000])
            h = [(0, 0, 0), (0, 0, 0)]
            R, g = [0, 0], [0, 0]
            E = radial = Z = 0
            for x, y, weight in data:
                z = [max(0, dot(v, x)) for v in u]
                margin = y*dot(a, z)
                beta = weight*sigmoid_negative(M**2*margin)
                E += weight*max(0, -margin)
                radial += beta*margin
                Z = max(Z, *z)
                for j in range(2):
                    if z[j] > 0:
                        R[j] += beta
                        g[j] += beta*y*z[j]
                        h[j] = add(h[j], x, beta*y)
            K = max(3, Z)
            a_next = add(a, g, eta)
            u_next = [add(u[j], h[j], eta*a[j]) for j in range(2)]
            A2 = norm2(a)
            delta = norm2(a_next)-A2
            for j in range(2):
                assert abs(g[j]) <= Z*R[j]+2e-12
                assert h[j][2]-h[j][1] >= R[j]-2e-12
                assert close(dot(u[j], h[j]), g[j])
                I = norm2(u[j])-a[j]**2
                I_next = norm2(u_next[j])-a_next[j]**2
                assert close(I_next-I, eta**2*(a[j]**2*norm2(h[j])-g[j]**2))
                assert I_next >= (1-eta**2*norm2(h[j]))*I-2e-12
            assert close(delta, 2*eta*radial+eta**2*norm2(g))
            assert -2e-12 <= radial+E <= 1/(M**2*e)+2e-12
            assert delta <= -2*eta*E+2*eta/(M**2*e)+2*K**2*eta**2+2e-12
            assert delta >= -2*eta*E*sum(R)/min_weight-2e-12
            assert (a_next[1]**2-a[1]**2 >=
                    -2*eta*E*R[1]/min_weight-2*eta*K**2*R[0]-2e-12)
            nu = .1
            if abs(a[1]) < 2*nu:
                assert (a_next[0]**2-a[0]**2 >=
                        -2*eta*(E/min_weight+2*K*nu)*R[0]-2e-12)
                small += 1
            total += 1
            opposite += a[1] < 0
    assert (total, opposite, small) == (2400, 1182, 1435)
    print("Logistic steps:", total, "opposite signs:", opposite,
          "small companion tests:", small)


def project(v, orthogonal):
    result = (Q(0), Q(0), Q(0))
    for b in orthogonal:
        result = add(result, b, dot(v, b)/norm2(b))
    return result


def projection_test(L, initial, steps):
    """Exact span-growth estimate (6) on a controlled sequence of moves."""
    B, X = 2*L+1, grid(L)
    u0 = tuple(map(Q, initial))
    height = max(0, max(dot(u0, x) for x in X))
    u = u0
    G = 0
    basis = []
    q = 0
    late = 0
    for k, (direction, scale) in enumerate(steps):
        G = max(G, norm2(u)-norm2(u0))
        p = project(u0, basis)
        displacement = add(u, u0, -1)
        assert project(displacement, basis) == displacement
        assert norm2(project(u, basis)) <= norm2(p)+G
        assert norm2(displacement) <= 4*norm2(p)+2*G
        assert norm2(p) <= q*(height**2+G)
        gates = [(x, dot(u, x)) for x in X]
        assert max(0, max(t for x, t in gates))**2 <= (
            2*height**2+2*B**2*(4*q+2)*(height**2+G))
        assert direction in X and dot(u, direction) > 0
        for x, t in gates:
            if t <= 0:
                continue
            new = add(x, project(x, basis), -1)
            if not norm2(new):
                continue
            # An integer Gram determinant is at least one. The previous
            # basis spans at most two independent grid inputs.
            assert norm2(new)*B**4 >= 1
            assert dot(u0, x)**2 <= height**2+B**2*norm2(displacement)
            old = project(u0, basis)
            basis.append(new)
            p = project(u0, basis)
            assert norm2(p) == norm2(old)+dot(u0, new)**2/norm2(new)
            q = (1+10*B**6)*q+6*B**6
            assert norm2(p) <= q*(height**2+G)
            late += k > 0
        u = add(u, direction, scale)
    return len(basis), late


def projections():
    paths = late_total = 0
    for L in (4, 5, 6, 8):
        cases = [
            ((Q(5, 4), -1, -1), (1, 0, 1), Q(1, 8), 3),
            ((Q(5, 4)-L, 1, -1), (1, L, 1), Q(1, 2*L**2), 3),
            ((Q(1, 3), -2**90, 0), (1, 0, 1), Q(1, 16), 2),
        ]
        for initial, direction, h, rank in cases:
            for tail in (3, 7, 10):
                steps = ([(direction, h)]*10+[(direction, -h)]*tail
                         +[(direction, Q(0))])
                attained, late = projection_test(L, initial, steps)
                assert attained == rank
                paths += 1
                late_total += late
    assert late_total > 0
    print("Exact span paths:", paths, "late independent activations:", late_total)


def episode_accounting():
    # Values are magnitudes in units of nu M/2. Pre-step runs at least
    # 2 are selected if they reach 4. The final entry is a state only.
    words = complete = unfinished = 0
    for n in range(1, 7):
        for seq in product(range(6), repeat=n+1):
            k = 0
            outside = 0
            terminal = 0
            while k < n:
                if seq[k] < 2:
                    outside += seq[k+1]**2-seq[k]**2
                    k += 1
                    continue
                start = k
                while k < n and seq[k] >= 2:
                    k += 1
                peak = max(seq[start:k])
                if peak < 4:
                    outside += seq[k]**2-seq[start]**2
                elif seq[k] < 2:
                    assert peak**2-seq[k]**2 >= 12
                    complete += 1
                else:
                    assert k == n
                    terminal += 1
                    unfinished += 1
            assert terminal <= 1 and outside >= -32
            words += 1
    assert complete and unfinished
    print("Companion magnitude words:", words, "completed selected runs:", complete,
          "unfinished:", unfinished)


def transfer_constants():
    # All checks here concern the numerical slack in Sections 4 and 5.
    assert Q(1, 8) > Q(1, 3)**2
    assert Q(28, 100)-Q(1, 100) > Q(1, 4)
    assert Q(32, 100)-Q(28, 100) > Q(1, 32)
    assert Q(1, 4)-Q(33, 100)**2 > Q(1, 4)**2
    assert 1-Q(1, 4) > Q(3, 4)**2
    assert 1+Q(9, 4)**2 < 9
    assert sum(Q(1, 4)**k for k in range(100)) < 2
    print("Transfer and scale constants PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    logistic_steps()
    projections()
    episode_accounting()
    transfer_constants()
    print("PASS")
