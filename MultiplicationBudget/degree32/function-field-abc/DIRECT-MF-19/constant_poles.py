"""Exact checks for CONSTANT-POLES.md. Run python -B constant_poles.py."""

import sympy as sp
from flint import fmpq, fmpq_mat

from constant_fibre import A, D, F5, F6, K, Lam, P, T, beta, fix, p, s3
from division import (
    B, L, S, V, W, a, b, coeffs, cv, e, g, h, k, names, one, out,
    rem, solve65, u, var, w, x, y, z,
)

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

F3 = fix(rem[3])
sout = fix(out[0])
# S0 is absent from the equations before the last readout. Reuse this slot
# for r in the finite chart and for alpha in the pole chart.
r = var['s0']
assert all(not f.derivative(25) for f in [k, Lam, s3, A, D, P, F6, F5, F3, sout])

finite = [s3, A, D, P, F6-r*u, F5-r*w, F3-r*(h+B[15])]
center = [row.subs({'g': 0, 'u': 0, 'w': 0}) + 2*r*val
          for row, val in zip((Lam, s3, A, D, P), (0, 0, p, beta, T-2*p*beta))]
high_ids = [names.index(f'B{j}') for j in (15, 11, 10, 9, 7)]
ids = high_ids + [names.index(f'B{j}') for j in (6, 5, 3)]


def identities():
    for rows, indices in (([k]+finite, ids), (center, high_ids)):
        for i, row in enumerate(rows):
            assert row.derivative(indices[i]) == (one/2 if i == 0 else one)
            assert all(not row.derivative(j) for j in indices[i+1:])
    assert not any(Lam.derivative(i) or s3.derivative(i) for i in (5, 6, 7, 8, 9))
    assert not Lam.derivative(3) and not Lam.derivative(4)
    assert h+B[15] == Lam+b*u+a*w
    assert k == Lam-beta*u-p*w
    for row, d in zip((A, D, P), (u, w, k)):
        assert row.derivative(5) == 2*d
    for row, lead in zip((F6, F5, F3, sout), (-p, -beta, -T-a*beta-b*p, one)):
        assert row.degrees()[5] == 2 and coeffs(row, 5)[2] == lead

    # Coordinate switch to the old G-WALL page (N/q = e W + V).
    assert cv(e, W, 8) == S[12]-a*(x-a)-L
    assert solve65(cv(e, W, 6)+2*V[6])+L*W[6] == S[10]-a*S[12]+a**2*x-a**3+b**2-b*y
    assert solve65(cv(e, W, 5)+2*V[5])+L*W[5] == S[9]-a*z-b*S[12]+a**2*y+2*a*b*x-3*a**2*b
    assert all(not solve65(cv(e, W, 4)+2*g).derivative(i) for i in (3, 4, 5))

    # Original guard products at a pole.
    assert 4*T*p*beta+2*T*(T-2*p*beta) == 2*T**2
    assert 4*T*p*beta+2*(T-2*p*beta)*(3*T-2*p*beta) == 2*((p*beta)**2+3*(T-p*beta)**2)
    print("Pivots, quadratic coefficients, old coordinates, guards OK")


def witness(rows, keys, coords, values):
    # Every witness has K=1. The K column is taken at fixed R, not fixed B.
    pt = [fmpq(0)]*len(names)
    for key, value in values.items():
        pt[names.index(key)] = fmpq(value)
    assert pt[10] == 1
    for row, i in zip(rows, keys):
        pt[i] = -row(*pt)/row.derivative(i)(*pt)
    assert all(not row(*pt) for row in rows)
    mat = []
    for f in rows:
        row = [f.derivative(i)(*pt) for i in coords]
        row[coords.index(10)] -= sum(pt[i]*f.derivative(i)(*pt) for i in range(26, len(names)))
        mat.append(row)
    return tuple(pt[i] for i in keys), fmpq_mat(mat).det()


def compact_k():
    # No R_i/K term reaches the faces used to exclude the other escapes.
    from constant_axis import dev, small_axes
    from constant_fibre import G, J, Jw
    from division import substitute
    for row, degree in zip((A, P, D, s3, G, J, Jw), (3, 3, 3, 2, 5, 5, 5)):
        assert all(sum(mm[2:5])+2*(mm[5]+mm[10]) < degree
                   for mm in row.to_dict() if any(mm[26:]))
    small_axes()
    for row, degree in zip((A, P, D, s3, G, J), (4, 4, 3, 2, 6, 7)):
        f = substitute(row, b=(y+dev)*fmpq(1, 3))
        for mm in f.to_dict():
            wt = mm[2]+2*mm[3]+2*(mm[5]+mm[10])-mm[25]
            assert wt <= degree and (wt < degree or not any(mm[26:]))
    print("Compact K permits the same escape exclusions.")


def examples():
    for zz, labels, det in (
        (1, (0, fmpq(1, 4), -2, fmpq(-7, 4), -2), fmpq(173, 4)),
        (3, (0, fmpq(3, 4), -2, fmpq(-5, 4), -6), fmpq(6489, 4)),
    ):
        assert witness(center, high_ids, (0, 1, 2, 10, 25),
                       dict(x=1, y=1, K=1, z=zz, s0=1)) == (labels, det)
    labels = (4, fmpq(-23, 4), fmpq(-9, 2), fmpq(-29, 4), fmpq(1, 2), 12, 11, fmpq(577, 32))
    assert witness([k]+finite, ids, (0, 1, 2, 3, 4, 5, 10, 25),
                   dict(x=1, y=1, z=1, K=1, u=1, w=1, s0=1)) == (labels, fmpq(269494635, 4096))
    print("Two g-pole examples and one finite k-zero example OK")


def orientation():
    t, U, V0, rho, M, aa, bb = sp.symbols('t U V rho M aa bb')
    trans = sp.Matrix([t*U, t*V0, rho/t**3, t*M, 1/t]).jacobian([U, V0, rho, M, t])
    assert sp.factor(trans.det()) == -1/t**2
    low = -rho*sp.Matrix([U, V0, M+bb*U+aa*V0]).jacobian([U, V0, M])
    assert low.det() == -rho**3 and (-1/rho).diff(rho) == 1/rho**2
    # Move the last equation (t M-Lambda) first, then negate it.
    e8 = sp.eye(8)
    assert sp.Matrix.vstack(-e8[7, :], e8[:7, :]).det() == 1
    assert sp.eye(5).extract(range(5), [0, 1, 4, 2, 3]).det() == 1
    print("Two orientation changes and the three low pivots OK")


if __name__ == '__main__':
    identities()
    compact_k()
    examples()
    orientation()
