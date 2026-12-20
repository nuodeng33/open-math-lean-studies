"""Physical origin in the large-K end. Python 3.12, python-flint 0.9, SymPy."""

from itertools import combinations, permutations

import sympy as sp
from flint import fmpq, fmpq_mpoly_ctx
from constant_fibre import A, D, G, H4, J, Jw, K, L, P, beta, g, k, one, p, s3
from division import a, b, names, ring, substitute, u, w, x, y, z, var

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

rows = (s3, A, D, P, G, J, Jw)
powers = (2, 3, 3, 3, 5, 5, 5)
flat = 2*(g+K*H4)*G-g*(g-3*L**2-K*H4)*(beta*A-p*D)
dev = var["s0"]
off = {i: 0 for i in range(11, len(names))}
l, gamma, X = sp.symbols("l g X")
zero = 0*one
rat = sp.Rational


def symbolic(f):
    return sp.sympify(str(f).replace("^", "**"),
                      locals={"L": l, "g": gamma, "u": X, "w": X})


def cut(f, d):
    return ring.from_dict({m: v for m, v in f.to_dict().items()
                           if sum(m[2:5])+2*(m[5]+m[10]) == d})


def axis(f, first):
    # first = quadratic dominance, a=1. dev is the small flag, z is j.
    if first:
        return substitute(f, a=one, b=(y-dev)*H4, z=z+3*x*y*H4)
    return substitute(f, a=(x-dev)*H4, b=one, z=z+3*x*y*H4)


def matrix(first):
    # Columns for the small amplitude, small flag, j and y/q (or -4/q).
    small = 4 if first else 3
    fixed = {**off, 0: 0, 1: 0, small: 0}
    mat = []
    for i, (row, degree) in enumerate(zip(rows, powers)):
        if i in ((1, 6) if first else (2, 5)):
            continue
        f = axis(row, first)
        top = cut(f, degree)
        assert not top.subs({small: 0, 25: 0, 11: 0})
        low = cut(f, degree-1)
        if first:
            low = low.derivative(12)
        else:
            low = -low*H4
        line = [h.subs(fixed) for h in [top.derivative(j) for j in (small, 25, 11)] + [low]]
        if not first and i == 4:
            line = [-v for v in line]
        mat.append(line)
    return mat


def make_mat(mat, large):
    def ev(f):
        f = f.subs({10: 0, 2: 1}) if large else f.subs({10: 1})
        return symbolic(f)
    return sp.Matrix([[ev(f) for f in row] for row in mat])


def linear_monomial():
    # t=1/L stands in slot L; K represents kappa. Normalize L to 1.
    def scaled(f, d):
        out = {}
        for mm, v in f.subs({**off, 1: 1}).to_dict().items():
            m = list(map(int, mm))
            m[2] = d-sum(m[2:5])-2*(m[5]+m[10])
            assert m[2] >= 0
            out[tuple(m)] = v
        return ring.from_dict(out)

    fs = [scaled(f, d) for f, d in zip((A, D, s3, flat, P), (3, 3, 2, 6, 3))]
    def center(f):
        return substitute(f, u=L, w=2*one, a=zero, g=one).subs({'K': 0})

    assert all(not center(f) for f in fs)
    assert all(not fs[i].subs({2: 0, 3: 0, 0: 0}) for i in (0, 2, 4))
    mat = sp.Matrix([[symbolic(center(f.derivative(j))) for j in (3, 4, 0, 5, 10)] for f in fs])
    assert mat[:4, :4].det() == 128
    assert sp.expand(mat.det()) == 128*l
    print("Monomial, large L: exact branch and residual t*kappa.")


def leading():
    assert max(sum(m[2:5])+2*(m[5]+m[10]) for m in flat.monoms()) == 6
    assert flat.degrees()[5] == 2
    f = cut(axis(flat, False), 6).subs({**off, 3: 0, 4: 0})
    assert f.derivative(5).derivative(5)/2 == -24*(L**2+K*H4)
    mt = matrix(True)
    assert mt == [[substitute(f,w=u) for f in row] for row in matrix(False)]
    large = make_mat(mt, True).subs(gamma, 2/X)
    parts = [sp.cancel(X**8*large[list(i), :].det()) for i in combinations(range(5), 4)]
    gd = sp.Poly(sp.gcd_list(parts), X).monic().as_expr()
    assert sp.expand(gd-X**4*(X-2)**3) == 0
    assert large.subs(X, 2)[:, :2].rank() == 2
    mat = make_mat(mt, False)
    at_zero = mat.subs({X: 0, l: 0})[:, [0, 1, 3]]
    assert sp.gcd_list([at_zero[list(i), :].det() for i in combinations(range(5), 3)]) == 1
    print("Common matrix, g pole, large L and zero-amplitude point OK.")
    return mat


def det(rows, cols):
    out = 0
    for pm in permutations(cols):
        a = (-1)**sum(i > j for k, i in enumerate(pm) for j in pm[k+1:])
        for i in range(len(pm)):
            a *= rows[i][pm[i]]
        out += a
    return out


def polynomial_matrix(mat):
    ct = fmpq_mpoly_ctx.get(('X', 'l'))
    xx, ll = ct.gens()
    gamma0 = 2*l*(l**2+rat(3, 4))/X-rat(1, 4)
    def cv(r):
        po = sp.Poly(sp.expand(r.subs(gamma, gamma0)*X**2), X, l)
        return ct.from_dict({m: fmpq(str(c)) for m, c in po.terms()})
    return xx, ll, [[cv(r) for r in row] for row in mat.tolist()]


def column_rank(mat):
    xx, _, m = polynomial_matrix(mat)
    minors = []
    for i in combinations(m, 3):
        f = det(i, (0, 1, 3))
        if f:
            minors.append(f/xx**min(int(pm[0]) for pm in f.monoms()))
    d = 0*xx
    for f in minors[1:]:
        d = d.gcd(minors[0].resultant(f, 1))
    assert d == d.leading_coefficient()*xx**12
    print("Columns 1,2,4 have rank three for X nonzero: resultant gcd X^12.")


if __name__ == '__main__':
    linear_monomial()
    matrix0 = leading()
    column_rank(matrix0)
