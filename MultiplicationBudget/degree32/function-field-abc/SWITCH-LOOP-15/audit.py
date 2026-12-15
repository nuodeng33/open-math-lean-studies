"""Finite identities in AUDIT.md. Run with python -IB audit.py and SymPy."""

from collections import Counter
from fractions import Fraction
from itertools import product

from sympy import Matrix, cancel, expand, eye, symbols

if not __debug__:
    raise RuntimeError("Enable assertions")


def boundary(chain):
    result = Counter()
    for labels, weight in chain.items():
        for j in range(len(labels)):
            result[labels[:j] + labels[j + 1 :]] += (-1) ** j * weight
    return result


def prepend(chain, first):
    return Counter({(first,) + labels: weight for labels, weight in chain.items()})


def chain_signs():
    # Repetitions are allowed, including coincidence with the new vertex.
    for n in range(1, 5):
        for labels in product(range(3), repeat=n):
            chain = Counter({labels: 1})
            assert not any(boundary(boundary(chain)).values())
            test = boundary(prepend(chain, 1))
            test.update(prepend(boundary(chain), 1))
            assert test == chain
    signs = (1, 1, -1, -1, 1)
    for m in range(2, 6):
        assert signs[m - 2] + (-1) ** (5 - m) * signs[m - 1] == 0
        verts = eye(m)
        last = verts[:, m - 1]
        frame = Matrix.hstack(last, *(verts[:, j] - last for j in range(m - 1)))
        assert frame.det() == (-1) ** (m - 1)
    print("Ordered boundaries and simplex signs passed")


def horizontal_example():
    x = symbols("x", positive=True)
    t, u = (1 - x**2) / (1 + x**2), 2 * x / (1 + x**2)
    C = Matrix([1, 0, 0])
    B = u**2 / t
    assert cancel(t**2 + u**2 - 1) == 0
    for sign in (-1, 1):
        d = Matrix([t, sign * u, 0])
        r = (eye(3) - d * d.T) * C - B * d
        assert all(cancel(y) == 0 for y in r - Matrix([0, -sign * u / t, 0]))
        assert cancel(r.dot(r) - (u / t) ** 2) == 0
        assert cancel(B / (u / t) - u) == 0
    print("Horizontal two-flag residuals passed")


def moments():
    # The scalar identity for each Euclidean coordinate, before summing.
    A, T, w = symbols("A T w")
    for n in range(2, 6):
        theta = list(symbols("x:5")[: n - 1])
        theta.append(1 - sum(theta))
        v, e = symbols("v:5")[:n], symbols("e:5")[:n]
        vm = sum(t * a for t, a in zip(theta, v))
        em = sum(t * a for t, a in zip(theta, e))
        shift = sum(
            t * (A * (vm - a) + T * (w - b)) ** 2 for t, a, b in zip(theta, v, e)
        )
        centered = sum(
            t * (A * (a - vm) + T * (b - em)) ** 2 for t, a, b in zip(theta, v, e)
        )
        assert expand(shift - centered - T**2 * (w - em) ** 2) == 0
        pair = sum(theta[i] * theta[j] for i in range(n) for j in range(i))
        assert expand(2 * pair + sum(t**2 for t in theta) - 1) == 0
    print("Weighted centering and pair counts passed")


def bounds():
    H, h, D2 = symbols("H h D2")
    # On the readout axis H^2 = 1 - ||d_bar||^2 and h = h_bar.
    E = 1 - D2 - h**2
    assert expand((E + (H - h) ** 2 - 2 * H * (H - h)).subs(D2, 1 - H**2)) == 0
    assert expand((E - H * (H - h)).subs(D2, 1 - H**2) - h * (H - h)) == 0
    assert Fraction(1, 2) / Fraction(3, 8) == Fraction(4, 3)
    # Let z^2 = 1+c C_v and b = |B| > 0. The width estimate leaves a square.
    z, b, rho = symbols("z b rho", positive=True)
    assert expand(b * (z**2 * b + rho**2 / b - 2 * rho * z) - (z * b - rho) ** 2) == 0
    # a = ||Pi v||^2, b = <delta, Pi v>, c = ||Pi delta||^2.
    a, b, c, t = symbols("a b c t")
    distance = t**2 + c - 2 * t * b + t**2 * a
    minimum = c - b**2 / (1 + a)
    assert cancel(distance - minimum - (1 + a) * (t - b / (1 + a)) ** 2) == 0
    print("Plane distances, width and readout constants passed")


def sweep_signs():
    # Constant endpoints of the four homotopies. The ray from the origin
    # meets one cubical facet on the opposite side. Orient by normal first.
    for axis, sign in product((0, 1), (-1, 1)):
        normal = -sign * eye(5)[:, axis]
        tangents = eye(5)[:, [j for j in range(5) if j != axis]]
        orientation = normal.row_join(tangents).det()
        jacobian = tangents.row_join(-normal).det()
        assert orientation * jacobian == -1
    print("Four constant sweep signs passed")


if __name__ == "__main__":
    chain_signs()
    horizontal_example()
    moments()
    bounds()
    sweep_signs()
