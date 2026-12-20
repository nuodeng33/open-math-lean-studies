"""No division by h in the residue/quotient comparisons at a collapsing B flag."""

import sympy as sp
from b_growth import (
    A,
    B,
    Y,
    Z,
    chi,
    d,
    e,
    gs,
    head,
    k,
    names,
    normal,
    one,
    potential,
    r,
    s,
    sub,
    u,
    v,
    w,
    zero,
)
from b_growth import l as ell

p = A - 2 * k
q = B - 2 * ell
h = chi - A * ell - B * k + 2 * k * ell


def div(a, b):
    out = []
    for i in range(len(a) - len(b) + 1):
        out.append(a[i] - sum(b[j] * out[i - j] for j in range(1, min(i + 1, len(b)))))
    return out


def mul(a, b):
    return [
        sum(a[j] * b[i - j] for j in range(max(i + 1 - len(b), 0), min(i + 1, len(a))))
        for i in range(len(a) + len(b) - 1)
    ]


V = div(div(Y + [zero] * 6, Z), Z)
S = V[9]
V = V[:8] + [zero]
sraw = S
# T29 is free in the quotient and in the coefficients of the normal form used here.
a = gs[-1]
U = [one, zero, A - k, B - ell, zero]
# Form the quotient using the independent variable alpha.
QP = div(Y, Z)
V1H = [V[j] - (U[j - 4] * a if j >= 4 else zero) for j in range(9)]
G = [a - b for a, b in zip(QP[:18], mul(V1H, Z))]
for i, x in enumerate(mul(V1H, V1H)[:14]):
    G[i + 4] -= x * a
for i, x in enumerate(Z[:10]):
    G[i + 8] -= x * G[8] if i else zero
for i, x in enumerate(mul(V1H, [G[10], G[11], zero])[:8]):
    G[i + 10] -= x
r6 = G[14] - A * G[12]
r5 = G[15] - B * G[12]
r3 = G[17] - chi * G[12] - ell * r6 - k * r5


def pi(P, H=8):
    r6 = P[H - 6] - A * P[H - 8]
    r5 = P[H - 5] - B * P[H - 8]
    r3 = P[H - 3] - chi * P[H - 8] - ell * r6 - k * r5
    return (r3, r5, r6)


Svec = pi([a - b for a, b in zip(Z, mul(V1H, [one, zero, k, ell, zero]))], 12)


def tr(f0):
    return sub(
        sub(f0, d=d + (B - ell) * u, v=v + (A - k) * u),
        chi=chi + A * ell + B * k - 2 * k * ell,
    )


def top(f0, wt):
    rr = max(sum(i * j for i, j in zip(m, wt)) for m in f0.to_dict())
    return rr, head(f0, wt, rr)


sa = [tr(j) for j in Svec]
ws = [1, 1, 1, 2, 2, 2, 3] + [0] * (len(names) - 8) + [1]
ra = [tr(j) for j in (r3, r5, r6)]
F0 = potential()
ds, de, dt, ac, Ga, Pa, Qa, Ca, Ja = map(tr, normal(F0))
Ra = [sub(g, s=s + ds, e=e + de, w=zero) for g in ra]


def hn(f0, n=3, h=zero):
    return head(sub(f0, chi=h), ws, n)


H2 = tr(G[13])
sig = tr(sraw)
r1 = r + (sig - a * chi) / 2


def cut(f0):
    return sub(f0, r=r1)


Cq = cut(H2)
RAT = [cut(sub(ra[i], s=s + ds, e=e + de) + Ga.derivative(i)) for i in range(3)]

# In the sheared expressions chi denotes h, and A,B are unchanged.
m = cut(sa[0])
x = sa[2] / 3
y = sa[1] / 3
b = m + 3 * u * chi + 3 * a * chi / 2
g0 = cut(Ga.derivative(3)) - 3 * chi * u**2 + 2 * b * u + 6 * x * y


def verify():
    assert sig.derivative(7) == -2
    assert cut(sig) == a * chi
    theta0 = tr(2 * A * k**2 * ell - B * ell**2 - chi * k**2)
    assert cut(2 * Ca) + Cq == a * (r1 - theta0)
    assert not (b - r1 + theta0 - a * chi / 2) % chi
    assert all(
        not f0.derivative(len(names) - 1) for f0 in (sig, ds, de, dt, Ga, Pa, Qa, Ca)
    )
    # Y3 adds only a linear u term to J, and does not enter J_w.
    assert Ja.derivative(len(names) - 1) == u
    assert cut(Ga.derivative(3)) + Cq == a * (m + chi * a)
    assert cut(Ja.derivative(3).derivative(3).derivative(3)) == 6 * (
        q * x + p * y - m / 3
    )
    assert top(x, ws) == (1, v) and top(y, ws) == (1, d)
    assert b.derivative(names.index("T9")) == one / 2
    assert g0.derivative(names.index("T13")) == -one
    for z in (b, g0):
        assert not z.derivative(names.index("T17"))
        assert not any(z.derivative(j) for j in list(range(8)) + [len(names) - 1])
    for i, z in enumerate(RAT):
        assert cut(Ca.derivative(i)) == -cut(sa[i])
        assert cut(ra[i].derivative(3)) == 2 * cut(sa[i])
        factor = [u - 2 * A * k, A, zero][i]
        assert not (z - factor * Cq) % a
        dz = (z - factor * Cq) // a
        assert dz.derivative(3) == (-3 * chi if i == 0 else zero)
        assert top(dz, ws)[0] == 2
    t0 = 2 * a**3 + 10 * u * a**2 + 15 * u**2 * a + 10 * u**3
    assert hn(Ra[0]) == p * q * t0 + (q * v + p * d) * (
        15 * u**2 + 15 * u * a + 5 * a**2
    ) + v * d * (18 * u + 12 * a) - a * (q * s + p * e)
    assert hn(Ra[1]) == q * t0 / 2 + d * (6 * u * u - a * a) - a * e
    assert hn(Ra[2]) == p * t0 / 2 + v * (6 * u * u - a * a) - a * s
    for z, sz, ss, k0 in zip(
        ra,
        (q * s + p * e, e, s),
        (2 * p * q + chi, q, p),
        (None, -3 * (B - ell) * v**2, 3 * d**2),
    ):
        assert top(z, ws)[0] == 3
        assert (
            z.derivative(len(names) - 1)
            .derivative(len(names) - 1)
            .derivative(len(names) - 1)
            == 6 * ss
        )
        for j in (4, 5):
            assert z.derivative(j) == -a * sz.derivative(j)
        if k0 is not None:
            assert (
                sub(
                    head(z, ws, 2),
                    u=zero,
                    w=zero,
                    T29=zero,
                    d=d if k0 == 3 * d**2 else zero,
                    v=zero if k0 == 3 * d**2 else v,
                )
                == k0
            )
    assert hn(Ga, 4) == -5 * p * q * u**4 / 2 - 5 * u**3 * (
        q * v + p * d
    ) - 6 * v * d * (u**2 + w)
    assert not sub(hn(Ja, 7).derivative(3).derivative(3), v=zero, d=zero, w=zero)
    assert top(sub(Ga, w=zero), ws)[0] == 4
    for z0 in (Pa, Qa):
        assert top(z0, ws)[0] == 5
    assert top(Ja, ws)[0] == 7
    print(
        "exact mixed derivative, quotient vector, three tangential identities and principal parts PASS"
    )


def separation():
    # Substitute at exact h=0 and x=p*rho/6, y=q*rho/6.
    c = gs[-2]
    rho = gs[-3]
    d1 = sub(
        p * cut(Ra[1]) - q * cut(Ra[2]),
        v=p * rho / 6 - (x - v),
        d=q * rho / 6 - (y - d),
        T29=c * u,
        s=zero,
        e=zero,
    )
    d1 = sub(d1, chi=zero)
    assert d1.degrees()[0] <= 2
    d2 = head(d1, [1], 2)
    assert not d2.derivative(len(names) - 3)
    for pol in (b, g0, d2):
        # T28 in d2 is the independent ratio c, not the free Y4.
        assert all(not pol.derivative(names.index(f"T{i}")) for i in range(14, 28))
    sample = sub(d2, A=one, B=one, k=zero, l=zero)
    assert sample == u**2 * (gs[names.index("T6")] - gs[names.index("T7")] - 1) * (
        c**2 / 3 + c + 1
    )
    for i in [9, 13, 17]:
        assert not d2.derivative(names.index(f"T{i}"))
    t = sp.Symbol("t")
    F = 2 * t**3 + 10 * t**2 + 15 * t + 10
    assert F.subs(t, -sp.Rational(12, 5)) == sp.Rational(494, 125)
    assert sp.gcd(F, t**2 + 3 * t + 3) == 1
    print("large w, separation at h=b=0 and cubic exclusion PASS")


def compact():
    z, t = sp.symbols("z t")
    M = sp.Matrix(
        [
            [
                2 * (-3 * t * z + 6 * t + 6 * z**2 - 10 * z + 3),
                -6 * t - 3 * z * z + 12 * z - 5,
            ],
            [-6 * t - 3 * z * z + 12 * z - 5, 2 * (t - 3 * z + 2)],
        ]
    )
    g = sp.Matrix([4 * t + z**3 - 5 * z + 2, -3 * t + 4 * z - 2])
    d0 = M.det()
    h0 = 2 * t - 2 * z + sp.Rational(6, 7)
    K = d0 * h0 - (g.T * M.adjugate() * g)[0]
    assert list(sp.groebner([K, K.diff(z), K.diff(t)], t, z)) == [1]
    assert list(
        sp.groebner(
            [d0, *M.adjugate() * g, h0 * M[1, 1] - g[1] ** 2, h0 * M[0, 0] - g[0] ** 2],
            t,
            z,
        )
    ) == [1]
    print("h=0 finite normalized bilinear block: both unit ideals PASS")


if __name__ == "__main__":
    verify()
    separation()
    compact()
