"""Independent exact checks for AUDIT.md. Python 3 and SymPy, no flint needed."""
from pathlib import Path

import sympy as s

if not __debug__:
    raise RuntimeError("Enable assertions.")


def triangle():
    # Formal ring elements commute. Work before quotienting by E.
    a, b, c, y, u, z, w = s.symbols("a b c y u z w")
    t = 1 - u
    pivot = (a - c) * (b - c)

    def h(m, center):
        return (t * m + u * center)**2 + t * (y - m**2)

    def eq(lhs, rhs):
        assert s.expand(lhs - rhs) == 0

    mid = (a + b) / 2
    for m in (a, b):
        other = (a + b) - m
        face = (m + c) / 2
        edge = z * mid + (1 - z) * face
        eq(h(m, mid), h(other, mid))
        eq(h(m, edge), h(c, edge) + u * t * z * pivot)
        inside = z * mid + w * face + (1 - z - w) * c
        fill = h(c, inside) + u * t * z * pivot
        eq(fill.subs(u, 0), y)
        eq(s.diff(fill, u).subs(u, 0),
           z * a * b + w * m * c + (1 - z - w) * c**2 - y)
        outer = z * mid + w * face + (1 - z - w) * m
        eq(s.diff(h(m, outer), u).subs(u, 0),
           z * a * b + w * m * c + (1 - z - w) * m**2 - y)
    # Oriented triangulation; vertices 0,1,2 represent F_i,F_j,F_k,
    # and 3,4,5 represent the ij,jk,ki midpoints.
    def boundary(tris):
        result = {}
        for i, j, k in tris:
            for p, q in ((i, j), (j, k), (k, i)):
                key = tuple(sorted((p, q)))
                result[key] = result.get(key, 0) + (1 if p < q else -1)
        return {k: v for k, v in result.items() if v}

    assert boundary([(0, 3, 5), (1, 4, 3), (2, 5, 3), (2, 3, 4)]) == {
        (0, 3): 1, (1, 3): -1, (1, 4): 1, (2, 4): -1, (2, 5): 1, (0, 5): -1}
    print("triangle seams, first variations and oriented boundary: OK")


def zero_speed():
    # GLOBAL-MF §1, including the omitted error variable in the even row.
    a, b, c, e, t, w = s.symbols("a b c e t w")
    n = {12: 1, 11: 0, 10: a, 9: b, 8: c, 7: 2 * a * b}

    def sq(i):
        return sum(v * n.get(i - k, 0) for k, v in n.items())

    for i in range(6, 0, -1):
        n[i] = s.expand(((e if i == 6 else 0) - sq(i + 12)) / 2)
    vals = [s.expand(8 * (sq(i) - n[i] * sq(12))) for i in (11, 10, 9)]
    for i in (0, 2):
        assert vals[i].subs(b, 0) == 0
    assert s.cancel(vals[2] / b).subs({e: 0, a: 0, b: 0}) == 40 * c**3
    forms = [8 * ((5 * t + 3) * w + 6 * t**2 + 16 * t - 4),
             40*t**3 - 80*t**2 + 16*t + (60*t**2 + 144*t + 72)*w + 50*w**2,
             40*t**3 + 48*t**2 - 112*t + (120*t + 88)*w - 14*w**2]
    for val, scale, form in zip(vals, (b*a**5, a**7, b*a**6), forms):
        assert s.expand(val.subs(e, 0) - scale * form.subs({t: c/a**2, w: b**2/a**3})) == 0
    assert s.degree(s.gcd(forms[0].subs(w, 0), forms[1].subs(w, 0)), t) == 0
    assert forms[0].subs(t, -s.Rational(3, 5)) != 0
    assert forms[1].subs({t: -s.Rational(1, 2), w: 0}) != 0
    res = [s.resultant(forms[0], f, w) for f in forms[1:]]
    assert s.degree(s.gcd(*res), t) == 0
    print("zero-speed recursion and gcd over Q: OK")


def signed_axis():
    # Rebuild just the two A boxes needed here. Differentiate the original
    # unexpanded polynomial circuit by exact degree-two directional jets.
    slots = [3, *range(5, 31)]
    seeds = {}
    path = Path(__file__).resolve().parents[1] / "J15" / "axis-seeds.txt"
    for line in path.read_text(encoding="ascii").splitlines():
        chart, axis, *coeffs = line.split()
        if chart == "A" and abs(int(axis)) == 24:
            seeds[int(axis)] = s.Matrix([s.Rational(k, 10**11) for k in coeffs])
    assert set(seeds) == {-24, 24}

    # Polynomial maps use degree keys. The Hessian bound uses positive
    # inputs and replaces *every subtraction* in this circuit by addition.
    def circuit(z, majorant=False):
        A, B, chi, d, f, a6, a5, a3, a, b, nu, g = z[:12]
        q, j, n4, n2, n1, r, h = z[20:]
        sign = 1 if majorant else -1
        D = {8: 1, 6: A, 5: B, 3: chi}
        T = {12: 1, 10: d, 9: f, 7: chi + A*f + B*d + sign*2*A*B, 6: a6, 5: a5, 3: a3}

        def mul(p, v):
            out = {}
            for k, x in p.items():
                for l, y in v.items():
                    out[k+l] = out.get(k+l, 0) + x*y
            return out

        def add(*args):
            out = {}
            for poly in args:
                for k, x in poly.items():
                    out[k] = out.get(k, 0) + x
            return out

        M = add(mul(add(T, mul(D, {0: nu})), {4: 1, 2: a, 1: b}),
                mul(T, {0: g}), dict(zip((8, 6, 5, 4, 3, 2, 1, 0), z[12:20])))
        N = add(mul(T, {0: q}), mul(D, {0: j}), {4: n4, 2: n2, 1: n1})
        Y = add(mul(M, M), mul(mul(N, N), {0: sign}), mul(T, {0: r}), mul(D, {0: h}))
        return [Y[i] for i in slots]

    # Interpolate only through order two, using the quotient Q[t]/(t^3).
    class Jet:
        def __init__(self, a=0, b=0, c=0):
            self.a, self.b, self.c = a, b, c

        def __add__(self, rhs):
            if not isinstance(rhs, Jet):
                rhs = Jet(rhs)
            return Jet(self.a + rhs.a, self.b + rhs.b, self.c + rhs.c)

        __radd__ = __add__

        def __mul__(self, rhs):
            if not isinstance(rhs, Jet):
                rhs = Jet(rhs)
            return Jet(self.a*rhs.a, self.a*rhs.b + self.b*rhs.a,
                       self.a*rhs.c + self.b*rhs.b + self.c*rhs.a)

        __rmul__ = __mul__

    def jac(z):
        return s.Matrix([[p.b for p in circuit([Jet(x, int(i == k)) for i, x in enumerate(z)])]
                         for k in range(27)]).T

    for axis, z in sorted(seeds.items()):
        target = s.Matrix([int(k == 24) * (axis // 24) for k in slots])
        z -= jac(z).inv(method="DM") * (s.Matrix(circuit(z)) - target)
        z = z.applyfunc(lambda a: s.floor(a*10**27) / s.Integer(10**27))
        B = jac(z).inv(method="DM")
        w = [max(sum(map(abs, row)), s.Rational(1, 1000)) for row in B.tolist()]
        err = B * (s.Matrix(circuit(z)) - target)
        delta = s.Rational(1, 10**12)
        rad = 2 * delta
        mags = [Jet(abs(x) + rad*y, y) for x, y in zip(z, w)]
        major = s.Matrix([2 * p.c for p in circuit(mags, True)])
        lip = B.applyfunc(abs) * major
        assert all(abs(e) < delta*b/100 for e, b in zip(err, w))
        assert all(rad*h < b/4 for h, b in zip(lip, w))
        print(f"A axis {axis:+d}, delta = {delta}, residual < delta/100, rH < 1/4: OK")


if __name__ == "__main__":
    W = (0, 1, 2, 3, 4, 5, 6, 8)
    assert abs(s.Matrix([[int(i+j in (7, 8)) for j in W] for i in W]).det()) == 1
    print("Hankel witness on W: OK")
    triangle()
    zero_speed()
    signed_axis()
