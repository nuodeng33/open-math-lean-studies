"""Dyadic enclosures of a square coefficient map and its Jacobian.

Standard library only. The approximate inverse construction is used only
to propose integers. Both final norm bounds are checked from scratch.
All intervals are closed. Internally (c,r) denotes [c-r,c+r] / UNIT.
"""

BITS = 224
UNIT = 1 << BITS


class Box:
    __slots__ = ("c", "r")

    def __init__(self, c, r=0):
        self.c = c
        self.r = r

    def __neg__(self):
        return Box(-self.c, self.r)

    def __add__(self, b):
        return Box(self.c + b.c, self.r + b.r)

    def __sub__(self, b):
        return Box(self.c - b.c, self.r + b.r)

    def __mul__(self, b):
        m, e = divmod(self.c * b.c, UNIT)
        e += abs(self.c) * b.r + abs(b.c) * self.r + self.r * b.r
        return Box(m, (e + UNIT - 1) // UNIT)

    def bound(self):
        return abs(self.c) + self.r


ZERO = Box(0)
ONE = Box(UNIT)


class Jet:
    """Value and sparse array of first derivatives in the independent inputs."""

    __slots__ = ("d", "v")

    def __init__(self, value, deriv):
        self.v = value
        self.d = deriv

    def __neg__(self):
        return Jet(-self.v, {i: -a for i, a in self.d.items()})

    def __add__(self, other):
        d = self.d.copy()
        for i, a in other.d.items():
            d[i] = d.get(i, ZERO) + a
        return Jet(self.v + other.v, d)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        d = {i: a * other.v for i, a in self.d.items()}
        for i, b in other.d.items():
            d[i] = d.get(i, ZERO) + self.v * b
        return Jet(self.v * other.v, d)


J0 = Jet(ZERO, {})
J1 = Jet(ONE, {})


class Poly:
    """Ascending coefficients. No truncation, division, or reduction by powers."""

    def __init__(self, coeffs):
        self.c = list(coeffs)

    def __getitem__(self, i):
        return self.c[i] if i < len(self.c) else J0

    def __neg__(self):
        return Poly(-v for v in self.c)

    def __add__(self, b):
        return Poly(self[i] + b[i] for i in range(max(len(self.c), len(b.c))))

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        if isinstance(b, Jet):
            return Poly(a * b for a in self.c)
        c = [J0] * (len(self.c) + len(b.c) - 1)
        for i, x in enumerate(self.c):
            for j, y in enumerate(b.c):
                c[i + j] = c[i + j] + x * y
        return Poly(c)

    def __truediv__(self, n):
        if type(n) is not int or n <= 0 or UNIT % n:
            raise ValueError("requires a positive divisor of the common denominator")
        return self * Jet(Box(UNIT // n), {})


def linear(weights, polys):
    return sum((p * w for w, p in zip(weights, polys, strict=True)), Poly([J0]))


def coefficient_boxes(chart, center, radius):
    n = len(center)
    parameters = [Jet(Box(c, radius), {i: ONE}) for i, c in enumerate(center)]
    y = chart(parameters)
    if len(y.c) != n + 1:
        raise ArithmeticError("wrong degree")
    if y[n].v.c != UNIT or y[n].v.r or y[n].d:
        raise ArithmeticError("leading coefficient not fixed at one")
    return [z.v for z in y.c[:-1]], [
        [y[i].d.get(j, ZERO) for j in range(n)] for i in range(n)
    ]


def propose_inverse(J):
    """Approximate Gauss-Jordan, using only integers even in the proposal."""
    n = len(J)
    A = [
        [a.c for a in row] + [UNIT * int(i == j) for j in range(n)]
        for i, row in enumerate(J)
    ]
    for i in range(n):
        k = max(range(i, n), key=lambda h: abs(A[h][i]))
        A[i], A[k] = A[k], A[i]
        pivot = A[i][i]
        A[i] = [x * UNIT // pivot for x in A[i]]
        for h, row in enumerate(A):
            if i != h and row[i]:
                A[h] = [
                    a - (row[i] * b // UNIT) for a, b in zip(row, A[i], strict=True)
                ]
    return [row[n:] for row in A]


def refine(chart, center, iterations):
    for _ in range(iterations):
        f, J = coefficient_boxes(chart, center, 0)
        A = propose_inverse(J)
        center = [
            z - sum(u * v.c for u, v in zip(row, f, strict=True)) // UNIT
            for z, row in zip(center, A, strict=True)
        ]
    return center


def dot(row, col):
    c = sum(a * b.c for a, b in zip(row, col, strict=True))
    r = sum(abs(a) * b.r for a, b in zip(row, col, strict=True))
    return c, r


def verify(chart, center, radius_exp, inverse_exp, error_exp, defect_exp):
    if not 0 < radius_exp < error_exp <= BITS or not 0 < defect_exp <= BITS:
        raise ValueError("invalid bounds")
    n = len(center)
    f, J0 = coefficient_boxes(chart, center, 0)
    A = propose_inverse(J0)
    _, J = coefficient_boxes(chart, center, UNIT >> radius_exp)
    # Here dots have the common denominator UNIT^2. No rounding is needed.
    norm = max(sum(abs(v) for v in row) for row in A)
    err = max(abs(c) + r for c, r in (dot(row, f) for row in A))
    defect = 0
    for i, row in enumerate(A):
        bound = 0
        for j, col in enumerate(zip(*J, strict=True)):
            c, r = dot(row, col)
            bound += abs(int(i == j) * UNIT**2 - c) + r
        defect = max(defect, bound)
    if norm >= UNIT << inverse_exp:
        raise ArithmeticError("inverse too large")
    if err << error_exp >= UNIT**2:
        raise ArithmeticError("center correction too large")
    if defect << defect_exp >= UNIT**2:
        raise ArithmeticError("derivative bound failed")
    print("dimension", n, "radius 2^-" + str(radius_exp), "precision", BITS)
    print("inverse row norm < 2^" + str(inverse_exp), "scaled integer", norm)
    print("center correction < 2^-" + str(error_exp), "scaled integer", err)
    print("derivative defect < 2^-" + str(defect_exp), "scaled integer", defect)
