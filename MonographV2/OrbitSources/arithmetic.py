"""Exact arithmetic for the four polynomial charts, using only Python integers."""


class Polynomial:
    def __init__(self, seq):
        a = list(seq)
        while a and a[-1] == 0:
            a.pop()
        self.coeff = tuple(a)

    @staticmethod
    def cast(p):
        return p if isinstance(p, Polynomial) else Polynomial([p])

    def __getitem__(self, i):
        return self.coeff[i] if 0 <= i < len(self.coeff) else 0

    def __bool__(self):
        return bool(self.coeff)

    def degree(self):
        return len(self.coeff) - 1

    def __eq__(self, other):
        return self.coeff == self.cast(other).coeff

    def __neg__(self):
        return Polynomial(-x for x in self.coeff)

    def __add__(self, other):
        p = self.cast(other)
        return Polynomial(
            self[i] + p[i] for i in range(max(self.degree(), p.degree()) + 1)
        )

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        p = self.cast(other)
        c = [0] * (1 + self.degree() + p.degree())
        for i, a in enumerate(self.coeff):
            if a:
                for j, b in enumerate(p.coeff):
                    c[i + j] += a * b
        return Polynomial(c)

    __rmul__ = __mul__

    def __pow__(self, n):
        if n < 0:
            raise ValueError("negative exponent")
        result = Polynomial([1])
        p = self
        while n:
            if n % 2:
                result = result * p
            n //= 2
            if n:
                p *= p
        return result

    def __mod__(self, p):
        if not p or p.coeff[-1] != 1:
            raise ValueError("expected a monic divisor")
        q = self
        while q.degree() >= p.degree():
            q -= Polynomial([0] * (q.degree() - p.degree()) + [q.coeff[-1]]) * p
        return q

    def derivative(self):
        return Polynomial(i * self[i] for i in range(1, self.degree() + 1))

    def __call__(self, x):
        v = 0
        for a in reversed(self.coeff):
            v = v * x + a
        return v


class Matrix:
    def __init__(self, rows, modulus=0):
        self.a = [list(row) for row in rows]
        self.modulus = modulus
        if not all(len(row) == len(self.a) for row in self.a):
            raise ValueError("expected a square matrix")
        if modulus:
            self.a = [[x % modulus for x in row] for row in self.a]

    def __eq__(self, b):
        return self.modulus == b.modulus and self.a == b.a

    def tolist(self):
        return [row[:] for row in self.a]

    def transpose(self):
        return Matrix(zip(*self.a), self.modulus)

    def __mul__(self, b):
        if self.modulus != b.modulus or len(self.a) != len(b.a):
            raise ValueError("different matrix rings")
        cols = b.transpose().a
        return Matrix(
            [[sum(x * y for x, y in zip(r, c)) for c in cols] for r in self.a],
            self.modulus,
        )

    def det(self):
        """Bareiss elimination over the integers with row exchanges."""
        a = self.tolist()
        n = len(a)
        if n == 0:
            return 1
        sign = old = 1
        for k in range(n - 1):
            i = next((i for i in range(k, n) if a[i][k]), None)
            if i is None:
                return 0
            if i != k:
                a[k], a[i] = a[i], a[k]
                sign *= -1
            pivot = a[k][k]
            for i in range(k + 1, n):
                for j in range(k + 1, n):
                    v = a[i][j] * pivot - a[i][k] * a[k][j]
                    a[i][j], rem = divmod(v, old)
                    if rem:
                        raise ArithmeticError("inexact division")
                a[i][k] = 0
            old = pivot
        d = sign * a[-1][-1]
        return d % self.modulus if self.modulus else d

    def inv(self):
        """Gauss-Jordan elimination in the prime field used in the charts."""
        p = self.modulus
        if p != 101:
            raise ValueError("expected modulus 101")
        n = len(self.a)
        a = [row + [int(i == j) for j in range(n)] for i, row in enumerate(self.a)]
        for k in range(n):
            i = next((i for i in range(k, n) if a[i][k]), None)
            if i is None:
                raise ArithmeticError("singular matrix")
            a[k], a[i] = a[i], a[k]
            d = pow(a[k][k], -1, p)
            a[k] = [v * d % p for v in a[k]]
            for i, row in enumerate(a):
                if i != k and row[k]:
                    a[i] = [(x - row[k] * y) % p for x, y in zip(row, a[k])]
        return Matrix([row[n:] for row in a], p)
