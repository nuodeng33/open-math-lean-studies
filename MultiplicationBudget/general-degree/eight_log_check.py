"""Independent direct-division check at 44. The examples do not prove the universal claims."""

import sympy as sp

X, x, y, s, t = sp.symbols("X x y s t")
I = (0, 1, 2, 4)
last = (6, 5, 3)


def poly(f):
    return sp.Poly(f, X, domain=sp.QQ)


def pos(f, g):
    return poly(f).quo(poly(g)).as_expr()


def res(f, g, k=0):
    return poly(f * X ** (k + 1)).quo(poly(g)).nth(0)


def initial():
    H, L = X**8 + X**3, X**4
    G = H**2 * L - H * L * (X**2 + X) - H * X**3
    J = X**4 + X**-2 + X**-3 + X**-5
    Y = pos(sp.cancel(X**5 * G**2 * J), X**5)
    # Perturb the lower coefficients without touching q_i through q_8.
    Y += 3 * X**19 - 2 * X**17 + X**15
    return H, L, G, sp.expand(Y)


class Example:
    def __init__(self, H, L, G, Y, q3, q5, q6):
        self.Y = Y
        self.H = H
        self.L = L
        self.u, self.v, self.b4, self.w = (H.coeff(X, i) for i in (6, 5, 4, 3))
        self.d, self.e = L.coeff(X, 2), L.coeff(X, 1)
        for i, value in [(3, q3), (5, q5), (6, q6)]:
            G += H * X ** (7 - i) * (res(Y, G**2, i) - value) / 2
        self.G = G
        q = self.q = [res(Y, G**2, i) for i in range(13)]
        assert (q[3], q[5], q[6]) == (q3, q5, q6)
        D = self.D = [res(Y * H, G**2, i) for i in range(7)]
        U = self.U = [res(Y * H, G**3, i) for i in range(13)]
        V = self.V = [res(Y * H**2, G**3, i) for i in range(7)]
        W = self.W = [res(Y, G**3, i) for i in range(19)]
        ell = self.ell = [res(Y, G, i) for i in range(7)]
        self.gamma = res(Y, G * H)
        self.P = sp.Matrix([[q[i + j] for j in range(3)] for i in range(3)])
        self.Q = sp.Matrix([[q[i + j] for j in I] for i in I])
        self.scale = self.P.det() / self.Q.det()
        assert self.P.det() and self.Q.det()
        u, v, d, e = self.u, self.v, self.d, self.e
        z = self.z = (v - e) * x + (u - d) * y + self.gamma * t
        v0 = sp.Matrix([0, s * x, s * y, x * y + s * (z - u * y - v * x)])
        lin = sp.Matrix(
            [s * D[i] + q[i + 3] * z + q[i + 5] * y + q[i + 6] * x for i in I]
        )
        pp = self.Q.inv() * (2 * v0 - t * lin + t**2 * sp.Matrix([ell[i] for i in I]))
        p = self.p = {j: sp.expand(k) for j, k in zip(I, pp, strict=True)}
        p[6] = x * t
        p[5] = y * t
        p[3] = z * t
        self.hom = []
        for i in last:
            # Homogenize the full gradient (7), independently of the grouped form (9).
            val = (
                t**3 * ell[i]
                - s * t**2 * D[i]
                - sum(q[i + j] * p[j] * t for j in range(7))
                + s**2 * t * V[i]
            )
            val += 2 * s * sum(U[i + j] * p[j] for j in range(7))
            num = sum(W[i + j + k] * p[j] * p[k] for j in range(7) for k in range(7))
            val += sp.cancel(num / t)
            val = sp.expand(val)
            assert sp.Poly(val, x, y, s, t).is_homogeneous
            self.hom.append(val)
        vec = 2 * self.P.inv()[:, 2]
        self.T = -2 * vec[2]
        self.a = -2 * vec[1] - self.T * sum(q[i + 3] * vec[i] for i in range(3))

    def direct(self):
        Y, G, H = self.Y, self.G, self.H
        for i in range(4):
            for j in range(4 - i):
                for k in range(4 - i - j):
                    sub = {x: i, y: j, s: k, t: 1}
                    gate = (
                        G + k * H + sum(X**a * e.subs(sub) for a, e in self.p.items())
                    )
                    F = pos(Y, gate)
                    assert res(F, H) == 0
                    for a in I:
                        assert res(Y, gate, a) == 0
                    for a, f in zip(last, self.hom, strict=True):
                        assert res(Y, gate, a) == f.subs(sub)

    def axis(self, which):
        dep = x if which == y else y
        equations = [sp.expand(f.subs(which, 1)) for f in self.hom]
        jj = [0, 1] if which == y else [1, 2]
        u = sp.Matrix([equations[i] for i in jj])
        linear = u.jacobian([dep, t]).subs({dep: 0, s: 0, t: 0})
        assert linear.det()
        sol = sp.zeros(2, 1)
        for k in range(1, 5):
            terms = u.subs({dep: sol[0], t: sol[1]}).applyfunc(
                lambda b, k=k: b.expand().coeff(s, k)
            )
            sol -= s**k * linear.inv() * terms
        err = sp.expand(
            equations[2 if which == y else 0].subs({dep: sol[0], t: sol[1]})
        )
        if which == y:
            assert sol[1].coeff(s, 2) == self.T
            assert err.coeff(s, 3) == self.a
            return err.coeff(s, 4)
        assert err.coeff(s, 2) == 4 * self.P.inv()[1, 1]

    def signed_count(self):
        pols = [f.subs(t, 1) for f in self.hom]
        J = sp.Matrix(pols).jacobian([x, y, s])
        # Three projective lines not needed; solve the complete affine system on this data.
        G = sp.groebner(pols, x, y, s, order="grevlex", domain=sp.QQ).fglm("lex")
        basis = [p.as_expr() for p in G.polys]
        assert len(basis) == 3
        assert basis[0].coeff(x) == 1 and basis[1].coeff(y) == 1
        un = sp.Poly(basis[2], s, domain=sp.QQ)
        assert un.degree() == (20 if self.a else 19)
        det = sp.expand(J.det(method="domain-ge"))

        def reduced(f):
            return sp.Poly(G.reduce(f)[1], s, domain=sp.QQ)

        chi = reduced(det)
        assert sp.gcd(un, chi).degree() == 0
        pos = neg = 0
        for bounds, mult in un.intervals():
            assert mult == 1
            l, r = bounds
            while not interval_sign(chi, l, r):
                l, r = un.refine_root(l, r, steps=8)
            if chi.eval(l) > 0:
                pos += 1
            else:
                neg += 1
        sg = sp.sign(self.scale) * (
            sp.sign(self.q[1] * self.q[2]) + sp.sign(self.a / self.P.det())
        )
        print("signs", pos, neg, "degree", pos - neg, "predicted", sg)
        assert pos - neg == sg


def interval_sign(poly, l, r):
    lo = hi = 0
    for c in poly.all_coeffs():
        vv = [w * b + c for w in (lo, hi) for b in (l, r)]
        lo, hi = min(vv), max(vv)
    return lo > 0 or hi < 0


def testdata():
    for v in (-1, 0, 1):
        obj = Example(*initial(), 0, v, 4)
        print(
            "case",
            v,
            obj.q[:9],
            obj.P.det(),
            obj.Q.det(),
            obj.a,
            obj.T,
            obj.axis(y),
            flush=True,
        )
        obj.axis(x)
        obj.direct()
        obj.signed_count()


if __name__ == "__main__":
    testdata()
