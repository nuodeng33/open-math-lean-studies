"""Exact checks for the 33-parameter B circuit. Python 3.9+, standard library.

Coefficients of univariate polynomials are stored in ascending order. No CAS,
random search, or file access is needed to replay the certificates.
"""

from fractions import Fraction as Fr
from math import comb


class Quadratic:
    """a+b*z with z*z=u*z+v; works in a quadratic field or a split algebra."""
    def __init__(self, a, b, u, v):
        self.a, self.b, self.u, self.v = (Fr(n) for n in (a,b,u,v))

    def element(self, a, b=0):
        return Quadratic(a,b,self.u,self.v)

    def coerce(self, other):
        if isinstance(other, (int,Fr)):
            return self.element(other)
        if isinstance(other, Quadratic) and (self.u,self.v) == (other.u,other.v):
            return other
        return NotImplemented

    def __add__(self, other):
        other = self.coerce(other)
        if other is NotImplemented:
            return NotImplemented
        return self.element(self.a+other.a, self.b+other.b)

    __radd__ = __add__

    def __neg__(self):
        return self.element(-self.a,-self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        other = self.coerce(other)
        if other is NotImplemented:
            return NotImplemented
        cross = self.b*other.b
        return self.element(self.a*other.a+self.v*cross,
                            self.a*other.b+self.b*other.a+self.u*cross)

    __rmul__ = __mul__

    def inverse(self):
        trace_part = self.a+self.u*self.b
        norm = self.a*trace_part-self.v*self.b**2
        if not norm:
            raise ZeroDivisionError('denominator norm vanishes on the chosen chart')
        return self.element(trace_part/norm,-self.b/norm)

    def __truediv__(self, other):
        return self * self.coerce(other).inverse()

    def __rtruediv__(self, other):
        return other * self.inverse()

    def __pow__(self, power):
        out = self.element(1)
        for _ in range(power):
            out = out*self
        return out

    def __bool__(self):
        return bool(self.a or self.b)

    def __eq__(self, other):
        other = self.coerce(other)
        return other is not NotImplemented and (self.a,self.b) == (other.a,other.b)


def ratio(x, y):
    if isinstance(x, Quadratic) or isinstance(y, Quadratic):
        return x/y
    return Fr(x,y)


class Poly:
    def __init__(self, coeff=()):
        if isinstance(coeff, (int, Fr, Quadratic)):
            coeff = [coeff]
        data = list(coeff)
        while data and data[-1] == 0:
            data.pop()
        self.data = tuple(data)

    def __getitem__(self, i):
        return self.data[i] if 0 <= i < len(self.data) else 0

    def __add__(self, other):
        if not isinstance(other, Poly):
            other = Poly(other)
        return Poly(self[i] + other[i] for i in range(max(len(self.data), len(other.data))))

    __radd__ = __add__

    def __neg__(self):
        return Poly(-a for a in self.data)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if not isinstance(other, Poly):
            return Poly(a * other for a in self.data)
        out = [0] * (len(self.data) + len(other.data))
        for i, a in enumerate(self.data):
            if a:
                for j, b in enumerate(other.data):
                    out[i+j] += a * b
        return Poly(out)

    __rmul__ = __mul__

    def __eq__(self, other):
        if not isinstance(other, Poly):
            other = Poly(other)
        return self.data == other.data

    def shift(self, c):
        """Return self(X+c)."""
        return Poly(sum(self[k] * comb(k, i) * c ** (k-i)
                        for k in range(i, len(self.data))) for i in range(len(self.data)))


def mono(i):
    return Poly([0]*i + [1])


X, X2, X4 = [mono(i) for i in (1, 2, 4)]


def lin(coeffs, basis):
    assert len(coeffs) == len(basis)
    return sum((a * b for a, b in zip(coeffs, basis)), Poly())


def divmon(f, m):
    """Quotient and remainder on division by a monic polynomial."""
    n = len(m.data)-1
    assert n >= 1 and m[n] == 1
    rem = list(f.data)
    q = [0] * max(0, len(rem)-n)
    for i in reversed(range(len(q))):
        q[i] = rem[n+i]
        for j in range(n+1):
            rem[i+j] -= q[i] * m[j]
    return Poly(q), Poly(rem[:n])


def circuit(theta):
    g, a, b, c = theta[:4]
    q4 = X2 * (X2 + g*X)
    q8 = (q4 + (a+1)*X2 + b*X) * (q4 + a*X2 + c*X)
    lo = [X, X2, q4]
    mid = lo + [q8]
    q12 = (q8 + lin(theta[4:7], lo)) * (q4 + lin(theta[7:9], lo[:2]))
    late = mid + [q12]
    w, z = lin(theta[9:13], mid), lin(theta[13:16], lo)
    q20 = (q12+w) * (q8+z)
    s, t = lin(theta[16:21], late), lin(theta[21:25], mid)
    q32 = (q20+s) * (q12+t)
    p = lin(theta[25:], [mono(0)] + late + [q20, q32])
    return p, q8, q12, q20, z, s, t


def jacobian_columns(theta, prime):
    """F(theta+p e_j)-F(theta) = p d_j F(theta) modulo p^2."""
    base = circuit(theta)[0]
    columns = []
    for j in range(33):
        shifted = list(theta)
        shifted[j] += prime
        diff = circuit(shifted)[0] - base
        assert all(a % prime == 0 for a in diff.data)
        columns.append([(diff[i] // prime) % prime for i in range(33)])
    return columns


def detmod(matrix, prime):
    a = [row[:] for row in matrix]
    n = len(a)
    det = 1
    for j in range(n):
        k = next((i for i in range(j, n) if a[i][j] % prime), None)
        if k is None:
            return 0
        if j != k:
            a[k], a[j] = a[j], a[k]
            det = -det
        pivot = a[j][j] % prime
        det = det * pivot % prime
        for i in range(j+1, n):
            scale = a[i][j] * pow(pivot, -1, prime) % prime
            for k in range(j+1, n):
                a[i][k] = (a[i][k] - scale*a[j][k]) % prime
    return det % prime


def canonical(coords):
    lo_powers = (0,1,2,4)
    c = mono(8)+lin(coords[:7], [mono(i) for i in (6,5,4,3,2,1,0)])
    d = mono(12)+lin(coords[7:17], [mono(i) for i in (10,9,8,6,5,4,3,2,1,0)])
    d += (c[3]+c[5]*(d[10]-c[6])+c[6]*(d[9]-c[5]))*mono(7)
    w = [mono(i) for i in lo_powers]
    u, v = lin(coords[18:22], w), lin(coords[22:26], w)
    return d*(c*d+coords[17]*c*c+c*u+v)+coords[26]*c+lin(coords[27:31], w)


def canonical_det_2(coords):
    base = canonical(coords)
    columns = []
    for j in range(31):
        step = list(coords)
        step[j] += 2
        diff = canonical(step)-base
        columns.append([(diff[i]//2) % 2 for i in range(31)])
    return detmod(columns, 2)


def pi(f, c, i):
    return f[i] - f[8]*c[i]


def parts(p, d):
    q, r = divmon(p, d)
    c0, b0 = divmon(q, d)
    h2, h1 = d[10]-c0[6], d[9]-c0[5]
    h = X4 + h2*X2 + h1*X
    j, m = divmon(c0*c0, d)
    delta = m[11]
    assert delta
    a = ratio(b0[11], delta)
    small = (b0[10]-a*m[10])*X2 + (b0[9]-a*m[9])*X
    kpoly = c0*h-d-a*j*h
    bpoly = b0-a*m-c0*small + a*j*small + (a**3)*j*j
    return q, r, c0, b0, h, j, m, a, small, kpoly, bpoly


def inspect_factor(p, d):
    """p,d are in the centered variable. Recover C,E,R or reject a candidate."""
    q, r = divmon(p, d)
    c0, b0 = divmon(q, d)
    h2, h1 = d[10]-c0[6], d[9]-c0[5]
    h = X4 + h2*X2 + h1*X
    assert d[7] == c0[3]+c0[5]*h2+c0[6]*h1
    assert all(r[i] == 0 for i in (11, 10, 9, 7))
    assert all(pi(r, c0, i) == 0 for i in (6, 5, 3))
    j, m = divmon(c0*c0, d)
    delta = c0[3]-c0[6]*h1-c0[5]*h2+2*h1*h2
    assert delta == m[11] and delta
    a = Fr(b0[11], delta)
    small = (b0[10]-a*m[10])*X2 + (b0[9]-a*m[9])*X
    gpoly = c0*h-d
    kpoly = gpoly-a*j*h
    bpoly = b0-a*m-c0*small + a*j*small + (a**3)*j*j
    assert bpoly[7] == 0
    assert len(kpoly.data) <= 9 and kpoly[7] == 0
    pivots = [pi(kpoly, c0, i) for i in (6,5,3)]
    i = next(i for i in (6,5,3) if pi(kpoly, c0, i))
    tau = Fr(pi(bpoly, c0, i), pi(kpoly, c0, i))
    assert all(pi(bpoly, c0, k) == tau*pi(kpoly, c0, k) for k in (6,5,3))
    t0 = bpoly[8]-tau*kpoly[8]
    l = -a*j-tau
    c = c0+l
    big_t = tau*h+small+t0
    u = big_t-2*a*l
    v = q-c*d-a*c*c-c*u
    assert all(v[k] == 0 for k in range(len(v.data)) if k not in (0,1,2,4))
    assert p == d*(c*d+a*c*c+c*u+v)+r
    return c, q, r, delta, pivots


def eliminate_bottom(p, top):
    """Complete d_2,d_1,d_0 from d_3 and the leading D-coefficients."""
    _, _, c0, _, _, j, m, a, _, k, b = parts(p, top)
    assert top[0] == top[1] == top[2] == 0 and a
    k6, k5, k3 = (pi(k, c0, i) for i in (6,5,3))
    b6, b5, b3 = (pi(b, c0, i) for i in (6,5,3))
    eta = k3-j[1]*k6-j[2]*k5
    h = X4+(top[10]-c0[6])*X2+(top[9]-c0[5])*X
    jh = j*h
    assert pi(jh,c0,3)-j[1]*pi(jh,c0,6)-j[2]*pi(jh,c0,5) == -m[11]
    assert eta
    tau = ratio(b3-j[1]*b6-j[2]*b5, eta)
    d2, d1 = ratio(b6-tau*k6, a), ratio(b5-tau*k5, a)
    provisional = top+d2*X2+d1*X
    q, r = divmon(p, provisional)
    _, b0 = divmon(q, provisional)
    d0 = ratio(r[11], b0[11])
    return provisional+d0, (m[11], a, eta, tau, b[7])


def six_equations(p, high):
    """Evaluate the six reduced rational equations at a centered target and T6.

    Returns the reconstructed D, the six residuals and (alpha,beta). An
    arithmetic error or a failed open-condition assertion denotes a chart pole.
    """
    s,t,d8,d6,d5,d4 = high
    c6,c5 = p[30]-2*s, p[29]-2*t
    d7 = Fr(p[27]-2*s*t-s*c5-t*c6-2*c5*c6,3)
    fixed = mono(12)+lin((s,t,d8,d7,d6,d5,d4),[mono(i) for i in (10,9,8,7,6,5,4)])
    def phi(z):
        return parts(p,fixed+z*mono(3))[-1][7]
    f0,f1,f2 = (phi(z) for z in (0,1,2))
    qa = Fr(f2-2*f1+f0,2)
    qb = f1-f0-qa
    z = Quadratic(0,1,-qb/qa,-f0/qa)
    abstract, _ = eliminate_bottom(p, fixed+z*mono(3))
    _, r = divmon(p,abstract)
    linear = z.coerce(r[10])
    if not linear.b:
        raise ZeroDivisionError('linear residual coefficient alpha vanishes')
    z0 = -linear.a/linear.b
    d, _ = eliminate_bottom(p, fixed+z0*mono(3))
    q, r = divmon(p,d)
    c0, _ = divmon(q,d)
    residuals = [phi(z0), r[9], r[7]]+[pi(r,c0,i) for i in (6,5,3)]
    return d, residuals, (linear.b,linear.a)


def six_top_test(p, d, verbose=False):
    top = d-d[2]*X2-d[1]*X-d[0]
    found, guard = eliminate_bottom(p, top)
    assert found == d and guard[-1] == 0
    base = top-d[3]*mono(3)
    def value(z):
        return parts(p, base+z*mono(3))[-1][7]
    v0, v1, v2 = (value(i) for i in (0,1,2))
    qa = Fr(v2-2*v1+v0, 2)
    qb = v1-v0-qa
    assert qa == Fr(-2, guard[0])
    other = -qb/qa-d[3]
    assert value(other) == 0
    alt, altguard = eliminate_bottom(p, base+other*mono(3))
    _, rem = divmon(p, alt)
    c0 = parts(p, alt)[2]
    residuals = [rem[i] for i in (10,9,7)] + [pi(rem,c0,i) for i in (6,5,3)]
    if verbose:
        print('bottom reconstruction (delta, a, eta, tau):', tuple(str(n) for n in guard[:4]))
        print('quadratic coefficients:', tuple(str(n) for n in (qa,qb,v0)))
        print('d3, companion root, companion R10:', d[3], other, residuals[0])
        print('companion (delta, a, eta):',tuple(str(n) for n in altguard[:3]))
    return residuals


def coordinate_vector(f, basis):
    """Coordinates in an increasing-degree monic basis, with exact membership check."""
    result = [0]*len(basis)
    for i in reversed(range(len(basis))):
        result[i] = f[len(basis[i].data)-1]
        f -= result[i]*basis[i]
    assert f == 0
    return result


def inverse_original(p, d, scale, g):
    """Reconstruct all 33 raw parameters from the centered p,d and two scalars."""
    h = Fr(g, 4)
    c, e20, r, delta, _ = inspect_factor(p, d)
    a = (c[6]-1)*Fr(1,2)+6*h*h
    a2 = a-6*h*h
    b2 = c[3]-a2*c[5]
    b, cpar = c[5]-b2-8*h**3+2*h*(a+1), b2-8*h**3+2*h*a
    q4 = X2*(X2+g*X)
    o = (q4+(a+1)*X2+b*X)*(q4+a*X2+cpar*X)
    h2, h1 = d[10]-c[6], d[9]-c[5]
    v2 = h2+6*h*h
    v1 = h1-8*h**3+2*h*v2
    multiplier = q4+v2*X2+v1*X
    target = d-o.shift(-h)*multiplier.shift(-h)
    v6,v5,v3 = (pi(target,c,i) for i in (6,5,3))
    y4coef = Fr(v3-h1*v6-h2*v5, -delta)
    y2coef, y1coef = v6-y4coef*(h2-c[6]), v5-y4coef*(h1-c[5])
    ucenter = y4coef*(X4-h**4)+y2coef*(X2-h**2)+y1coef*(X-h)
    lo = [X, X2, q4]
    mid = lo+[o]
    uc = coordinate_vector(ucenter.shift(h),lo)
    m = (o+lin(uc,lo))*multiplier
    late = mid+[m]
    cx, dx, ex, rx = (f.shift(h) for f in (c,d,e20,r))
    sigma, e = cx[0], dx[0]
    z = coordinate_vector(cx-o-sigma,lo)
    t = coordinate_vector(dx-m-e,mid)
    aw, v = divmon(ex-cx*dx,cx)
    raw_w = dx-m+aw
    w = coordinate_vector(raw_w-raw_w[0],mid)
    n = (m+lin(w,mid))*(cx-sigma)
    s = coordinate_vector(ex-n-ex[0],late)
    q32 = (n+lin(s,late))*(m+lin(t,mid))
    lambdas = coordinate_vector(p.shift(h)-q32,[mono(0)]+late+[n])+[1]
    return [g,a,b,cpar]+uc+[v1,v2]+w+z+s+t+[scale*l for l in lambdas]


def centered_example(theta, verbose=False):
    p, q8, q12, q20, z, s, t = circuit(theta)
    scale = theta[32]
    e = Fr(theta[31], scale)
    sigma = theta[20]
    k = Fr(theta[30], scale)-e*sigma
    h = Fr(theta[0], 4)
    normalized = (p*Fr(1, scale)).shift(-h)
    d = (q12+t+e).shift(-h)
    c6, c5 = normalized[30]-2*d[10], normalized[29]-2*d[9]
    assert 3*d[7] == normalized[27]-2*d[10]*d[9]-d[10]*c5-d[9]*c6-2*c5*c6
    cc, ee, rr, delta, pivots = inspect_factor(normalized, d)
    assert cc == (q8+z+sigma).shift(-h)
    assert ee == (q20+s+k).shift(-h)
    assert normalized == d*ee+rr
    assert inverse_original(normalized,d,scale,theta[0]) == theta
    if verbose:
        print('g, lambda7, delta, pi(K):', theta[0], scale, delta,
              tuple(str(n) for n in pivots))
    return normalized, d


def rho(f, c0):
    return [f[i] for i in (11,10,9,7)]+[pi(f,c0,i) for i in (6,5,3)]


def boundary_quadratic_check(p, d):
    """Check the three nonzero residue directions for the characteristic-two lemma."""
    top = d-d[2]*X2-d[1]*X-d[0]
    q, _ = divmon(p, top)
    c0, b = divmon(q, top)
    h1, h2 = top[9]-c0[5], top[10]-c0[6]
    assert b[11] % 2 == h1 % 2 == 1
    for u, v in ((1,0), (0,1), (1,1)):
        samples = []
        for step in range(4):
            cand = top+step*(u*X2+v*X)
            quot, rem = divmon(p, cand)
            cc, bb = divmon(quot, cand)
            assert cc == c0
            assert all((i-j) % 2 == 0 for i,j in zip(rho(bb,cc),rho(b,c0)))
            samples.append(rho(rem, cc))
        for i, coeffs in enumerate(zip(*samples)):
            v0, v1, v2, v3 = coeffs
            assert v3-3*v2+3*v1-v0 == 0
            lead = Fr(v2-2*v1+v0,2)
            if i < 3:
                expected = (0,h2*u*u+v*v,h1*u*u)[i]
                assert (lead-expected) % 2 == 0
    print('characteristic-two leading coefficients in three nonzero directions: verified')


def line_test(p, d):
    indexes = (11,10,9,7,6,5,3)
    fixed = p-lin([p[i] for i in indexes],[mono(i) for i in indexes])
    provisional = d-d[0]
    q, r = divmon(fixed, provisional)
    c0, b = divmon(q, provisional)
    slope, offset = rho(b,c0), [-v for v in rho(r,c0)]
    for scalar in (d[0], -3, Fr(5,2)):
        targets = [u+scalar*v for u,v in zip(offset,slope)]
        target = fixed+lin(targets,[mono(i) for i in indexes])
        cand = provisional+scalar
        cc, e, rr, *_ = inspect_factor(target,cand)
        assert target == cand*e+rr
    print('affine line, three exact points: verified')


def exceptional_family():
    for scalar in (0, 1, Fr(-3,2)):
        q = [0,Fr(-1,2),0,0, 0,0,Fr(1,4)+scalar, 0,0,
             0,0,-scalar*Fr(1,4),-scalar, 0,0,Fr(1,4),
             0,0,0,0,0, 0,0,-scalar*Fr(1,4),-scalar, 0,0,0,0,0,0,0,1]
        assert circuit(q)[0] == mono(32)
    print('positive-dimensional special fiber, three exact points: verified')


if __name__ == '__main__':
    theta = [0,1,-1,2, 1,0,1, 1,-1, -1,2,0,1, 1,-1,1,
             0,-1,2,1,-1, 1,0,-1,1, 0,1,2,-1,1,-1,1,1]
    print('theta:', theta)
    for prime, residue in ((5,1),(7,6),(11,9),(101,67)):
        det = detmod(jacobian_columns(theta,prime), prime)
        assert det == residue
        print('det J mod', prime, '=', det)
    centered_example(theta, verbose=True)
    noncentered = theta[:]
    noncentered[0], noncentered[32] = 3, -2
    centered_example(noncentered, verbose=True)
    generic = theta[:]
    generic[12] = 2
    p, d = centered_example(generic, verbose=True)
    residuals = six_top_test(p, d, verbose=True)
    assert residuals[0] == Fr(-37787,100)
    high = [d[i] for i in (10,9,8,6,5,4)]
    recovered, residuals, linear = six_equations(p, high)
    assert recovered == d and residuals == [0]*6 and linear == (Fr(-37787,50),0)
    assert six_equations(p+mono(3),high)[1] == [0,0,0,0,0,1]
    assert any(six_equations(p+mono(19),high)[1])
    shifted = generic[:]
    shifted[0], shifted[32] = 3, -2
    pp, dd = centered_example(shifted)
    got, errors, _ = six_equations(pp,[dd[i] for i in (10,9,8,6,5,4)])
    assert got == dd and errors == [0]*6
    print('six-equation evaluator: two solutions and two fixed-T6 perturbations verified')
    line_test(p,d)
    boundary_quadratic_check(p,d)
    exceptional_family()
    coords2 = [0,0,0,1,0,1,1, 0,0,0,1,1,1,1,1,0,0, 1,
               1,1,1,1, 0,0,0,0, 0, 0,1,0,0]
    assert canonical_det_2(coords2) == 1
    print('canonical 31 by 31 Jacobian mod 2 = 1')
