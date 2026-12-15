"""SEPTIC-15. Differentiate the original map by the product rule over QQ[t,l]."""
from flint import fmpq as Q
from flint import fmpq_mat, fmpq_mpoly_ctx
from flint import fmpq_poly as P

if not __debug__:
    raise RuntimeError("Enable assertions")

C = fmpq_mpoly_ctx.get(("t", "l"))
t, l = C.gens()
X = P([0, 1])


def determinant(B):
    """Bareiss elimination over the bivariate polynomial ring."""
    n = len(B)
    prev, sgn = C.constant(1), 1
    for i in range(n - 1):
        if not B[i][i]:
            r = next(j for j in range(i + 1, n) if B[j][i])
            B[r], B[i] = B[i], B[r]
            sgn = -sgn
        c = B[i][i]
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                B[j][k] = (B[j][k] * c - B[j][i] * B[i][k]) / prev
        prev = c
    return sgn * B[-1][-1]


def parity(p):
    return (-1)**sum(x > y for i, x in enumerate(p) for y in p[i + 1:])


def jacobian(point):
    A, B, h, d, f, t6, t5, t3, a, b, o, c = point[:12]
    q, j, n4, n2, n1, r, s = point[20:27]
    V, alpha, beta = j - q*o, A - d + a, B - f + b
    assert q*alpha*beta*V

    def guard(k, m):
        return h - A*m - B*k + 2*k*m

    assert guard(a, b) and guard(d - A, f - B)
    T = X**12 + d*X**10 + f*X**9 + (h + A*f + B*d - 2*A*B)*X**7 + t6*X**6 + t5*X**5 + t3*X**3
    D = X**8 + A*X**6 + B*X**5 + h*X**3
    e = X**4 + a*X**2 + b*X
    W = [0, 1, 2, 3, 4, 5, 6, 8]
    M = (T + o*D)*e + c*T + sum(point[19-i]*X**k for i, k in enumerate(W))
    N = q*T + j*D + n4*X**4 + n2*X**2 + n1*X
    Z = N - Q(r, 2*q)
    mat = []
    for i in range(31):
        v = [int(i == j) for j in range(31)]
        dA, dB, dh, dd, df, du, dw, dm, da, db, do, dc = v[:12]
        dg = dh + dA*(f - 2*B) + dB*(d - 2*A) + A*df + B*dd
        dT = dd*X**10 + df*X**9 + dg*X**7 + du*X**6 + dw*X**5 + dm*X**3
        dD = dA*X**6 + dB*X**5 + dh*X**3
        dM = (dT + do*D + o*dD)*e + (T + o*D)*(da*X**2 + db*X) + dc*T + c*dT
        dM += sum(v[19-i]*X**k for i, k in enumerate(W))
        dN = v[20]*T + q*dT + v[21]*D + j*dD + v[22]*X**4 + v[23]*X**2 + v[24]*X
        dY = 2*M*dM - 2*N*dN + v[25]*T + r*dT + v[26]*D + s*dD
        dY += v[27]*X**4 + v[28]*X**2 + v[29]*X + v[30]
        mat.append([C.constant(dY[k]) + t*(2*dM[k]) + l*dD[k] for k in range(31)])
    J = determinant(mat)
    # Reverse polynomials. t^3 coefficient from a direct 8 by 8 determinant.
    coef = [Q(0)]*17
    for n in range(3, 17):
        coef[n] = (Z[15 - n] if n < 16 else 0) - sum(M[16-j]*coef[n-j] for j in range(1, n - 2))
    H = fmpq_mat([[2*coef[i+j] for j in W] for i in W]).det()
    assert J.total_degree() == 3
    assert J.to_dict()[3, 0] == -2**19 * q**5 * (V*alpha*beta)**2 * H
    return J


def discriminant(J):
    # disc_t = -Res(J,J_t) / [t^3] J
    d = -J.resultant(J.derivative(0), 0) / J.to_dict()[3, 0]
    c = d.to_dict()
    assert d.degrees() == (0, 6)
    p = P([c.get((0, i), 0) for i in range(7)])
    assert p.gcd(p.derivative()).degree() == 0
    a, b = p, p.derivative()
    nr = 0
    while b:
        if (a.degree() + b.degree()) % 2:
            nr += 1 if a.leading_coefficient()*b.leading_coefficient() > 0 else -1
        a, b = b, -(a % b)
    return nr, (p[6] > 0) - (p[6] < 0)


# J14 source coordinates, with four appended E inputs set to zero.
# Keys are (number of real branch values, sign of leading discriminant coefficient).
PLANES = {
    (0, 1): [0,0,1,1,-2,0,-1,-2,2,2,0,-2,-1,-1,0,-1,2,0,2,0,-1,-2,-2,1,-1,0,2],
    (0,-1): [-2,0,1,1,0,1,0,0,-2,2,1,1,2,1,0,1,0,-2,2,1,1,-2,-2,1,-1,2,1],
    (2, 1): [-2,-2,-1,-1,1,-2,1,-1,3,1,-2,3,2,-2,-2,-2,1,3,2,3,2,2,2,2,2,-2,-2],
    (2,-1): [0,-2,1,2,-2,0,1,0,0,-1,2,1,1,1,-1,1,1,2,0,-1,-1,2,1,-2,-1,1,0],
    (4, 1): [-2,-2,1,0,-1,2,-2,0,-2,-2,-1,-2,1,2,0,2,-2,2,-2,1,-1,2,-2,-2,0,-2,0],
    (4,-1): [2,2,-2,-2,1,1,1,0,1,1,2,0,0,-1,-1,-1,1,-2,2,1,-2,0,-2,2,-1,2,1],
    (6, 1): [-2,2,1,-2,0,-1,-2,2,-2,2,-1,-2,2,-2,2,2,0,-1,-2,0,2,-1,1,0,1,-2,1],
    (6,-1): [0,2,1,0,2,-1,-2,2,-1,1,-1,1,0,-1,2,-1,-2,-2,2,-2,1,1,-1,0,-2,0,0],
}


if __name__ == "__main__":
    assert parity([3,4,11,2,5,6,12,7,13,14,15,16,17,18,19,20,8,9,0,1,10,
                   21,22,23,24,25,26,27,28,29,30]) == -1
    assert parity([6,5,3,8,4,2,1,0]) == 1
    assert parity([*range(30,8,-1),7,8,6,5,3,4,2,1,0]) == -1
    E = [4, 2, 1, 0]
    assert parity([j for j in range(31) if j not in E] + E) == -1
    for key, src in PLANES.items():
        assert len(src) == 27
        J = jacobian(src + [0]*4)
        if key == (2, 1):
            assert J == 51539607552 * (
                2093285376*t**3 - 2216788992*t*t*l - 3193485548544*t*t
                - 208745664*t*l*l + 1544775953856*t*l + 287042428182528*t
                + 11482428*l**3 + 20519870363*l*l + 19980126185202*l + 2836113983704800
            )
        assert discriminant(J) == key
        print("real branch values, discriminant sign at infinity:", key)
