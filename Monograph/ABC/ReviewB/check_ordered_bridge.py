"""Exact symbolic bridge for the ordered 33-parameter B map.

Run python3 -B check_ordered_bridge.py in this directory with python-flint.
No manuscript code is imported. We work over independent rational variables,
first on the raw side, then on the affine flag side and in the eleven rows.
"""

from math import comb
from flint import fmpz_mat
from check_transfer import ctx, long_division, model, require

ROWS = (11, 10, 9, 7, 6, 5, 3)


def trim(p):
    while p and not p[-1]:
        p.pop()
    return p


def coeff(p, i):
    return p[i] if i < len(p) else 0


def add(*args):
    return trim([sum(coeff(p, i) for p in args) for i in range(max(map(len, args)))])


def times(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, c in enumerate(p):
        if c:
            for j, d in enumerate(q):
                if d:
                    out[i+j] += c*d
    return trim(out)


def scale(p, k):
    return trim([x*k for x in p])


def minus(p, q):
    return add(p, scale(q, -1))


def combine(basis, weights):
    return add(*(scale(p, a) for p, a in zip(basis, weights, strict=True)))


def decompose(p, basis):
    out = []
    for poly in reversed(basis):
        k = coeff(p, len(poly)-1)
        require(poly[-1] == 1, 'nonmonic pivot')
        out.append(k)
        p = minus(p, scale(poly, k))
    require(not p, 'outside pivot span')
    return list(reversed(out))


def translate(p, h):
    return trim([sum(p[i]*comb(i, j)*h**(i-j) for i in range(j, len(p)))
                 for j in range(len(p))])


def operands(theta):
    zero = theta[0]*0
    one = zero+1
    U = [zero, zero, zero, theta[0], one]
    basis = [[one], [zero, one], [zero, zero, one], U]
    pairs = []
    def gate(v, w):
        pairs.append((v, w))
        basis.append(times(v, w))
        return basis[-1]
    V0 = gate(add(U, [zero, theta[2], theta[1]+1]), add(U, [zero, theta[3], theta[1]]))
    Q = gate(add(V0, combine(basis[1:4], theta[4:7])),
             add(U, combine(basis[1:3], theta[7:9])))
    G = gate(add(Q, combine(basis[1:5], theta[9:13])),
             add(V0, combine(basis[1:4], theta[13:16])))
    gate(add(G, combine(basis[1:6], theta[16:21])),
         add(Q, combine(basis[1:5], theta[21:25])))
    return basis, pairs


def translation(theta, h):
    """Translate every operand, removing its new constant before multiplication."""
    basis, pairs = operands(theta)
    target = combine(basis, theta[25:])
    require(target[32] == theta[32] and target[31] == 8*theta[0]*theta[32], 'leading terms')
    g = theta[0]+4*h
    new = basis[:3]+[[0, 0, 0, g, g*0+1]]
    phi = [g]
    for (left, right), (i, j) in zip(pairs, [(3, 3), (4, 3), (5, 4), (6, 5)], strict=True):
        ls = translate(left, h)
        rs = translate(right, h)
        ls[0], rs[0] = 0, 0
        l = decompose(minus(ls, new[i]), new[1:i])
        r = decompose(minus(rs, new[j]), new[1:j])
        if i == 3:
            require(l[1]-r[1] == 1, 'quadratic difference')
            phi.extend([r[1], l[0], r[0]])
        else:
            phi.extend(l+r)
        new.append(times(ls, rs))
    phi.extend(decompose(translate(target, h), new))
    require(len(phi) == 33 and phi[-1] == theta[-1], 'readout')
    return phi


def raw_translation():
    T = ctx(tuple('w'+str(i) for i in range(33))+('h',))
    *theta, h = T.gens()
    phi = translation(theta, h)
    print('33 symbolic slots translated, readout term counts:', [len(z) for z in phi[25:]], flush=True)
    require(translation(phi, -h) == theta, 'inverse shift')
    print('Inverse raw translation passed.', flush=True)


def dictionary(C, D, alpha, U, V, beta, R):
    """The 13+8+8+2 ordering also fixes both reflection actions."""
    require(len(C) == 9 and C[8] == 1 and not C[7], 'centered octic')
    require(len(D) == 13 and D[12] == 1 and not D[11], 'centered twelfth')
    require(D[7] == C[3]+C[6]*D[9]+C[5]*D[10]-2*C[6]*C[5], 'seventh slot')
    require(all(len(P) <= 5 and not coeff(P, 3) for P in (U, V, R)), 'low positions')
    result = [C[0], C[4], D[0], D[4], D[8], alpha, coeff(U, 0), coeff(U, 4),
              coeff(V, 0), coeff(V, 4), beta, coeff(R, 0), coeff(R, 4)]
    for i in (1, 2):
        result.extend([C[4+i], C[i], D[8+i], D[4+i], D[i], coeff(U, i),
                       coeff(V, i), coeff(R, i)])
    return result+[C[3], D[3]]


def flags(z):
    zero, one = z[0]*0, z[0]*0+1
    C = [z[0], z[14], z[22], z[29], z[1], z[13], z[21], zero, one]
    d7 = C[3]+C[6]*z[15]+C[5]*z[23]-2*C[6]*C[5]
    D = [z[2], z[17], z[25], z[30], z[3], z[16], z[24], d7, z[4], z[15], z[23], zero, one]
    U, V, R = [[z[i], z[j], z[j+8], zero, z[i+1]] for i, j in ((6, 18), (8, 19), (11, 20))]
    return C, D, z[5], U, V, z[10], R


def image(z):
    C, D, alpha, U, V, beta, R = flags(z)
    E = add(D, scale(C, alpha), U)
    return add(times(D, add(times(C, E), V)), scale(C, beta), R)


def raw_to_flags(theta):
    basis, pairs = operands(theta)
    E, J = pairs[2]
    T = minus(pairs[3][0], basis[6])
    B = pairs[3][1]
    C = add(J, [theta[20]])
    D = add(B, [theta[31]])
    alpha = theta[12]-theta[24]
    lam = theta[30]-theta[31]*theta[20]
    v = add(T, scale(E, -theta[20]), [lam])
    R0 = combine(basis[:6], theta[25:31])
    resid = add(R0, scale(T, -theta[31]), scale(D, -lam))
    kappa = coeff(v, 8)
    beta = coeff(resid, 8)
    U = add(E, [kappa], scale(D, -1), scale(C, -alpha))
    V = minus(v, scale(C, kappa))
    R = minus(resid, scale(C, beta))
    z = dictionary(C, D, alpha, U, V, beta, R)
    require(image(z) == combine(basis, theta[25:]), 'raw and flag outputs')
    return z


def flags_to_scaled_raw(z):
    """Return h and h*theta, without inverting a variable in the polynomial ring."""
    C, D, alpha, U, V, beta, R = flags(z)
    k = D[10]-C[6]
    l = D[9]-C[5]
    h = C[3]+2*k*l-k*C[5]-l*C[6]
    require(bool(h), 'identically zero guard')
    z0, one = h*0, h*0+1
    a = (C[6]-1)/2
    c = C[3]-a*C[5]
    b = C[5]-c
    V0 = times([z0, b, a+1, z0, one], [z0, c, a, z0, one])
    low = [[z0, one], [z0, z0, one], [z0, z0, z0, z0, one]]
    mid = low+[V0]
    J = minus(C, [C[0]])
    j123 = decompose(minus(J, V0), low)
    W = [z0, l, k, z0, one]
    A = minus(D, times(V0, W))
    require(not coeff(A, 7), 'prefix relation')
    hm = coeff(A, 3)-k*coeff(A, 5)-l*coeff(A, 6)+2*k*l*coeff(A, 8)
    hr = h*coeff(A, 8)-hm
    hq = h*coeff(A, 6)-k*hr-C[6]*hm
    hp = h*coeff(A, 5)-l*hr-C[5]*hm
    hQ = times(add(scale(V0, h), combine(low, [hp, hq, hr])), W)
    hB = scale(minus(D, [D[0]]), h)
    end = decompose(minus(hB, hQ), mid)
    require(end[3] == hm, 'D reconstruction')
    actual = add(D, scale(C, alpha), U)
    kappa = actual[0]
    E = minus(actual, [kappa])
    first = decompose(minus(scale(E, h), hQ), mid)
    require(first[3]-end[3] == h*alpha, 'alpha')
    v = add(V, scale(C, kappa))
    lam = v[0]
    T = add(scale(E, C[0]), v, [-lam])
    finish = decompose(minus(scale(T, h), scale(hQ, C[0])), mid)
    R0 = add(scale(C, beta), R, scale(D, lam), scale(T, D[0]))
    hEnd = h*(lam+D[0]*C[0])
    final = decompose(minus(scale(R0, h), scale(hQ, lam+D[0]*C[0])), [[one]]+mid)
    theta = ([z0, h*a, h*b, h*c, hp, hq, hr, h*l, h*k]+first+[h*x for x in j123]
             +finish+[h*C[0]]+end+final+[hEnd, h*D[0], h])
    require(len(theta) == 33, 'scaled parameter list')
    # Clear h once in each operand of the fourth gate and later sums.
    recovered_J = add(V0, combine(low, j123))
    recovered_D = add(hQ, combine(mid, end), [theta[31]])
    recovered_E = add(hQ, combine(mid, first))
    recovered_T = add(combine(mid, finish), scale(hQ, C[0]))
    recovered_R0 = add(combine([[one]]+mid, final), scale(hQ, lam+D[0]*C[0]))
    require(add(recovered_J, [C[0]]) == C and recovered_D == scale(D, h)
            and recovered_E == scale(E, h) and recovered_T == scale(T, h)
            and recovered_R0 == scale(R0, h), 'raw reconstruction')
    # The forward flag formulas use only unscaled C, D, E, T, R0 and two
    # coefficients shown above. Recompute every remaining coordinate.
    check_v = add(T, scale(E, -C[0]), [lam])
    check_resid = add(R0, scale(T, -D[0]), scale(D, -lam))
    require(coeff(check_v, 8) == kappa and coeff(check_resid, 8) == beta,
            'constant absorption')
    check = dictionary(C, D, alpha, add(E, [kappa], scale(D, -1), scale(C, -alpha)),
                       minus(check_v, scale(C, kappa)), beta, minus(check_resid, scale(C, beta)))
    require(z == check, 'inverse on flags')
    return h, theta


def bridge():
    R = ctx(tuple('r'+str(i) for i in range(31)))
    theta = [R.constant(0), *R.gens(), R.constant(1)]
    z = raw_to_flags(theta)
    h, back = flags_to_scaled_raw(z)
    require(back == [h*w for w in theta], 'inverse on raw parameters')
    print('Centered raw -> flags -> centered raw, h terms:', len(h), flush=True)
    Z = ctx(tuple('z'+str(i) for i in range(31)))
    params = list(Z.gens())
    h, _ = flags_to_scaled_raw(params)
    print('Free flags -> raw after clearing h -> flags, h terms:', len(h), flush=True)
    return params


def row_inputs(Y, z):
    C, D, x, *_ = flags(z)
    Q, _ = long_division(Y, D)
    V, P = long_division(Q, D)
    W, L = long_division(D, V)
    t = D[4]
    h = V[3]-V[6]*W[1]-V[5]*W[2]+2*W[2]*W[1]
    require(P[11] == x*h and not L[7], 'high invariants')
    return (D[10], D[9], D[8], L[6], L[5], x, t, V[0]+2*t-C[0], D[0]-t*W[0],
            -P[10]/2, (V[6]*P[11]-P[9])/2)


def row_outputs(Y, variables):
    rows, V, W = model(Y, *variables)
    a, b, d, f, g, x, t, u, c, s, r = variables
    C = minus(V, [u, x*(V[5]-W[1]), x*(V[6]-W[2]), 0, x])
    A, B = V[6], V[5]
    # Recover the seventh, sixth and fifth slots by the prefix condition
    # and the two leading entries of L. Rebuild the lower slots separately.
    T = [a*0]*8+[d, b, a, a*0, a*0+1]
    WV = times(W, V)
    T[7], T[6], T[5] = WV[7], WV[6]+f, WV[5]+g
    # P[11], P[10], P[9] control T[3], T[2], T[1].
    h = V[3]-A*W[1]-B*W[2]+2*W[2]*W[1]
    for i, goal in ((3, x*h), (2, a*0), (1, A*x*h)):
        P = long_division(long_division(Y, T)[0], T)[1]
        T[i] = (P[8+i]-goal)/2
    D = add(T, scale(W, t), [c, r, s])
    Q, R = long_division(Y, D)
    last, S = long_division(Q, C)
    U = minus(minus(last, D), scale(C, x))
    beta = R[8]
    spill = [0]*12
    for i, e in zip(ROWS, rows[4:], strict=True):
        spill[i] = e
    low = minus(minus(R, scale(C, beta)), spill)
    tail = [0]*8
    for i, e in zip((7, 6, 5, 3), rows[:4], strict=True):
        tail[i] = e
    free = minus(S, tail)
    z = dictionary(C, D, x, U, free, beta, low)
    require(minus(Y, image(z)) == add(times(D, tail), spill), 'universal error formula')
    return rows, z


def incidence(params):
    Y = image(params)
    variables = row_inputs(Y, params)
    rows, back = row_outputs(Y, variables)
    require(not any(rows) and params == back, 'affine to eleven to affine')
    print('Unrestricted flag side: eleven equations and all 31 coordinates recovered.', flush=True)
    names = tuple('abdfgxtucsr')+tuple('y'+str(i) for i in range(31))
    ring = ctx(names)
    variables = ring.gens()[:11]
    Y = list(ring.gens()[11:])+[ring.constant(0), ring.constant(1)]
    rows, z = row_outputs(Y, variables)
    clean = image(z)
    require(row_inputs(clean, z) == tuple(variables), 'eleven to affine to eleven')
    print('Free 42-variable side: polynomial error identity and 11 input coordinates verified.',
          flush=True)


def stages_for(params):
    """Take successive initial forms directly on the full universal output."""
    ring = params[0].context()
    Y = image(params)
    first = [int(13 <= i < 21 or i >= 29) for i in range(31)]
    second = [int(i >= 21) for i in range(31)]
    order = [i for j in range(4) for i in range(j, 31, 4)]
    stages = [[], [], []]
    for k in order:
        data = Y[k].to_dict()
        odd = {}
        mixed = {}
        for m, coeff in data.items():
            i = sum(v*a for v, a in zip(m[:31], first, strict=True))
            j = sum(v*a for v, a in zip(m[:31], second, strict=True))
            require(i%2 == k%2, 'first parity')
            if i <= 1:
                odd[m] = coeff
                require(j%2 == k//2%2, 'second parity')
                if j <= 1:
                    mixed[m] = coeff
        stages[0].append(Y[k])
        stages[1].append(ring.from_dict(odd))
        stages[2].append(ring.from_dict(mixed))
    return stages


def jacobians(stages):
    def derivative_matrix(polys):
        # Differentiate over Q first. Evaluate over Z at z_i=i+1.
        args = tuple(range(1, 32))+(0, 0)
        mat = [[z.derivative(i)(*args) for i in range(31)] for z in polys]
        for row in mat:
            require(all(v == int(v) for v in row), 'integral sample')
        return [[int(v) for v in row] for row in mat]
    for desc, stage in zip(('F', 'G0', 'H'), stages, strict=True):
        mat = derivative_matrix(stage)
        det = int(fmpz_mat(mat).det())
        require(det % 101 == {'F': 22, 'G0': 41, 'H': 71}[desc], desc+' nonzero determinant')
        print(desc, det, 'mod 101', det%101, flush=True)
    det1 = int(fmpz_mat([row[13:21] for row in mat[8:16]]).det())
    require(det%101 == 71 and det1%101 == 47, 'quarter Jacobian')
    print('H single direction', det1, 'mod 101', det1%101, flush=True)


def shifted(z, s, t):
    out = list(z)
    offsets = [2, z[1], 3, 2*z[4], z[3], z[7], z[9], z[12]]
    for start, h in ((13, s), (21, t)):
        for j, k in enumerate(offsets):
            out[start+j] += h*k
    out[29] += t*z[13]+s*z[21]+2*s*t
    out[30] += t*z[16]+s*z[24]+2*z[4]*s*t
    return out


def double_direction():
    R = ctx(tuple('z'+str(i) for i in range(31))+('s', 't'))
    *z, s, t = R.gens()
    first, second, H = stages_for(z)
    jacobians((first, second, H))
    def evaluate(out):
        return [x.compose(*out, s, t) for x in H]
    change = shifted(z, s, t)
    require(shifted(change, -s, -t) == z, 'inverse double shift')
    swapped = z[:13]+z[21:29]+z[13:21]+z[29:]
    require(evaluate(swapped) == H[:8]+H[16:24]+H[8:16]+H[24:], 'exchange')
    shifted_H = evaluate(change)
    Y0 = H[:8]+[R.constant(1)]
    Y1, Y2, Y3 = H[8:16], H[16:24], H[24:]
    def deriv(p):
        return [i*x for i, x in enumerate(p) if i]
    expected = (H[:8]+add(Y1, scale(deriv(Y0), s))+add(Y2, scale(deriv(Y0), t))+
                add(Y3, scale(deriv(Y1), t), scale(deriv(Y2), s), scale(deriv(deriv(Y0)), s*t)))
    require(shifted_H == expected, 'universal double translation')
    require(Y1[7] == z[13]+2*z[15] and Y2[7] == z[21]+2*z[23], 'seventh labels')
    # Set both independent translation slots to zero, keeping all other
    # input variables independent. Verify the descent identity directly.
    z[13], z[21] = -2*z[15], -2*z[23]
    H = evaluate(z)
    require(not H[15] and not H[23], 'reduced directions')
    c, p, l, n, j, m = (z[i] for i in (1, 4, 15, 16, 23, 24))
    a, b, u, v, i, o, A, B, C = (H[k] for k in (7, 6, 14, 13, 22, 21, 30, 29, 28))
    U, V = n-(a-2*p)*l-u/3, m-(a-2*p)*j-i/3
    rhs = ((A+120*l*j)*((c-p)**2-3*p*p)-36*U*V
           +(30*a*c+240*a*p-54*a*a+12*b)*l*j
           +6*(a-c)*(l*i+j*u)-6*(l*o+j*v)
           +A*(-2*c*a+2*p*a-3*a*a+4*b)+3*B*(c+a)+4*u*i)
    require(6*C == rhs, 'mixed fourth output identity')
    print('Exchange, inverse translation and mixed fourth-slot identity passed.', flush=True)


if __name__ == '__main__':
    raw_translation()
    incidence(bridge())
    double_direction()
