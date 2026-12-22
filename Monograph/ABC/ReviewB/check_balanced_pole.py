"""A direct characteristic-zero proof for the balanced constant-pole chart.

The input is the full set of ordered B equations. No external solver,
archived bases, or earlier octic finiteness result is needed. Run
python3 -B check_balanced_pole.py with python-flint. All polynomials,
resultants, gcds and exact divisions are over the rationals.
"""

from check_transfer import ctx, fmpq, model, substitute, project, refined_c, require


def universal():
    names = tuple('abdfgxtucsr') + tuple('y'+str(i) for i in range(31))
    ring = ctx(names)
    a, b, d, f, g, x, t, u, c, s, r, *Y = ring.gens()
    Y += [a*0, ring.constant(1)]
    rows, V, W = model(Y, ring.constant(1), b, d, f, g, x, t, u, c, s, r)
    A, B, K, l = V[6], V[5], W[2], W[1]
    h = V[3]-A*l-B*K+2*K*l
    rows[6] -= A*rows[4]
    rows[7] -= A*rows[6]+B*rows[5]+V[4]*rows[4]
    require(rows[4].derivative(8) == -x*h, 'cx')
    require(rows[5].derivative(8) == 2*s and rows[6].derivative(8) == 2*r, 'low shifts')
    require(substitute(h, {key:0 for key in names[11:]}) == 40*b, 'prefix unit')
    require(all(y.degrees()[7] <= int(1 <= i <= 3) and y.degrees()[8] <= int(i >= 4)
                for i, y in enumerate(rows)), 'separate affine parameters')
    cut = {'x': 0, 's': 0, 'r': 0}
    forms = [substitute(rows[j+7].derivative(8)+rows[j], cut) for j in range(4)]
    require(not forms[0] and forms[1] == (u-2*t)*f and forms[2] == (u-2*t)*g,
            'polar pivots')
    require(not forms[3] % (u-2*t), 'third difference')
    # For f=g=0 use just rows 0, 1, 3 of the final system. These are the
    # original c-slopes of the sixth and fifth rows, and the unchanged S7.
    # They are independent of u and do not need a bound on c*(u-2*t).
    forward = refined_c(rows, 5, 8, 9, 10)
    for i, poly in ((0, rows[8].derivative(8)), (1, rows[9].derivative(8)), (3, rows[0])):
        require(not poly.derivative(7) and forward[i] == substitute(poly, cut),
                'unconditional rows')
    print('Full labels checked, 11 rows and 4 compensation identities.', flush=True)
    return forward


# After taking residues set b here to the square of D9, g to G/D9.
# The columns x and u now store the finite values of c*x and c*(u-2*t).
ring = ctx('bdfgtxu')
b, d, f, g, t, x, u = ring.gens()


def corner(rows):
    answer = []
    for z, e in zip(rows, (0, 1, 1, 1, 1, 1, 0, 1, 1), strict=True):
        def project_term(m):
            if any(m[11:]):
                return None
            require(m[0] == 0 and m[8:11] == (0, 0, 0), "unexpected retained variable")
            deg = m[1]+m[4]-e
            require(deg >= 0 and deg % 2 == 0, "odd normalization")
            return (deg//2,) + tuple(m[i] for i in (2, 3, 4, 6, 5, 7))
        answer.append(project(z, ring, project_term))
    return answer


def strip(poly, guards):
    require(bool(poly), 'identically zero resultant')
    for guard in guards:
        while not poly % guard:
            poly //= guard
    return poly


def eliminate(forms, index, pivot, slope, guards):
    p = forms[pivot]
    require(p.derivative(index) == slope and p.degrees()[index] == 1, 'pivot')
    return [strip(p.resultant(z, index) if z.degrees()[index] > 0 else z, guards)
            for j, z in enumerate(forms) if j != pivot]


def univariate(z, index):
    require(all(k == index or n == 0 for k, n in enumerate(z.degrees())), 'not univariate')
    require(bool(z), 'zero eliminant')
    return int(z.degrees()[index])


def no_common_root(left, right, index, desc, guards=()):
    degrees = tuple(univariate(z, index) for z in (left, right))
    require(strip(left.gcd(right), guards).is_constant(), desc)
    print(desc, degrees, 'coprime after guards', *(str(g) for g in guards), flush=True)
    return degrees


def zero_f(V):
    # The S7 equation forces d != 9/2 and 30*d^2-50*d-3 != 0 since b != 0.
    R = [substitute(z, {'f': 0}) for z in V]
    den = 2*d-9
    num = 30*d*d-50*d-3
    require(R[3] == -20*den*b-4*num and substitute(num, {'d': ring.constant(fmpq(9, 2))}) != 0,
            'guards at f=0')
    # At g=0 there is no need to bound c*(u-2*t).
    first = [substitute(R[i], {'g': 0}).resultant(R[3], 0) for i in (0, 1)]
    require(no_common_root(*first, 1, 'f=g=0') == (5, 5), 'zero corner')
    S = eliminate(R[:6], 5, 4, -40, ())
    S = eliminate(S, 4, 1, -2*g, (g,))
    S = eliminate(S, 0, 2, -20*den, (den,))
    left, right = [strip(S[0].resultant(z, 3), (den,)) for z in S[1:]]
    degrees = no_common_root(left, right, 1, 'f=0, g nonzero', (num,))
    require(degrees == (20, 34), 'f zero degrees')


def nonzero_f(V):
    # Eight of the nine equations suffice here.
    S = eliminate(V[:8], 6, 6, f, (f,))
    S = eliminate(S, 5, 4, -40, ())
    S = eliminate(S, 4, 0, -2*f, (f,))
    S = eliminate(S, 3, 2, 2*f/3, (f,))
    require(len(S) == 4 and all(z.degrees()[3:] == (0, 0, 0, 0) for z in S), 'b, d, f')
    corner_forms = [substitute(z, {'d': ring.constant(fmpq(9, 2))}) for z in S]
    cuts = [strip(corner_forms[0].resultant(z, 0), (f,)) for z in corner_forms[1:3]]
    require(no_common_root(*cuts, 2, 'f nonzero, d=9/2') == (16, 27), 'd corner')
    R = [strip(S[0].resultant(z, 0), (f, 2*d-9)) for z in S[1:]]
    require([z.degrees()[1:3] for z in R] == [(22, 16), (36, 27), (48, 34)], 'bidegrees')
    cuts = [R[0].resultant(z, 2) for z in R[1:]]
    require(no_common_root(*cuts, 1, 'f nonzero, d != 9/2') == (658, 858), 'final d')


if __name__ == '__main__':
    rows = corner(universal())
    zero_f(rows)
    nonzero_f(rows)
    print('Balanced constant-pole obstruction verified over Q.')
