"""High-precision short shooting replay. Requires mpmath and assertions."""
from itertools import product
import mpmath as mp


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def test(L, denom, r, horizon):
    eta = mp.mpf('0.001')
    C, w = 10*L, mp.mpf(1)/(denom*L*L)
    M, h = mp.root(r, 5), mp.exp(-r)
    nu, s = h*h, 8*r*h
    u1 = [(-C*r*(L-2)-(L-3)-s/2)/M, 1/M, C*r/M]
    phi = [(L-1)*(-r-s), -r, 2*r+s]
    u2 = [(M*q-y)/(M*nu) for q, y in zip(u1, phi)]
    grid = [((1, p, c), 1 if c > p else -1,
             w+((1-1/mp.mpf(denom))/L if c == L else 0))
            for p, c in product(range(L+1), range(1, L+1)) if p != c]
    masks = [[dot(row, x) > 0 for row in (u1, u2)] for x, _, _ in grid]

    def shoot(v0, length, tangent=True, audit=False):
        # The only input that is changed between trials is the initial v.
        # Derivative arrays are optional and never affect the primal update.
        a = [M, -nu*M+v0*nu*M/r]
        u = [u1[:], u2[:]]
        da, du = [0, nu*M/r], [[0]*3 for _ in range(2)]
        worst = 0
        for k in range(length):
            g, dg = [0, 0], [0, 0]
            H = [[0]*3 for _ in range(2)]
            dH = [[0]*3 for _ in range(2)]
            neg = []
            for index, (x, y, weight) in enumerate(grid):
                U = [dot(row, x) for row in u]
                assert all(val != 0 for val in U)
                mask = [val > 0 for val in U]
                assert masks[index] == mask
                if not any(mask):
                    continue
                z = [max(0, val) for val in U]
                margin = y*dot(a, z)
                if margin < 0:
                    neg.append((x, -margin*weight))
                f = 1/(1+mp.exp(margin))
                beta = weight*f
                if tangent:
                    dz = [dot(row, x) if mask[j] else 0 for j, row in enumerate(du)]
                    dm = y*(dot(da, z)+dot(a, dz))
                    dbeta = -beta*(1-f)*dm
                for j in range(2):
                    if mask[j]:
                        g[j] += y*beta*z[j]
                        if tangent:
                            dg[j] += y*(beta*dz[j]+dbeta*z[j])
                        for i in range(3):
                            H[j][i] += y*beta*x[i]
                            if tangent:
                                dH[j][i] += y*dbeta*x[i]
            if audit:
                assert len(neg) == 1 and neg[0][0] == (1, L-3, L-2)
                assert abs(r*(a[0]/M-1)) < 1
                assert abs(C*r*(a[1]+nu*a[0])/(M*nu)) < mp.mpf('.25')
                worst = max(worst, dot(g, g)/neg[0][1])
            if tangent:
                du = [[du[j][i]+eta*(da[j]*H[j][i]+a[j]*dH[j][i])
                       for i in range(3)] for j in range(2)]
                da = [da[j]+eta*dg[j] for j in range(2)]
            u = [[u[j][i]+eta*a[j]*H[j][i] for i in range(3)] for j in range(2)]
            a = [a[j]+eta*g[j] for j in range(2)]
        return (r*(a[1]+nu*a[0])/(M*nu), r*(da[1]+nu*da[0])/(M*nu), worst)

    bound = 1/mp.mpf(4*C)
    assert shoot(-bound, 1)[0] > bound and shoot(bound, 1)[0] < -bound
    v = mp.mpf(0)
    for length in range(1, horizon+1):
        for it in range(15):
            terminal, slope, _ = shoot(v, length)
            if abs(terminal) < h**4:
                break
            v -= terminal/slope
        else:
            raise AssertionError("failed to reach the requested terminal accuracy")
    terminal, _, worst = shoot(v, horizon, tangent=False, audit=True)
    assert abs(terminal) < h**4 and worst < mp.mpf('.001')
    print("L, diversity denominator, r, steps", L, denom, r, horizon,
          "max squared gradient / hinge", mp.nstr(worst, 6), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for L, denom, r, H in ((4, 1, 20, 6), (5, 5, 23, 5), (6, 50, 26, 5)):
        with mp.workdps(110+int((3*H+6)*r/2)):
            test(L, denom, r, H)
