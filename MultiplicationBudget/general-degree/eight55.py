"""A 55-column real monic chart for eight products. Standard library only."""

from dyadic_chart import J0, J1, UNIT, Poly, linear, refine, verify

# A proposal for two deterministic dyadic Newton steps, in units of 10^-16.
SEED = [
    -9177535940627406,
    5884920430806125,
    10790572251667394,
    -13931322814964426,
    -28705087551326144,
    67803005742841288,
    -28899371987728904,
    2726826151273908,
    12971656973424,
    -1241108627287056,
    69489855070255,
    4187667417729378,
    4854896130861684,
    2722847928016389,
    6500552689869161,
    -1855335100250343,
    873771262626729,
    -2086667294537399,
    -513072571642814,
    -2877729763631200,
    2385379440543088,
    -2606100245354812,
    1947554529277635,
    1295462724700229,
    -5302638995390526,
    3678785569374718,
    -1222281125198041,
    1568209746680190,
    1315862790410722,
    -1313965103175821,
    1597088374881782,
    -676812805418018,
    -704318947419916,
    -19981185690846768,
    -54889217000142,
    -51440701830678,
    -241260455785040,
    -66899503675426,
    -59755046645700,
    -203118064371709,
    4910116387731580,
    2223127345649236,
    1398898805895942,
    612161539764504,
    102496234394887,
    83672859630462,
    483524870884723,
    -971593955046961,
    48215958463564,
    86290080724504,
    -4882853648092,
    -13350720663003,
    1372437830847,
    0,
    0,
]


def chart(z):
    t, a, c, d, b, u, v = z[:7]
    one = Poly([J1])
    X = Poly([J0, J1])
    X2 = X * X
    Q = X2 * (X2 + X * t)
    R = X * (Q + X2 * (a + t * t)) - Q * t
    H0 = (R + Q * c + X * u) * (R + Q * d + X2 * b + X * v)
    H = H0 - R * H0[5] - Q * H0[4] - X2 * H0[2]
    W = [R, Q, X2, X]
    T = (H + linear(z[7:11], W)) * (R + linear(z[11:14], W[1:]))
    V = [H, *W]
    M = T + linear(z[14:19], V)
    F = linear(z[19:24], V)
    G = linear(z[24:29], V)
    L = H + linear(z[29:33], W)
    # Algebraic expansion of the sum and difference of the two paid
    # products in EIGHT-55.md. This avoids interval subtraction of
    # identical high coefficients. These identities hold for all z.
    P = M * M + L * L - F * F - G * G
    D = M * L - F * G
    last = (P + linear(z[33:40], [D, T, *V])) * (D + linear(z[40:46], [T, *V]))
    return last + linear(z[46:55], [P, D, T, *V, one])


if __name__ == "__main__":
    center = refine(chart, [v * UNIT // 10**16 for v in SEED], 2)
    verify(chart, center, 40, 18, 160, 2)
    print("PASS")
