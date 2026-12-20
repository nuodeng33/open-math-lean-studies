"""Direct simple roots for TAIL-TRANSVERSE.md. Python-flint, rational arithmetic."""

from flint import fmpq as Q
from flint import fmpq_mat as Mat
from flint import fmpq_mpoly_ctx

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

ring = fmpq_mpoly_ctx.get(("T0", "T1", "T2", "T3", "T4", "V", "U", "d", "J", "w", "a"))
X = list(ring.gens())
*lo, V, U, d, J, w, a = X
I = (3, *range(5, 15))
N = 11
GRID = 10**72
RAD = Q(1, 10**30)


def square(t, i):
    return sum(t[k] * t[i - k] for k in range(max(0, i - 12), min(12, i) + 1))


def system(j):
    # d=f before the signed change of scale. The final two variables are
    # independent coefficients of X^15 and X^j in the eleven equations.
    T = [*lo, V, U, 2 * d * d, J, d, d, 0, 1]
    f = [square(T, i) + (a if i == j else 0) for i in range(16)]
    f[15] += w
    p = U - d * d + d**3 - 2 * d * J
    v = V - d**3 - 2 * d * J
    h = lo[3] - d**3 + 2 * d**4 - 6 * d * d * J
    k = h - 3 * d * (p + v)
    m = 2 * p * v
    A, B, C = 2 * m * d + k * p, 2 * m * d + k * v, 6 * m * d * d + k * h

    def pivot(q, r):
        return m * C - A * r - B * q + 2 * q * r

    rows = [f[i] for i in (15, 14, 13, 12, 11, 10, 9, 7)]
    rows.extend(m * f[i] - f[8] * t for i, t in ((6, A), (5, B), (3, C)))
    guards = [d, w, a, p, v, k, pivot(-m * d, -m * d), pivot(m * d - A, m * d - B)]
    return rows, guards


def seed(j, data):
    # Seven scaled numbers store each initial guess. No test depends on
    # these being close approximations or on Newton convergence.
    G, H, u0, v0, Y, L, coeff = (Q(n, 10**8) for n in data)
    d0 = -1 / Y
    t = [Q(0)] * 3 + [
        H / Y**4,
        G / Y**4,
        v0 / Y**3,
        u0 / Y**3,
        2 * d0 * d0,
        L / Y**2,
        d0,
        d0,
        0,
        1,
    ]
    a0 = coeff / Y ** ((24 - j) // 2)
    w0 = -square(t, 15)
    for i in (14, 13, 12):
        t[i - 12] = -(square(t, i) + (a0 if i == j else 0)) / 2
    return t[:7] + [d0, t[8], w0, a0]


def verify(j, sig, data):
    rows, guards = system(j)
    assert len(rows) == len(X) == N
    deriv = [[f.derivative(i) for i in range(N)] for f in rows]

    def derivative(s):
        return Mat([[f(*s) for f in row] for row in deriv])

    s = seed(j, data)
    for _ in range(5):
        step = derivative(s).solve(Mat([[f(*s)] for f in rows])).entries()
        s = [Q(((x - z) * GRID).floor(), GRID) for x, z in zip(s, step)]
    B = derivative(s).inv()
    assert all(abs(t) < RAD / 4 for t in (B * Mat([[f(*s)] for f in rows])).entries())
    base = list(map(abs, s))
    bound = [t + RAD for t in base]

    def loss(q):
        major = ring.from_dict({powers: abs(c) for powers, c in q.terms()})
        return major(*bound) - major(*base)

    h = [sum(loss(f) for f in row) for row in deriv]
    assert all(sum(abs(B[i, k]) * h[k] for k in range(N)) < Q(1, 4) for i in range(N))
    assert all(abs(g(*s)) > loss(g) for g in guards)
    assert sig * s[-1] * s[-2] ** (j % 2) > 0
    print(j, sig, "".join("+" if g(*s) > 0 else "-" for g in guards))


# First two columns give j and the sign after setting Z15=+1.
SEEDS = [
    (3, -1, 48005853, -2682002, 12988927, -106869065, 18283411, 73408526, 21119817),
    (3, 1, -2717453, -55851114, -14364187, -36972172, 2158338, 35030354, -13772066),
    (5, -1, 10614994, 59122365, 5803422, -51735599, 16747302, 63373125, 376247854),
    (5, 1, -18720351, 127853128, 30224715, -74899777, 12821445, 65877725, -27690315),
    (6, -1, -21438813, 140302270, 31052706, -73947542, 13715398, 65278977, -11747794),
    (6, 1, -27531439, -114866270, 15721442, -123008662, -15578124, 34503950, -29259688),
    (7, -1, 7189785, -6039682, -11236589, -17104775, 16860482, 64260430, 91840369),
    (7, 1, -17475242, 135696073, 32785666, -83545076, 14540988, 66267371, -37001513),
    (8, -1, 1635967, 20064663, -5977666, -65714233, -593185, -57465783, -923795),
    (8, 1, -34077527, 117264748, 93122677, -161779154, 11635155, 81424225, 365179853),
    (9, -1, -11392720, 4218582, 894942, -85376549, 14111716, 46196564, 116368863),
    (9, 1, -17298704, 140650144, 32181206, -72900182, 11476995, 68474283, -44497409),
    (10, -1, 8143129, 26207727, 24773237, -91373781, 1536040, 12819411, -7982592),
    (10, 1, 21323934, -21536630, -27749156, -62990560, 2375487, -9115925, 43823419),
    (11, -1, -7754971, -3688560, -2059580, -90562425, 2534011, 45020210, 69123457),
    (11, 1, 19840932, 98753115, 17769945, 163105324, -3739446, 94045829, -454739357),
    (12, -1, -15064293, 110424964, 48560851, 247748651, 495305, -26250318, -30528457),
    (12, 1, 4397482, 43629533, -19056997, -190055235, 48193901, 86086418, 334928297),
    (13, -1, 22908009, -782534, 3488416, -104124015, 9668298, 71915569, 78809448),
    (13, 1, -22802031, 141574537, 49006297, -61973001, 21861973, 68270913, -142283182),
    (14, -1, 5030349, 23967530, 12373915, -105339148, -181140, -10111510, 11661315),
    (14, 1, -9122359, -83519833, 4977591, -149404152, -2904251, 31112141, -9943423),
]


if __name__ == "__main__":
    assert {(j, sig) for j, sig, *_ in SEEDS} == {
        (j, sig) for j in I for sig in (-1, 1)
    }
    for j, sig, *data in SEEDS:
        verify(j, sig, data)
    print("Both signs on all eleven axes. All Jacobians and gate guards passed.")
