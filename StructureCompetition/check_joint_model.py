from flint import fmpz_mat, fmpz_poly

X = fmpz_poly([0, 1])
E = [X**i for i in [0, 1, 2, 4]]
for k in [3, 4]:
    n = 12 * k - 4
    for branch in [1, 2]:
        z = 1
        u = k * z + (k - 1) * (z**2 + branch)
        d = -(k + 1) * z - k * (z**2 + branch)
        g = z + (k - 1) * d + k
        w = u + (g - z - (k - 1) * d) // k
        H = X**8 + u * X**6 + X**5 + w * X**3
        L = X**4 + d * X**2 - X
        T = H * L
        B = E + [H, T, H * T] + ([T**2] if k == 4 else [])
        D = T + 1 + X + 2 * X**2 + X**4 + H
        # Q independent in all coefficient rows except for z,1,g at the top.
        Q = (
            X**n
            + z * X ** (n - 2)
            + X ** (n - 3)
            + g * X ** (n - 5)
            + X**11
            + X**8
            + X**2
            + X
        )
        U = E + [H]
        fs = [f % D for f in B if f != T] + [Q * f % D for f in U]
        mat = fmpz_mat([[f[i] for f in fs] for i in range(12)])
        minor = fmpz_mat([[f[i] for f in fs] for i in range(len(fs))])
        delta = int(minor.det()) % 1009
        assert delta != 0 and mat.rank() == len(fs)
        assert T[9] == 0 and T[10] == -z - z**2 - branch
        assert (H * T ** (k - 1))[n - 5] == g
        assert (D * Q)[n + 10] == -(z**2) - branch
        print(k, branch, u, d, g, w, mat.rank(), len(fs), delta)
