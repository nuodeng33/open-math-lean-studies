"""Finite high-precision checks for the moving readout cone and block estimates."""
from mpmath import mp

mp.dps = 100
M = mp.mpf
norm = mp.norm


def data(L):
    return [((1, p, c), 1 if c > p else -1, M(1)/L**2)
            for p in range(L+1) for c in range(1, L+1) if c != p]


def evaluate(th, m, rows, eta):
    a = th[:m, :]
    u = mp.matrix(m, 3)
    for j in range(m):
        for h in range(3):
            u[j, h] = th[m+3*j+h]
    z = mp.matrix(len(rows), m)
    for i, (x, _, _) in enumerate(rows):
        for j in range(m):
            z[i, j] = max(0, mp.fdot(x, u[j, :]))
    f = z*a
    update = mp.matrix(th)
    g = mp.matrix(m, 1)
    betas = []
    gain = mp.log(2)
    for i, (x, y, w) in enumerate(rows):
        gain -= w*mp.log(1+mp.exp(-y*f[i]))
        beta = w/(1+mp.exp(y*f[i]))
        betas.append(beta)
        for j in range(m):
            if z[i, j] > 0:
                g[j] += beta*y*z[i, j]
                for h in range(3):
                    update[m+3*j+h] += eta*beta*y*x[h]*a[j]
    update[:m, :] = a+eta*g
    return update, z, f, g, gain, betas


def line(z, m):
    eig, basis = mp.eigsy(z.T*z)
    P = max(z)
    e = mp.matrix(4*m, 1)
    e[:m, :] = basis[:, m-1]
    return e, P, mp.sqrt(max(M(0), eig[m-2]))/P


def moving(m, L, profile, eta):
    rows = data(L)
    S = M(2)**(m*L**2+17)
    # The readout with the largest activation varies across examples.
    weight = [M(1) if j == profile else M((j+1)%m)/(m+1) for j in range(m)]
    a = [M((-1)**j)/(S*(j+2)) for j in range(m)]
    raw = a[:]
    for j in range(m):
        scale = S*weight[j]
        raw.extend([scale*M("0.31")+M(".2"), -scale*M(".27")-M(".21"),
                    scale*M(".33")+M(".17")+M(j)/1000])
    x = mp.matrix(raw)
    X = evaluate(x, m, rows, eta)
    e, P, frac = line(X[1], m)
    delta = e + mp.matrix([M((-1)**h)/(8*m) for h in range(4*m)])
    delta /= 5*S
    y = x+delta
    Y = evaluate(y, m, rows, eta)
    assert all((p > 0) == (q > 0) for p, q in zip(X[1], Y[1]))
    assert frac < M("1e-9")
    assert abs(mp.fdot(delta, e)) >= norm(delta)/2
    direct = Y[0]-X[0]
    E, _, _ = line(evaluate(X[0], m, rows, eta)[1], m)
    assert abs(mp.fdot(E, e)) > M(".99999")
    assert abs(mp.fdot(direct, E)) >= norm(direct)/2
    assert norm(direct)/norm(delta) > 2**(m*L**2)*(1+eta*(2*L+1))
    assert mp.fdot(direct, e)*mp.fdot(delta, e) < 0


def block(L, eta):
    rows = data(L)
    m = 2
    th = mp.matrix(list(map(M, [".2", "-.1", "30", "8", "-4", "-8", "-3", "14"])))
    X = evaluate(th, m, rows, eta)
    start = X
    a = th[:m, :]
    masks = set()
    checks = 0
    for k in range(8):
        th = X[0]
        X = evaluate(th, m, rows, eta)
        masks.add(tuple(z > 0 for z in X[1]))
        assert mp.det(X[1].T*X[1]) > 0
        u = th[:m, :]
        concave = mp.fdot(X[3], u-a)
        dz = (X[1]-start[1])*a
        concave += mp.fsum(y*X[5][i]*dz[i] for i, (_, y, _) in enumerate(rows))
        assert X[4]-start[4] >= concave-M("1e-80")
        gap = X[4]-mp.fdot(X[3], u)
        assert -M("1e-80") <= gap <= norm(X[2])**2/8+M("1e-80")
        checks += 1
    return checks, len(masks)


if __name__ == "__main__":
    pairs = steps = masks = 0
    for L in (4, 5):
        for m in (2, 3, 4):
            for profile in range(m):
                for eta in (M(1)/1000, M(2)):
                    moving(m, L, profile, eta)
                    pairs += 1
        for eta in (M(1)/1000, M(".07"), M(".13")):
            n, c = block(L, eta)
            steps += n
            masks += c
    print(f"PASS {pairs} cone pairs, {steps} concavity and Taylor checks, "
          f"{masks} masks counted across blocks, {mp.dps}-digit arithmetic")
