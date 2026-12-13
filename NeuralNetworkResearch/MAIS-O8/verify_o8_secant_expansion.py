"""High-precision examples for two secant tests. No trajectory-limit test."""
from mpmath import mp

mp.dps = 122
dot = mp.fdot
norm = lambda x: mp.sqrt(dot(x, x))
M = mp.mpf


def evaluate(th, rows, eta, eps):
    grad = [M(0)] * 8
    vals = []
    K = J = off = Z = M(0)
    for x, y, w in rows:
        u = [dot(th[r+1:r+4], x) for r in (0, 4)]
        z, b = [max(0, t) for t in u], [int(t > 0) for t in u]
        m = y * (th[0]*z[0] + th[4]*z[1])
        beta = w / (1+mp.exp(m))
        H = beta*(1-beta/w)
        for r, k in [(0, 0), (4, 1)]:
            grad[r] += y * beta * z[k]
            for h in range(3):
                grad[r+1+h] += y * beta * th[r] * b[k] * x[h]
        K = max(K, H*z[0])
        Z = max(Z, z[1])
        J += H*z[0]**2 / (1+abs(th[0])*z[0])
        off += beta*(max(0, z[1]-eps*z[0])**2 + th[4]**2*b[1])
        vals.append((m, beta, H, z, b))
    step = [v+eta*g for v, g in zip(th, grad)]
    test = abs(grad[0])+abs(th[0])+mp.sqrt(off) <= eps*K
    return step, vals, K, J, abs(th[0])+abs(th[4])+Z, test


def run(L, diversity, eta, partner_sign, wide):
    B = 2*L+1
    rows = [((1, p, c), 1 if c > p else -1,
             diversity/L**2 + (1-diversity)*(c == L)/L)
            for p in range(L+1) for c in range(1, L+1) if p != c]
    P = M(2)**(L**2+40)
    eps = M(1)/(512*16*B)
    partner = list(map(M, [".37", "-.3", ".25"]))
    aj = M(".6") * partner_sign
    # Match g_l=0 at the first endpoint, holding the partner fixed.
    effects = [aj*max(0, dot(partner, x)) for x, y, w in rows]
    lo, hi = M(-64), M(64)
    for _ in range(210):
        t = (lo+hi)/2
        g = mp.fsum(y*w/(1+mp.exp(y*(t+v)))
                    for (x, y, w), v in zip(rows, effects))
        if g > 0:
            lo = t
        else:
            hi = t
    a = [t/P, P, M(0), M(0), aj] + partner
    d = (7+abs(t) if wide else eps/1000)/P
    change = [d, d/5, -d/6, d/9, -d/3, d/11, d/7, -d/4]
    b = [v+dv for v, dv in zip(a, change)]
    assert norm(change[1:]) <= d
    mid = [(v+w)/2 for v, w in zip(a, b)]
    A = evaluate(a, rows, eta, eps)
    D = evaluate(b, rows, eta, eps)
    assert A[-1] and D[-1] == (not wide)
    diff = [w-v for v, w in zip(A[0], D[0])]
    sec = change.copy()
    lam = trace = M(0)
    for (x, y, w), i, j in zip(rows, A[1], D[1]):
        assert i[-1] == j[-1]
        bits = i[-1]
        dm = j[0]-i[0]
        k = (i[1]-j[1])/dm if dm else i[2]
        assert k >= max(i[2], j[2])/(mp.e*(1+abs(dm)))
        q, hess_times_delta = [], []
        for r, gate in zip([0, 4], bits):
            q.extend([y*gate*dot(mid[r+1:r+4], x)] +
                     [y*gate*mid[r]*v for v in x])
            hess_times_delta.extend([y*gate*dot(change[r+1:r+4], x)] +
                                    [y*gate*change[r]*v for v in x])
        proj = dot(q, change)
        assert abs(dm-proj) < M("1e-80")
        lam += k*q[0]**2
        trace += k*dot(q[1:], q[1:])
        for h in range(8):
            sec[h] += eta*((i[1]+j[1])/2*hess_times_delta[h]-k*proj*q[h])
    assert all(abs(s-v) < M("1e-77")*max(1, abs(v)) for s, v in zip(sec, diff))
    assert trace*64**2 <= lam
    assert diff[0] <= -eta*lam*d/2 and norm(diff[1:]) <= eta*lam*d/4
    assert eta*lam/2 > 2**(2*L**2+1)*(1+2*eta*B)
    star = A if abs(a[0]) >= abs(b[0]) else D
    c3 = 12*B
    c4 = 4*B+4*c3+2
    assert lam >= (star[3]-c4**2*star[4]**2)/(16*mp.e) > 0
    assert trace <= 2*c3**2*star[4]**2
    if not wide:
        K = max(A[2], D[2])
        assert min(A[2], D[2]) >= (1-2*B*eps)*K/mp.e
        assert lam >= K**2/(4*mp.e)
        assert eta*K**2/(4*mp.e) >= 8*2**(2*L**2)*(1+2*eta*B)


if __name__ == "__main__":
    count = 0
    for L in (4, 5, 7):
        for diversity in (M(1), M(1)/5):
            for eta in (M(1)/1000, M(2)):
                for sign in (-1, 1):
                    for wide in (False, True):
                        run(L, diversity, eta, sign, wide)
                        count += 1
    print(f"PASS {count} simultaneous update pairs, {mp.dps}-digit arithmetic")
