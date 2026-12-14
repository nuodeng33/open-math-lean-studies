"""J44AI guard audit. python-flint 0.9.0. No assertion of a joint gap."""
from flint import fmpq as Q, fmpq_poly as P, fmpq_mat

X = P([0, 1])
L = X**4 + X**2 + 2*X
Z = X**4 + X


def res(f, g):
    return (f % g)[g.degree()-1]


def in_E(f):
    return all(not f[i] for i in range(f.degree()+1) if i not in (0, 1, 2, 4))


def data(h, K, S, C):
    # A=1, B=3, k=1, l=2, u=v=d=r=s=1.
    H = X**8 + X**6 + 3*X**5 + (1+h)*X**3
    D = H + L + 2
    M = D*L - Q(3, 2)*L**2 + 3*D + X**4 - 5*X**2 + 4*X + 11
    Y = D*(M**2 - K*D**2 - 2*D*S + C) + 3*M
    assert Y[30] == 5 and Y[29] == 13
    assert 1+h == (15-Y[29]-3*Y[30])/2 + Y[27]/3 - Y[30]*Y[29]/6
    assert res(Y, (H*L)**2) == 6*h
    delta = Y-H**3*(L+3)**2
    K0 = -res(delta, H**2*L)/h
    assert delta.degree() <= 24 and not delta[23] and K0 > K >= 0
    assert h*(1+4*(K0-K)/3) == 2
    R = Y//D + K*D**2 - M**2
    assert R.degree() <= 10 and R[10] == -2*S[2] and R[9] == -2*S[1]
    assert not (R[7]-3*R[10]-R[9])
    assert res(Y, D) == res(Y*(Z+h*X), D) == res(Y*(X**2-X), D) == 0
    return H, D, M, Y


def interior():
    # J=0 is transverse in the interior, but F is NOT zero.
    h = Q(5, 8)
    H, D, M, Y = data(h, 1, P(), 5*X**6-7*X**5+11*X**3)
    T = Y//D
    B0 = T + D**2 - M**2
    assert B0.degree() == 6
    star = (2*B0[6]+B0[5]-B0[3])/h
    assert ((B0[6]-star)**2+(B0[5]-star)**2)/4 == Q(4381, 50)
    # Differentiate at fixed Y in (A,B,D4,D2,D1,c,K). Equations:
    # R11, R7-B R10-A R9, I7, both AF(9) tangents, x, y.
    rows = []
    for i in range(7):
        a, b, j, k, l, c, g = [Q(int(i == t)) for t in range(7)]
        dl = -3*(a*X**2+b*X)/2
        dz = a*X**2+b*X-dl
        dc = a                      # derivative of chi
        dh = dc-2*a-b-dl[1]-3*dl[2]+2*(2*dl[2]+dl[1])
        dh0 = a*X**6+b*X**5+dc*X**3
        dD = dh0+j*X**4+k*X**2+l*X+c
        den = (H*L)**2
        dden = 2*H*L*(dh0*L+H*dl)
        da = (-res((Y//den)*dden, den)-6*dh)/(2*h)
        for t in (4, 2, 1):
            f = 3*H**2*dh0*(L+3)**2+2*H**3*(L+3)*(dl+da)
            dh0 -= (f[24+t]/3)*X**t
        dw = dD-dh0-c
        dd = dw[4]
        dr, ds = dw[2]-dz[2], dw[1]-dz[1]-dd
        df = -(T*dD//D)+g*D**2+2*D*dD
        dm = df//(2*M)
        dR = df-2*M*dm
        dx = -dR[10]/2+3*(dr+4*a-dd)/2
        dy = -dR[9]/2+3*(ds+4*b-dd)/2

        def low(v, dv):
            return res(Y*dv-(Y*v//D)*dD, D)

        rows.append([dR[11], dR[7]-3*dR[10]-dR[9], res(-T*dD, D),
                     low(Z+h*X, dr*Z+dz+(dh+h*dd)*X),
                     low(X**2-X, dr*X**2-ds*X), dx, dy])
    det = fmpq_mat(rows).det()
    assert det == Q(-295069187726690122523887, 351843720888320)
    print("Interior J=0, F=4381i/50; Jacobian determinant:", det)


def limits():
    # Three K=0 equalities in table order. The last requires t != 0.
    for index, (S, C) in enumerate([(X**2, 5*X**6+11*X**3),
                                    (X, -7*X**5+11*X**3),
                                    (X**2+X, 5*X**6-7*X**5+11*X**3)]):
        h = Q(1, 2) if index == 2 else Q(5, 8)
        H, D, M, Y = data(h, 0, S, C)
        m = -2 if index == 2 else 0
        M += m
        U = m*L+S
        W = U**2-m*m*D
        assert in_E(W)
        G = (Y-3*M)//D-M**2+2*D*U
        kappa = G[8]
        G -= kappa*D
        t = 0
        if index == 0:
            n = -G[6]*X**4/2-G[3]*X/2
        elif index == 1:
            n = -G[5]*X**4/2-G[3]*X**2/2
        else:
            n = G[6]*X**2/4+G[5]*X/4
            t = (G+2*U*n)[3]/4
            assert t == 1
        V = G+2*U*n-m*m*t*X**3
        E = (Y-3*M) % D
        assert in_E(V) and in_E(E)
        # After pole cancellation every coefficient is polynomial in q^2.
        assert D*(M**2-2*U*(D+n)+m*m*t*X**3+kappa*D+V)+3*M+E == Y
        for e in (5, 10, 15, 20):
            q = Q(1, 2**e)
            Dq, Mq = D+q*q*t*X**3, M+q*q*t*X**7
            Nq = q*Dq+U/q+q*n
            assert Mq[7] == Dq[3]+Mq[9]+3*Mq[10]-6
            Yq = Dq*(Mq**2-Nq**2+(kappa+m*m/q**2)*Dq+V+W/q**2)+3*Mq+E
            assert Yq.degree() == 32
            assert max(abs((Yq-Y)[j]) for j in range(33)) < 10**6*q*q
        print("Zero-face case", index+1, "exact constant term and four lifts: OK")


interior()
limits()
