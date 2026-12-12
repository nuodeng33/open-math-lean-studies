"""Scaled Gram defects and high-precision near-singular normal comparisons.
No trajectory realization or infinite-time assertion is inferred here.
"""
from itertools import product
import mpmath as mp
import sympy as sp


def slice_check(eta, gram, slope):
    K = sp.zeros(6,2)
    W = sp.zeros(6,2)
    for j, w in enumerate((sp.Rational(1,2),sp.Integer(2))):
        K[3*j,j] = w
        K[3*j+1,j] = w*slope*(-1)**j
        W[3*j,j] = 1/w
    A,D = 256,220
    Q = gram
    assert Q.det() >= 0 and Q.trace() <= sp.Rational(1,2**16)
    T = (sp.eye(2)-Q).row_join(eta*K.T).col_join(
         (eta*K).row_join(sp.eye(6)))
    S = (-sp.eye(2)).row_join(A*eta/2*W.T).col_join(
         (A*eta/2*W).row_join(sp.eye(6)))
    defect = T.T*S*T-(1-D*eta**2)*S
    for _ in range(8):
        pivot = defect[0,0]
        assert pivot>0
        defect = defect[1:,1:]-defect[1:,:1]*defect[:1,1:]/pivot


def spectral(theta, eta, sigma, corr):
    theta, eta = mp.mpf(theta), mp.mpf(eta)
    v = mp.matrix([corr,mp.sqrt(1-corr*corr)])
    f = mp.matrix([-v[1],v[0]])
    G = theta*f*f.T+sigma*v*v.T
    B = mp.diag([mp.mpf(1)/2,mp.mpf(2)])
    P = mp.eye(4)
    for i,j in product(range(2),repeat=2):
        P[i,j] -= G[i,j]
        P[i+2,j] = P[i,j+2] = -eta*B[i,j]
    eig, vectors = mp.eigsy(P)
    assert 0 < eig[0] < eig[1] < 1 < eig[2] < eig[3]
    V = vectors[:,1]*mp.sign(vectors[0,1])
    assert min(V)>0
    d = 1-eig[1]
    assert eta/16 < d < 16*eta
    assert abs(mp.fdot(V[:2,:],f)) <= 16*corr*eta/theta
    assert mp.norm((G+eta**2*B*B/d)*V[:2,:]-d*V[:2,:])<mp.sqrt(mp.eps)
    q = mp.matrix([1,0,0,0])
    b = -eta*q/6
    doubled = (mp.eye(4)-P)*b
    assert mp.norm(doubled) <= theta*eta
    assert abs(mp.fdot(doubled,V)-d*mp.fdot(b,V))<mp.sqrt(mp.eps)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    count = 0
    for k,w,eps,slope,sign in product((36,100),(1,20),(0,1),(0,1,-1,sp.Rational(3,2)),(-1,1)):
        eta = sp.Rational(1,2**k)
        x = sp.Matrix([sp.Rational(sign,2**w),1])
        gram = x*x.T/2**18 + eps*eta*sp.eye(2)
        slice_check(eta,gram,slope)
        count += 1
    print("Exact scaled slice defects",count)
    mp.mp.dps = 140
    count = 0
    for a,b,s,c in product((12,18),(30,68),(0,1,4),(1,35,78)):
        eta = mp.mpf(2)**(-b)
        spectral(mp.mpf(2)**(-a),eta,s*eta,mp.mpf(2)**(-c))
        count += 1
    print("Near-singular readout and first doubling checks",count)
