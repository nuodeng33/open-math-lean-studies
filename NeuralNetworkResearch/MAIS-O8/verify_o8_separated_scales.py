"""High-precision finite spectral checks for SEPARATED-PAIR-SCALES.md.
Run with mpmath. These matrices test the algebra, not network orbits.
"""
from itertools import product
import mpmath as mp


def outer(a,b):
    return a*b.T


def check(gap, power, weak, fast):
    theta = mp.mpf(1)/2**power if power > 0 else mp.mpf(1)-mp.mpf(power)/4
    sigma = theta/2**gap
    eta = sigma/2**12
    c = mp.mpf(1)/2**weak
    v = mp.matrix([c, mp.sqrt(1-c*c)])
    Q = sigma*mp.eye(2)+(theta-sigma)*outer(v,v)
    B = mp.diag([mp.mpf(1)/3,mp.mpf(5)/7])
    if not fast:
        Q[0,1] *= -1
        Q[1,0] *= -1
    P = mp.eye(4)
    for i,j in product(range(2),repeat=2):
        P[i,j] -= Q[i,j]
        P[i,j+2] = P[i+2,j] = -eta*B[i,j]
    eigen, basis = mp.eigsy(P)
    assert -1 < eigen[0] < eigen[1] < 1 < eigen[2] < eigen[3]
    i = 0 if fast else 1
    lam = theta if fast else sigma
    drop = 1-eigen[i]
    assert lam <= drop <= lam+eta**2/lam
    vec = basis[:,i]
    if vec[0] < 0:
        vec = -vec
    assert min(vec)>0
    reduced = Q+eta**2*B*B/drop
    assert mp.norm(reduced*vec[:2,:]-drop*vec[:2,:]) < mp.eps**mp.mpf("0.9")
    initial = P.copy()
    N = 1
    a = b = mp.matrix([-eta/7,0,0,0])
    d = mp.mpf(1)
    total = far = 0
    while N*lam <= mp.mpf(1)/64:
        # Independent eigendecomposition of each doubled readout block.
        eig, vectors = mp.eigsy(P)
        val = (1-drop)**N
        sel = min(range(4), key=lambda j: abs(eig[j]-val))
        vN = vectors[:,sel]
        assert abs(eig[sel]-val)<4*N*eta**2
        assert min(abs(eig[j]-eig[sel]) for j in range(4) if j!=sel) >= N*lam/3
        assert mp.norm(P-initial**N)+abs(d-1)<4*N*eta**2
        assert mp.norm(b)<eta
        assert d-eig[sel] > N*lam/2
        translation = mp.fabs(mp.fdot(b,vN))
        assert translation>mp.sqrt(mp.eps)
        start = mp.matrix([1,2,3,4])
        nxt = (d*mp.eye(4)-P)*b
        assert mp.fabs(mp.fdot(nxt,start)-d*mp.fdot(b,start)
                       +mp.fdot(b,P*start)) < mp.sqrt(mp.eps)
        P,a,b,d = P*P-outer(a,b),(P-d*mp.eye(4))*a,nxt,d*d-mp.fdot(a,b)
        total += 1
        far += N*theta>1
        N *= 2
    return total,far


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    mp.mp.dps = 320
    cases = [check(*args) for args in product((2,12,20),(8,10),(1,40),(True,False))]
    for args in product((12,20),(0,-1,-3),(1,40),(False,)):
        cases.append(check(*args))
    print("Spectral cases",len(cases),"product levels",sum(i for i,j in cases),
          "N theta above one",sum(j for i,j in cases))
