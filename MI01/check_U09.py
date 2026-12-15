#!/usr/bin/env python3
"""Exact Gaussian integer checks of U09 spin flip and its non-paired example."""
from sympy import Matrix as M, I, diag, eye, zeros

J = M([[0, -1], [1, 0]])


def sharp(A):
    return J*A.conjugate()*J.H


def quat(a, b):
    U = M([[a, -b.conjugate()], [b, a.conjugate()]])
    assert sharp(U) == U
    assert U.det().is_positive and (U*U.H).expand() == U.det()*eye(2)
    return U


def test_spin():
    U = quat(1+I, 2-I)
    V = quat(-3+I, 1+4*I)
    for a, b in ((0, 0), (3, 0), (2, 1), (13, 12), (5, 5)):
        for phase in ((1, I) if b == 0 else (1, -1)):
            A = (phase*U*diag(a, b)*V.H).expand()
            W = sharp(A)
            assert sharp(W) == A
            assert (A*W.H).expand() == A.det()*eye(2)
            for sign in (-1, 1):
                X = A+sign*W
                assert (X*X.H).expand() == U.det()*V.det()*(a+sign*b)**2*eye(2)


def test_witness():
    A = diag(2, 1)
    R = M([[3, -4], [4, 3]])
    B, C, D = J*A, A*J, 2*R*A
    T = A.row_join(B).col_join(C.row_join(D))
    for X, u in zip((A, B, C, D), (1, 1, 1, 10)):
        assert (X*X.H).eigenvals() == {u*u: 1, 4*u*u: 1}
    for L, R in ((A*A.H, B*B.H), (A.H*A, C.H*C)):
        assert L*R.trace() != R*L.trace()
    for Q, a in ((T*T.H, 16416), (T.H*T, -87264)):
        Y, K = Q[2:, 2:], Q[:2, 2:]
        assert Y*K.H*K-K.H*K*Y == M([[0, a], [-a, 0]])
    T2 = diag(J, J)*T.conjugate()*diag(J, J).H
    assert (T*T.H).charpoly().as_expr() == (T2*T2.H).charpoly().as_expr()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    test_spin()
    test_witness()
    print("PASS: exact Gaussian integer spin identities and the non-paired witness.")
    print("Checks local identities only; no numerical substitute for Hanner or the theorem.")

