"""Exact directional and matrix checks for the hidden-slice estimate."""
from itertools import product
import sympy as sp

Q = sp.Rational


def check(case, overlap, eta):
    # Work with orthogonal coordinates in two hidden blocks.
    # The cone form itself does not use the training grid.
    w = (Q(1,2), Q(2))
    W = sp.zeros(6,2)
    for j in range(2):
        W[3*j,j] = 1/w[j]
    C = sp.Matrix([[9,overlap],[overlap,4]])
    assert C.det() >= 0
    K = sp.zeros(6,2)
    for j in range(2):
        K[3*j,j] = w[j]
        K[3*j+1,j] = case[j]*w[j]
    assert W.T*K == sp.eye(2)
    A, D = 256, 220
    rho = max(map(abs,case))
    B = 4
    assert 2*B**2+A*rho**2/4 < D < A
    assert max((K.T*K).diagonal()) <= B**2
    L = (-C).row_join(K.T).col_join(K.row_join(sp.zeros(6)))
    S = (-sp.eye(2)).row_join(A*eta/2*W.T).col_join(
        (A*eta/2*W).row_join(sp.eye(6)))
    T = sp.eye(8)+eta*L
    defect = T.T*S*T-(1-D*eta**2)*S
    # Verify strict positivity for all vectors by exact elimination.
    for _ in range(8):
        pivot = defect[0,0]
        assert pivot > 0
        defect = defect[1:,1:]-defect[1:,:1]*defect[:1,1:]/pivot
    # A nonzero overlap gives nullity at most one for each nonzero gamma.
    g = sp.Symbol("g")
    pencil = g**2*sp.eye(2)-g*C-sp.diag(*(v**2 for v in w))
    G = (-C).row_join(sp.diag(*w)).col_join(sp.diag(*w).row_join(sp.zeros(2)))
    assert sp.expand(G.charpoly(g).as_expr()-pencil.subs(g,-g).det()) == 0
    if overlap:
        assert sp.discriminant(pencil.det(),g) != 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    count = 0
    for case in product((Q(-3,2),Q(-1,5),Q(0),Q(3,2)),repeat=2):
        for cross in (0,3,-3,6,-6):
            check(case,cross,Q(1,2**22))
            count += 1
    print("PASS",count,"exact positive defects and two-unit pencils, including singular Gram matrices")
