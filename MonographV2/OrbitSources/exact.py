from higher import build, X, Matrix
from fractions import Fraction as Q
from math import lcm, prod


def coeffs(cols, ids):
    return [[int(p[j]) for p in cols] for j in ids]


def sheets():
    out = {}
    for r in [34, 56]:
        (U, V, D, E, W), variations, (a, b, c, t), Y, _, _ = build(r)
        M = U * V + D
        dM = []
        dY = []
        for i, (du, dv, dd, de, dw) in enumerate(zip(*variations)):
            dm = du * V + U * dv + dd
            if i < r // 2:
                dM.append(dm)
            dy = (dm + de) * (M - E) + (M + E) * (dm - de) + dw
            if i == b:
                dy += Y.derivative()
            if i == a and t:
                dy += X * Y.derivative() - r * Y
            if i != c:
                dY.append(dy)
        if r == 34:
            out["MeanB"] = (coeffs(dM, range(17)), -6)
            out["FullB"] = (coeffs(dY, range(34)), -228851587177512960)
        else:
            out["GapS"] = (
                coeffs(
                    [(V - U) * t for t in variations[0][:6]], [6, 9, 11, 20, 23, 25]
                ),
                1,
            )
            filt = [
                i
                for i in range(28)
                if i not in (0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 13, 14, 15, 16)
            ]
            out["RemainderS"] = (
                coeffs(
                    [
                        p % M
                        for p in [E * t for t in variations[3][28:41]]
                        + [Y.derivative()]
                    ],
                    filt,
                ),
                -12,
            )
    B = [X**i for i in (0, 1, 2, 3)] + [X**6 - 2 * X**4] + [X**i for i in (8, 9, 10)]
    U = X**10 + 2 * X**9 + 2 * X**8 - 2 * B[4] + X**3 - 8 * X**2 - 33 * X
    V = U(-X)
    cols = B + [U * p for p in B[1:7]] + [V * B[k] for k in (1, 2, 4, 5, 6)]
    out["Shift20"] = (coeffs(cols + [20 * X**19], range(20)), -378880)
    out["Missing20"] = (coeffs(cols + [V * X**3], range(20)), 0)
    U = X**16 + X**12
    V = X**16 - X**12 + X**8 - X**4 + 1
    cols = [X ** (4 * i) for i in range(5)] + [U * X ** (4 * i) for i in (1, 2, 3)]
    for r in (1, 2, 3):
        k = 1 if r == 2 else 2
        L = [X ** (4 * i + r) for i in range(4) if i != k]
        extra = L + [U * p for p in L] + [V * L[i] for i in (0, (1 if k == 1 else 2))]
        A = coeffs(extra, [4 * j + r for j in range(8)])
        det = int(Matrix(A).det())
        assert abs(det) == 2
        out["Block" + str(k)] = (A, det)
        cols += extra
    A = coeffs(cols, range(32))
    m = int(Matrix(A).det())
    assert abs(m) == 8
    out["Whole32"] = (A, m)
    assert all(Matrix(A).det() == det for A, det in out.values())
    return out


def lu(A):
    n = len(A)
    U = [list(map(Q, row)) for row in A]
    L = [[Q(int(i == j)) for j in range(n)] for i in range(n)]
    R = list(range(n))
    for i in range(n):
        if not U[i][i]:
            j = next((j for j in range(i + 1, n) if U[j][i]), None)
            if j is None:
                continue
            R[i] = j
            U[i] = [x + y for x, y in zip(U[i], U[j])]
            L[i][:i] = [x + y for x, y in zip(L[i][:i], L[j][:i])]
        for j in range(i + 1, n):
            x = U[j][i] / U[i][i]
            L[j][i] = x
            U[j] = [y - x * z for y, z in zip(U[j], U[i])]
    # Left-multiply by a lower triangular integer matrix. Each row has
    # its own denominator, so the certificate uses no common large scale.
    I = []
    J = []
    for i in range(n):
        tmp = [Q(int(i == j)) for j in range(n)]
        for k in range(i - 1, -1, -1):
            tmp[k] = -sum(tmp[j] * L[j][k] for j in range(k + 1, i + 1))
        multiplier = lcm(*(t.denominator for t in tmp))
        I.append([int(x * multiplier) for x in tmp])
        J.append([int(x * multiplier) for x in U[i]])
    TA = [
        [x + (A[R[i]][j] if i < R[i] else 0) for j, x in enumerate(row)]
        for i, row in enumerate(A)
    ]
    assert Matrix(I) * Matrix(TA) == Matrix(J)
    assert prod(J[i][i] for i in range(n)) == prod(I[i][i] for i in range(n)) * int(
        Matrix(A).det()
    )
    return R, I, J


def pack(A):
    width = 1 + max(abs(int(x)).bit_length() for row in A for x in row)
    half = 1 << (width - 1)
    words = []
    for row in A:
        w = sum((int(x) + half) << (width * j) for j, x in enumerate(row))
        assert [
            ((w >> (width * j)) % (1 << width)) - half for j in range(len(row))
        ] == list(row)
        words.append(w)
    return f"⟨{width},[\n   " + ",\n   ".join(map(str, words)) + "]⟩"


def proof(name, A, d):
    n = len(A)
    R, I, J = lu(A)
    code = f"""import OrbitHistoryCore

namespace MF25.FullOrbit.History.{name}
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option linter.style.longLine false

def source : Mat {n} {n} := columns {pack(list(zip(*A)))}

private def moves : Fin {n} → Fin {n} := !{R}
private def L : Packed := {pack(I)}
private def U : Packed := {pack(J)}

"""
    for i in range(n):
        code += f"private theorem row{i} : ∀ j : Fin {n}, (lower (n:={n}) L * tune moves source) {i} j = upper (n:={n}) U {i} j := by decide +kernel\n"
    code += "\nprivate theorem eliminate : lower L * tune moves source = upper U := by\n  ext i j\n  fin_cases i\n"
    code += "".join(f"  · exact row{i} j\n" for i in range(n))
    code += f"""
theorem determinant : source.det = {d} :=
  determinant_of_rows source moves L U ({d}) eliminate (by decide +kernel) (by decide +kernel)

#print axioms determinant
end MF25.FullOrbit.History.{name}
"""
    return code


def source_map():
    all_tables = sheets()
    files = {
        "OrbitHistory" + k + ".lean": proof(k, A, d) for k, (A, d) in all_tables.items()
    }
    keys = list(all_tables)
    complete = "".join("import OrbitHistory" + k + "\n" for k in keys)
    complete += """
/-! The printed minors for the monic affine-orbit charts, with signs retained. -/
namespace MF25.FullOrbit.History

theorem printed_determinants :
    MeanB.source.det = -6 ∧ FullB.source.det = -228851587177512960 ∧
    GapS.source.det = 1 ∧ RemainderS.source.det = -12 ∧
    Shift20.source.det = -378880 ∧ Missing20.source.det = 0 ∧
    Block1.source.det = -2 ∧ Block2.source.det = 2 ∧ Whole32.source.det = -8 :=
  ⟨MeanB.determinant,FullB.determinant,GapS.determinant,RemainderS.determinant,
    Shift20.determinant,Missing20.determinant,Block1.determinant,Block2.determinant,
    Whole32.determinant⟩

#print axioms printed_determinants
end MF25.FullOrbit.History
"""
    files["OrbitHistoryFinal.lean"] = complete
    return {k: b.encode("utf8") for k, b in files.items()}
