"""Rational calculations for FULL-LINE.md. Run python -B full_line.py."""

import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from constant_poles import Lam, T, finite, ids, k, sout
from division import B, K, S, W, a, b, h, names, one, u, w, x, y
from flint import fmpq as Q
from flint import fmpq_mat as Mat
from replay_constant import HERE, PIN

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

# r is stored in the unused s0 slot. The fourth column is log K.
cols = [names.index(j) for j in ("a", "b", "L", "K", "u", "w", "g", "s0")]
rows = finite + [k]
labels = (6, 5, 3)


def diff(row, j):
    if j != cols[3]:
        return row.derivative(j)
    return K * row.derivative(j) - sum(
        B[i] * row.derivative(names.index(f"B{i}")) for i in B
    )


jac = [[diff(f, j) for j in cols] for f in rows]


def affine():
    for j, f in enumerate([k] + finite):
        assert f.derivative(ids[j]) == (one / 2 if j == 0 else one)
        assert not any(f.derivative(i) for i in ids[j + 1 :])
    for j, f in enumerate(rows):
        for i in labels:
            assert f.derivative(names.index(f"B{i}")) == int(j == 4 + labels.index(i))
        assert f.derivative(names.index("B8")) == (
            -W[labels[j - 4]] if 4 <= j <= 6 else 0
        )
    assert [-W[i].derivative(0) for i in labels] == [2, 0, 2 * (y - 3 * b)]
    assert [-W[i].derivative(1) for i in labels] == [0, 2, 2 * (x - 3 * a)]
    assert h + B[15] == (y - 3 * b) * u + (x - 3 * a) * w + k
    assert [row.derivative(cols[7]) for row in rows] == [
        0,
        0,
        0,
        0,
        -u,
        -w,
        -h - B[15],
        0,
    ]
    e = 2 * u * w
    d6, d5, d3 = W[6] * e + k * u, W[5] * e + k * w, W[3] * e + k * (h + B[15])

    def guard(i, j):
        return (e * d3 - d6 * j - d5 * i + 2 * i * j) // (u * w)

    assert guard(e * a, e * b) == 4 * T * u * w + 2 * Lam * k
    assert guard(e * (x - a) - d6, e * (y - b) - d5) == 4 * T * u * w + 2 * k * (
        k + 2 * Lam
    )
    print("Pivots, guards and cancellation of the quadratic determinant term OK")


def point(source):
    pt = [Q(0)] * len(names)
    for key, val in source.items():
        pt[names.index(key)] = Q(val)
    assert pt[cols[3]] > 0 and pt[cols[-1]] == 0
    for row, i in zip([k] + finite, ids):
        pt[i] = -row(*pt) / row.derivative(i)(*pt)
    assert not any(row(*pt) for row in rows)
    return pt, Mat([[v(*pt) for v in row] for row in jac])


def witness():
    si = (1, 1, -1, -3, -1, -1, 8, 3, 1, -3, -3, -1, -3, -1)
    src = {str(S[i]): v for i, v in enumerate(si, 1)}
    src.update(
        a=Q(1, 2),
        b=-2,
        L=Q(9, 2),
        K=Q(1, 10),
        u=11,
        w=Q(3, 2),
        g=5,
        B14=10,
        B13=-30,
        B12=-20,
    )
    d0 = point(src)[1].det()
    slope = point(dict(src, B8=1))[1].det() - d0
    assert slope == Q(-15937731660479551658689, 819200000)
    b8 = -d0 / slope
    assert b8 == Q(-9919478539190626059143422219, 408005930508276522462438400)
    pt, mat = point(dict(src, B8=b8))
    assert T(*pt) == Q(-33, 2) and u(*pt) * w(*pt) == Q(33, 2)
    assert not mat.det()
    base = Mat(mat.tolist()[:-1] + [[0] * 7 + [1]])
    assert base.det() > 0
    inverse = base.inv()
    grad = Mat([mat.tolist()[-1]]) * inverse
    assert not grad[0, 7]
    low = -grad[0, 6] / K(*pt)
    assert low == Q(374730193853911390243224000, 4453912464604165449215012381)
    v = [inverse[i, 7] for i in range(8)]
    assert v[3] < 0 and v[7] == 1
    hess = [
        sum(
            v[i] * v[j] * diff(row[i], cols[j])(*pt) for i in range(8) for j in range(8)
        )
        for row in jac
    ]
    curvature = hess[7] - sum(grad[0, i] * hess[i] for i in range(7))
    assert curvature < 0
    print("B8 =", b8, "slope =", slope)
    print("J_r positive, k' zero, k'' negative, K' negative, d(k)/d(R3) =", low)
    print("S0 circle =", sout(*pt))
    return pt


def index_check(pt):
    # Only materialize the historical dependencies of the independent index test.
    deps = (
        "shift_high",
        "joint_certificate",
        "uniform_axis",
        "real_finite_flag",
        "finite_flag",
        "shift_zero",
        "zero_pencil",
        "polar_axis",
        "linear_head",
        "linear_endpoint",
        "vertical_degree",
        "ray_index",
        "reciprocal_g",
        "g_small",
        "index_zero",
    )
    files = [
        "a_exchange/boundary_chart/model.py",
        "a_exchange/boundary_chart/polynomial.py",
    ]
    files += [f"synthesis/a_{j}.py" for j in deps]
    with TemporaryDirectory(prefix="mf25-full-line-") as work:
        base = Path(work)
        for file in files:
            dest = base / file
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(
                subprocess.check_output(
                    [
                        "git",
                        "cat-file",
                        "blob",
                        f"{PIN}:MultiplicationBudget/degree32/{file}",
                    ],
                    cwd=HERE,
                )
            )
        sys.path.insert(0, str(base / "synthesis"))
        import a_index_zero as ind

        assert Path(ind.__file__).parent == base / "synthesis"
        for obj in (
            ind.Aer,
            ind.Ber,
            ind.Mer,
            ind.pp,
            ind.dd,
            ind.bb,
            *ind.gg.eqs[2:4],
        ):
            assert not obj.degrees()[7]
        assert all(
            ind.names[7] not in obj.free_symbols
            for obj in (ind.N, ind.M, ind.F, ind.G, ind.E, ind.Y)
        )
        # S0=R4=0 for the historical indexing convention.
        old = {7: Q(0)}
        old.update({7 + i: S[i](*pt) for i in range(1, 15)})
        old.update(
            {19 + i: K(*pt) * B[i](*pt) if i in B else Q(0) for i in range(3, 16)}
        )
        terms = [-1, 5, 4, 0, -1, 0, -1, -4, -1]
        assert ind.total(old.copy()) == (0, terms)
        assert ind.ray.signed(
            [old[i] for i in range(7, 22)], ind.pp, ind.dd, ind.bb, ind.qq, 51
        ) == (3, 4, 1, 5)
        assert ind.intervals(old.copy()) == terms
        print("Sturm and rational isolation agree at the new center:", terms, "I_A = 0")


if __name__ == "__main__":
    affine()
    index_check(witness())
