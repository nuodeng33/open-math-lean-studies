"""Generate dyadic witnesses for the two boxes in Section 6.7.

Newton steps propose the centers and the row preconditioners. The integer
checks are independent of the accuracy of those proposals. The matching
Lean files must be elaborated and replayed separately.
"""
from decimal import Decimal as D, localcontext
from pathlib import Path
from hashlib import sha256
import argparse
import json

N = 55
SCALE = 1 << 224
RADIUS = 1 << (224 - 72)
SEEDS = "0bd1be2cddb6fdcc51c7d51eb537ea5a2da1fc1e9a5d99880054274dd5ecde52"


class Ball:
    __slots__ = ("c", "r")

    def __init__(self, c, r=0):
        self.c, self.r = c, r

    def __bool__(self):
        return self.c != 0 or self.r != 0

    def __add__(self, other):
        return Ball(self.c + other.c, self.r + other.r)

    def __neg__(self):
        return Ball(-self.c, self.r)

    def __mul__(self, other):
        a, b = self.c, other.c
        u, v = self.r, other.r
        q, r = divmod(a * b, SCALE)
        wide = r + abs(a) * v + abs(b) * u + u * v
        return Ball(q, (wide + SCALE - 1) // SCALE)

    def data(self):
        return [self.c, self.r]


def add(p, q):
    out = p.copy()
    for j, u in q.items():
        out[j] = u if j not in out else out[j] + u
    return out


def neg(p):
    return {j: -u for j, u in p.items()}


def mul(p, q):
    out = {}
    for i, u in p.items():
        if not u:
            continue
        for j, v in q.items():
            if v:
                t = u * v
                out[i+j] = t if i+j not in out else out[i+j] + t
    return out


class Jet:
    __slots__ = ("value", "slope")

    def __init__(self, value, slope):
        self.value, self.slope = value, slope

    def __add__(self, other):
        return Jet(add(self.value, other.value), add(self.slope, other.slope))

    def __sub__(self, other):
        return Jet(add(self.value, neg(other.value)), add(self.slope, neg(other.slope)))

    def __mul__(self, other):
        return Jet(mul(self.value, other.value),
                   add(mul(self.slope, other.value), mul(self.value, other.slope)))


def circuit(values, derivative, unit):
    def x(i):
        return Jet({i: unit}, {})

    zero = Jet({}, {})
    z = [Jet({0: v}, {0: unit} if i == derivative else {}) for i, v in enumerate(values)]
    v_q = (x(4) + (z[0] * x(3)))
    v_l = (x(5) + (z[1] * x(3)))
    v_e = (((z[1] + z[1]) - (z[0] * z[0])) - (z[2] * (z[2] + z[0])))
    v_h = (((((x(10) + ((zero - z[0]) * x(9))) + (v_e * x(8))) + (z[3] * x(7))) + (z[4] * x(6))) + (z[5] * x(3)))
    v_i = (v_h + ((((zero + (z[6] * v_l)) + (z[7] * v_q)) + (z[8] * x(2))) + (z[9] * x(1))))
    v_j = (v_q + ((zero + (z[10] * x(2))) + (z[11] * x(1))))
    v_t = (v_i * v_j)
    v_m = (v_t + (((((zero + (z[12] * v_h)) + (z[13] * v_l)) + (z[14] * v_q)) + (z[15] * x(2))) + (z[16] * x(1))))
    v_r = (v_h + ((((zero + (z[17] * v_l)) + (z[18] * v_q)) + (z[19] * x(2))) + (z[20] * x(1))))
    v_n = (((((zero + (z[21] * v_h)) + (z[22] * v_l)) + (z[23] * v_q)) + (z[24] * x(2))) + (z[25] * x(1)))
    v_k = (((((zero + (z[26] * v_h)) + (z[27] * v_l)) + (z[28] * v_q)) + (z[29] * x(2))) + (z[30] * x(1)))
    v_a = (((v_m * v_m) - (v_n * v_n)) + (z[31] * ((v_r * v_r) - (v_k * v_k))))
    v_b = ((v_m * v_r) - (v_n * v_k))
    v_f = (v_a + ((((((((zero + (z[32] * v_b)) + (z[33] * v_t)) + (z[34] * v_h)) + (z[35] * v_l)) + (z[36] * v_q)) + (z[37] * x(2))) + (z[38] * x(1))) + (z[39] * x(0))))
    v_g = (v_a + (((((((zero + (z[40] * v_b)) + (z[41] * v_t)) + (z[42] * v_h)) + (z[43] * v_l)) + (z[44] * v_q)) + (z[45] * x(2))) + (z[46] * x(1))))
    v_out = ((v_f * v_g) + ((((((((zero + (z[47] * v_b)) + (z[48] * v_t)) + (z[49] * v_h)) + (z[50] * v_l)) + (z[51] * v_q)) + (z[52] * x(2))) + (z[53] * x(1))) + (z[54] * x(0))))
    return v_out


def evaluation(values, unit, zero):
    cols = []
    for k in range(N):
        jet = circuit(values, k, unit)
        if not k:
            residual = add(jet.value, {3: -unit})
            vector = [residual.get(i, zero) for i in range(57)]
        cols.append([jet.slope.get(i, zero) for i in range(N)])
    return vector, cols


def eliminate(columns, right):
    rows = [list(r) + ys for r, ys in zip(zip(*columns), right, strict=True)]
    for j in range(N):
        i = max(range(j, N), key=lambda k: abs(rows[k][j]))
        rows[i], rows[j] = rows[j], rows[i]
        p = rows[j][j]
        if not p:
            raise ArithmeticError("singular seed")
        rows[j] = [v / p for v in rows[j]]
        for i in range(N):
            if i != j and rows[i][j]:
                c = rows[i][j]
                rows[i] = [v - c*u for v, u in zip(rows[i], rows[j], strict=True)]
    return [row[N:] for row in rows]


def proposals(seed):
    with localcontext() as ctx:
        ctx.prec = 110
        z = [D(v) / 10**17 for v in seed]
        for _ in range(4):
            vector, cols = evaluation(z, D(1), D(0))
            delta = eliminate(cols, [[f] for f in vector[:N]])
            z = [x - y[0] for x, y in zip(z, delta, strict=True)]
        _, cols = evaluation(z, D(1), D(0))
        inv = eliminate(cols, [[D(i == j) for j in range(N)] for i in range(N)])
        return [round(x * SCALE) for x in z], [[round(x * SCALE) for x in row] for row in inv]


def bound(row, col, offset):
    center = width = 0
    for i in range(N):
        center += row[i]*col[i].c
        width += abs(row[i])*col[i].r
    return abs(center-offset) + width


def verify(tag, seed):
    center, matrix = proposals(seed)
    vals = [Ball(c) for c in center]
    box = [Ball(c, RADIUS) for c in center]
    residual = add(circuit(vals, 0, Ball(SCALE)).value, {3: Ball(-SCALE)})
    res = [residual.get(i, Ball(0)) for i in range(57)]
    _, cols = evaluation(box, Ball(SCALE), Ball(0))
    sq = SCALE * SCALE
    norm = max(sum(map(abs, row)) for row in matrix)
    step = max(bound(row, res, 0) for row in matrix)
    defect = max(sum(bound(row, col, sq if i == j else 0) for j, col in enumerate(cols))
                 for i, row in enumerate(matrix))
    assert norm <= 128 * SCALE
    assert 16 * step <= RADIUS * SCALE
    assert 16 * defect <= sq
    assert all(abs(c) + RADIUS < 6 * SCALE for c in center)
    assert 2 * (center[31] - RADIUS) > SCALE
    assert center[32] - center[40] - 2*RADIUS > SCALE
    assert 2 * center[2] + center[0] > 3*RADIUS
    a, b = (26, 95) if tag == "Pos" else (-17, 17)
    for i, lo in enumerate([a, b]):
        assert lo*SCALE < 100*(center[i]-RADIUS)
        assert 100*(center[i]+RADIUS) < (lo+1)*SCALE
    print(tag, "slopes", center[0]/SCALE, center[1]/SCALE, "norm", norm/SCALE,
          "relative step", step/(RADIUS*SCALE), "defect", defect/sq, flush=True)
    return dict(center=center, matrix=matrix, step=step, norm=norm, defect=defect,
                residual=[v.data() for v in res],
                cols=[[v.data() for v in col] for col in cols])


def balls(row):
    return "[" + ", ".join("⟨%s,%s⟩" % tuple(pair) for pair in row) + "]"


def check_base(text, center, residual, first):
    for expr in ("def point : List Int := " + str(center),
                 "def res : List B224 := " + balls(residual),
                 "def col00 : List B224 := " + balls(first)):
        if text.splitlines().count(expr) != 1:
            raise ValueError("center or residual mismatch")


def check_columns(folder, tag, cols, matrix):
    for k in range(6):
        src = (folder/("Plane56"+tag+"Columns"+str(k)+".lean")).read_text(encoding="utf8")
        for j in range(9*k+1, 9*k+10):
            line = f"def col{j:02d} : List B224 := " + balls(cols[j])
            if src.splitlines().count(line) != 1:
                raise ValueError(f"wrong column {j}")
    src = (folder/("Plane56"+tag+"Matrix.lean")).read_text(encoding="utf8")
    raw = "def rawInverse : List (List Int) := [\n  " + ",\n  ".join(map(str,matrix)) + "]\n"
    if src.count(raw)!=1:
        raise ValueError("wrong preconditioner")


def main():
    if not __debug__:
        raise ValueError("run with assertions enabled")
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--columns", choices=["Pos", "Neg"], nargs="+", default=[], help="compare a complete derivative matrix for each selected sign")
    parser.add_argument("--all-columns", action="store_true", help="also compare both full derivative matrices")
    parser.add_argument("--output", type=Path, help="create a fresh directory of integer data")
    args = parser.parse_args()
    folder = here/"Lean/Ch6Upper"
    seeds = here.parent/"MultiplicationBudget/general-degree/low-plane-56-seeds.txt"
    data = seeds.read_bytes().replace(b"\r\n", b"\n")
    assert sha256(data).hexdigest() == SEEDS
    rows = [[int(v) for v in s.split()] for s in data.splitlines()]
    assert [len(v) for v in rows] == [N,N]
    if args.output:
        args.output.mkdir(parents=True, exist_ok=False)
    expected = {"Pos":"f1e7e0eec1159aa0686fda5c570f9e8bf9f11ced3d1bb435dc0cfaa2c273a04e",
                "Neg":"474b9690f6417e57f31f3144bac75694f6ba472d6d7f8091bfd4f3abef007c3f"}
    for tag, seed in zip(["Pos","Neg"], rows, strict=True):
        result = verify(tag,seed)
        blob = (json.dumps(result,sort_keys=True,separators=(",",":")) + "\n").encode()
        assert sha256(blob).hexdigest() == expected[tag]
        file = folder/("Plane56"+tag+"Base.lean")
        check_base(file.read_text(encoding="utf8"),result["center"],result["residual"],result["cols"][0])
        if args.all_columns or tag in args.columns:
            check_columns(folder,tag,result["cols"],result["matrix"])
        if args.output:
            (args.output/(tag+".json")).write_bytes(blob)
        print(tag,"reconstructed",expected[tag])


if __name__ == "__main__":
    main()
