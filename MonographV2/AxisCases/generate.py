"""Generate one signed-axis candidate from the published seed table.

Uses only integer arithmetic and Decimal. Each generated Lean module
checks the center, all columns, every row and the positive spacing.
"""
from decimal import Decimal as D, localcontext
from pathlib import Path
from hashlib import sha256
import argparse
import json

N = 55
SCALE = 1 << 224
RADIUS = 1 << (224 - 68)
SEEDS = "c11159ebb6c8871ff01952c8f9b5d26c95e451740f4f2d98565c9409a706ed9a"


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
    def linear(start, regs):
        return sum((z[start + i] * q for i, q in enumerate(regs)), zero)
    L = x(4) + linear(0, [x(2), x(1)])
    H = x(8) + linear(2, [x(6), x(5), x(4), x(3), x(2), x(1)])
    T = H * L
    V = [H, x(4), x(2), x(1)]
    M = T + linear(8,V)
    R = H + linear(12,V[1:])
    W = linear(15,V)
    K = linear(19,V)
    A = M*M - W*W + z[23]*(R*R-K*K)
    B = M*R - W*K
    old = [x(1),x(2),x(4),H,T,B,A]
    Z = (A + linear(24,old[:6])) * (B + linear(30,old[:5]))
    return (Z + linear(35,old)) * (T + linear(42,old[:4])) + linear(46,old+[Z,x(0)])


def evaluation(values, unit, zero, j, s):
    cols = []
    for k in range(N):
        jet = circuit(values, k, unit)
        if not k:
            residual = add(jet.value, {j: -unit if s > 0 else unit})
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


def proposals(seed, j, s):
    with localcontext() as ctx:
        ctx.prec = 110
        z = [D(v) / 10**17 for v in seed]
        for _ in range(4):
            vector, cols = evaluation(z, D(1), D(0), j, s)
            delta = eliminate(cols, [[f] for f in vector[:N]])
            z = [x - y[0] for x, y in zip(z, delta, strict=True)]
        _, cols = evaluation(z, D(1), D(0), j, s)
        inv = eliminate(cols, [[D(i == j) for j in range(N)] for i in range(N)])
        return [round(x * SCALE) for x in z], [[round(x * SCALE) for x in row] for row in inv]


def bound(row, col, offset):
    center = width = 0
    for i in range(N):
        center += row[i]*col[i].c
        width += abs(row[i])*col[i].r
    return abs(center-offset) + width


def entries(path):
    raw = path.read_bytes().replace(b"\r\n", b"\n")
    if sha256(raw).hexdigest() != SEEDS:
        raise ValueError("Unexpected axes-56.txt")
    rows = {}
    for line in raw.decode("ascii").splitlines():
        j, s, *z = map(int, line.split())
        tag = f"J{j:02d}{'P' if s == 1 else 'N'}"
        if tag in rows or s not in (-1,1) or len(z) != 55:
            raise ValueError(tag)
        rows[tag] = (j,s,z)
    cases = {f"J{j:02d}{s}" for j in range(6,55) for s in ("P" if j%2 else "PN")}
    if set(rows) != cases | {"J03P","J05P"}:
        raise ValueError("Missing seed")
    return {k:rows[k] for k in sorted(cases)}


def generate(j, s, seed):
    p, inv = proposals(seed, j, s)
    center = [Ball(c) for c in p]
    box = [Ball(c,RADIUS) for c in p]
    v = add(circuit(center, 0, Ball(SCALE)).value, {j:Ball(-s*SCALE)})
    errors = [v.get(i, Ball(0)) for i in range(N)]
    _, cols = evaluation(box, Ball(SCALE), Ball(0), j, s)
    norm = max(sum(map(abs, row)) for row in inv)
    step = max(bound(row,errors,0) for row in inv)
    defect = max(sum(bound(row, col, SCALE*SCALE if i == k else 0)
                     for k,col in enumerate(cols)) for i,row in enumerate(inv))
    if not (norm < 1<<256 and step < 1<<316 and defect < 1<<446 and p[23] > RADIUS):
        raise ValueError((j,s,norm,step,defect,p[23]))
    return p,inv,errors,cols,dict(j=j,s=s,norm=norm,step=step,defect=defect,kappa=p[23]-RADIUS)


def balls(vec):
    return "["+",".join("⟨%d,%d⟩" % (v.c,v.r) for v in vec)+"]"


def emit(tag,j,s,p,inv,errors,cols):
    out = [f"""module

public import AllAxes56.Core

@[expose] public section
namespace AllAxes56.{tag}
open Ch6Upper.Dyadic224 Ch6Upper.CubicLine
set_option maxRecDepth 200000
set_option maxHeartbeats 4600000
set_option exponentiation.threshold 512

def point : List Int := {p}
def residual : List B224 := {balls(errors)}

theorem length_checked : point.length = 55 := by decide +kernel
theorem spacing : (2:Int)^156 < listGetInt point 23 := by decide +kernel
theorem residual_checked : centerStep {j} ({s}) point = residual := by decide +kernel

"""]
    for k,col in enumerate(cols):
        out.append(f"""def c{k:02d} : List B224 := {balls(col)}
theorem evaluated{k:02d} : column point {k} = c{k:02d} := by decide +kernel

""")
    out.append("def jacCols : List (List B224) := ["+", ".join(f"c{i:02d}" for i in range(N))+"]\n")
    out.append("def inverse : List (List Int) := [\n  "+",\n  ".join(map(str,inv))+"]\n\n")
    out.append("""theorem derivatives (k : Fin 55) :
    column point k.val = listGetRowB224 jacCols k.val := by
  fin_cases k
""")
    for k in range(N):
        out.append(f"  · exact evaluated{k:02d}\n")
    for k in range(N):
        out.append(f"""
theorem row{k:02d} : checkWeightedRow224 {k} (listGetRowInt inverse {k}) residual
    jacCols weights invNum 1 stepNum 1 errNum 1 = true := by decide +kernel
""")
    out.append("""
theorem checked : checkWeightedCert224 55 inverse residual jacCols weights
    invNum 1 stepNum 1 errNum 1 = true := by
  unfold checkWeightedCert224
  have hlen : ((inverse.length == 55) && (residual.length == 55) && (jacCols.length == 55) &&
      (weights.length == 55) && (inverse.all (fun row => row.length == 55)) &&
      (jacCols.all (fun col => col.length == 55))) = true := by decide +kernel
  simp only [hlen, Bool.true_and, List.all_eq_true, List.mem_range]
  intro i hi
  have : i < 55 := hi
  interval_cases i
""")
    for k in range(N):
        out.append(f"  · exact row{k:02d}\n")
    out.append(f"""
theorem axis : AxisBox {j} ({s}) :=
  certified {j} ({s}) point inverse residual jacCols length_checked spacing
    residual_checked derivatives checked

#print axioms axis
end AllAxes56.{tag}
""")
    return "".join(out).encode("utf8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seeds", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("tags", nargs="+")
    args = parser.parse_args()
    cases = entries(args.seeds)
    folder = args.out/"AllAxes56"
    folder.mkdir(parents=True,exist_ok=True)
    for tag in args.tags:
        j,s,z = cases[tag]
        p,inv,errors,cols,stats = generate(j,s,z)
        raw = emit(tag,j,s,p,inv,errors,cols)
        path = folder/(tag+".lean")
        if path.exists():
            if path.read_bytes()!=raw:
                raise ValueError("Candidate changed: "+tag)
        else:
            with path.open("xb") as f:
                f.write(raw)
        print(json.dumps(dict(tag=tag,bytes=len(raw),sha256=sha256(raw).hexdigest(),
                              **stats),sort_keys=True),flush=True)


if __name__=="__main__":
    main()
