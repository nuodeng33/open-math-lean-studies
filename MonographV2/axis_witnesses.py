"""Reconstruct the degree-56 boundary point with outward rounded dyadic balls.

Check the exact input integers in the Lean sources. The Lean evaluation of
the cubic chart and its independent kernel replay certify the equations.
"""
from math import comb
from pathlib import Path
from hashlib import sha256
from decimal import Decimal as D, localcontext
import json
from plane_witnesses import Jet, Ball, eliminate, bound, SCALE, N, balls

RADIUS = 1 << (224-68)
SEED_HASH = "f8f224929099fd6892668a2c4dcd759182bf49c5f6949e5f8b4694632812f62a"
DEN = 2*112**56


def numerator(j):
    return (2*comb(56,j)*(-3)**(56-j)*112**j +
            3*comb(55,j)*(-3)**(55-j)*112**(j+1)) - (DEN if j==3 else 0)


def circuit(values, k, unit):
    def x(i):
        return Jet({i:unit},{})
    z = [Jet({0:v},{0:unit} if i==k else {}) for i,v in enumerate(values)]
    def lin(at,basis):
        return sum((z[at+j]*b for j,b in enumerate(basis)),Jet({},{}))
    l = x(4)+lin(0,[x(2),x(1)])
    h = x(8)+lin(2,[x(6),x(5),x(4),x(3),x(2),x(1)])
    t = h*l
    v = [h,x(4),x(2),x(1)]
    m = t+lin(8,v)
    r = h+lin(12,v[1:])
    n = lin(15,v)
    w = lin(19,v)
    a = (m*m-n*n) + z[23]*(r*r-w*w)
    b = m*r-n*w
    old = [*reversed(v),t,b,a]
    f = a+lin(24,old[:6])
    g = b+lin(30,old[:5])
    out = f*g
    return (out+lin(35,old))*(t+lin(42,old[:4])) + lin(46,[*old,out,x(0)]) - x(3)


def evaluation(values,unit,zero):
    jets = [circuit(values,k,unit) for k in range(N)]
    return ([jets[0].value.get(i,zero) for i in range(N)],
            [[jet.slope.get(i,zero) for i in range(N)] for jet in jets])


def proposals(seed):
    with localcontext() as ctx:
        ctx.prec = 110
        z = [D(v)/10**17 for v in seed]
        wanted = [D(numerator(i))/DEN for i in range(N)]
        for _ in range(5):
            vals,cols = evaluation(z,D(1),D(0))
            delta = eliminate(cols,[[a-b] for a,b in zip(vals,wanted,strict=True)])
            z = [x-y[0] for x,y in zip(z,delta,strict=True)]
        _,cols = evaluation(z,D(1),D(0))
        inv = eliminate(cols,[[D(i==j) for j in range(N)] for i in range(N)])
        return [round(x*SCALE) for x in z],[[round(x*SCALE) for x in row] for row in inv]


def data(path):
    if not __debug__:
        raise ValueError("Run with assertions enabled")
    raw = path.read_bytes().replace(b"\r\n",b"\n")
    assert sha256(raw).hexdigest()==SEED_HASH
    rows = [list(map(int,row.split())) for row in raw.splitlines()]
    assert [r[0] for r in rows]==[44,56] and len(rows[1])==56
    point,inv = proposals(rows[1][1:])
    ys = circuit([Ball(a) for a in point],0,Ball(SCALE)).value
    targets = [Ball(numerator(i)*SCALE//DEN,1) for i in range(N)]
    res = [ys.get(i,Ball(0)) + -targets[i] for i in range(N)]
    _,cols = evaluation([Ball(v,RADIUS) for v in point],Ball(SCALE),Ball(0))
    norm = max(sum(map(abs,row)) for row in inv)
    step = max(bound(row,res,0) for row in inv)
    sq = SCALE*SCALE
    defect = max(sum(bound(row,col,sq if i==j else 0) for j,col in enumerate(cols))
                 for i,row in enumerate(inv))
    print("z23",point[23]/SCALE,"norm",norm/SCALE,"step",step/sq,"defect",defect/sq,flush=True)
    assert 10*(point[23]-RADIUS)>SCALE and all(abs(v)+RADIUS<80*SCALE for v in point)
    assert norm <= 512*SCALE and step*(1<<151)<=sq and defect*16<=sq
    return dict(point=point,inv=inv,res=[v.data() for v in res],
                cols=[[v.data() for v in col] for col in cols],
                norm=norm,step=step,defect=defect)


def check_inputs(folder, obj):
    def source(suffix):
        return (folder / ("Plane56Axis" + suffix + ".lean")).read_text(encoding="utf8")
    def unique(lines, text, name):
        if lines.count(text) != 1:
            raise ValueError("wrong " + name)

    base = source("Base").splitlines()
    unique(base, "def point : List Int := " + str(obj["point"]), "point")
    unique(base, "def errors : List B224 := " + balls(obj["res"]), "residual")
    unique(base, "def col00 : List B224 := " + balls(obj["cols"][0]), "column 0")
    for k in range(3):
        lines = source("Columns" + str(k)).splitlines()
        for j in range(18*k+1,18*k+19):
            line = f"def col{j:02d} : List B224 := " + balls(obj["cols"][j])
            unique(lines, line, f"column {j}")
    text = "def rawInverse : List (List Int) := [\n  " + ",\n  ".join(map(str,obj["inv"])) + "]\n"
    if source("Matrix").count(text) != 1:
        raise ValueError("wrong preconditioner")


def main():
    here = Path(__file__).resolve().parent
    obj = data(here.parent / "MultiplicationBudget/general-degree/boundary-axes-seeds.txt")
    buf = (json.dumps(obj,sort_keys=True,separators=(",",":"))+"\n").encode()
    if sha256(buf).hexdigest() != "8bf1bb556e4e118f080cd950c3e76b95951636418c96327d502a543117020f1e":
        raise ValueError("witness reconstruction changed")
    check_inputs(here / "Lean/Ch6Upper", obj)
    print("Verified degree 56, translated axis, 55 columns and all 3025 inverse entries.")


if __name__ == "__main__":
    main()
