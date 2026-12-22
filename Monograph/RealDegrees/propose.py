"""Propose unnormalised product charts. Lean verifies the full boxes from these data."""
from fractions import Fraction as Q
import json
from pathlib import Path


def raw(rec):
    _, r, word, active, weights = rec
    W = {1: [Q(0), Q(1)]}
    basis = {1: [Q(1)]}
    it = iter(Q(t, 1 << 128) for t in weights)
    out = []
    def axpy(h, c, g):
        for j, v in enumerate(g):
            h[j] += c * v

    def lin(h):
        u, v = W[h].copy(), basis[h].copy()
        for i in W:
            if i < h:
                c = next(it)
                axpy(u, c, W[i])
                axpy(v, c, basis[i])
        assert u[h] == v[-1] == 1
        out.extend(v[:-1])
        return u

    for a, b in word:
        F, G = lin(a), lin(b)
        P = [Q(0)] * (a+b+1)
        for i, x in enumerate(F):
            for j, y in enumerate(G):
                P[i+j] += x*y
        C = [Q(0)] * len(W) + [Q(1)]
        for j in W:
            c = -P[j]
            axpy(P, c, W[j])
            axpy(C, c, basis[j])
        assert all(P[j] == 0 for j in W)
        W[a+b] = P
        basis[a+b] = C
    assert next(it, None) is None
    out += [Q(0)] + basis[r]
    return [round(x*S) for x in out]


S = 1 << 80
ZERO = (0, 0)
ONE = (S, S)


def plus(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[1], -a[0]


def mul(a, b):
    if a == ZERO or b == ZERO:
        return ZERO
    if a == ONE:
        return b
    if b == ONE:
        return a
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return min(p) // S, -(-max(p) // S)


def mag(a):
    return max(abs(z) for z in a)


def pairmul(a, b):
    return (mul(a[0], b[0]), plus(mul(a[0], b[1]), mul(a[1], b[0])))


def addto(f, g):
    return plus(f[0], g[0]), plus(f[1], g[1])


def shift(f, g, c):
    assert len(g) <= len(f)
    for i, v in enumerate(g):
        f[i] = addto(f[i], pairmul(c, v))


def coeffs(word, box, slot):
    zero = (ZERO, ZERO)
    one = (ONE, ZERO)
    W = {1: [zero, one]}
    moving = 0

    def lin(head):
        nonlocal moving
        h = W[head].copy()
        for d, h0 in W.items():
            if d < head:
                shift(h, h0, (box[moving], ONE if moving == slot else ZERO))
                moving += 1
        return h

    for a, b in word:
        F, G = lin(a), lin(b)
        p = [zero] * (a + b + 1)
        for j, v in enumerate(F):
            for k, w in enumerate(G):
                p[j+k] = addto(p[j+k], pairmul(v, w))
        W[a+b] = p
    q = [zero] * len(p)
    for h in [[one], *W.values()]:
        shift(q, h, (box[moving], ONE if moving == slot else ZERO))
        moving += 1
    assert moving == len(box)
    return q


def preconditioner(columns):
    n = len(columns)
    mat = [
        [Q(c[j][0] + c[j][1], 2 * S) for c in columns]
        + [Q(i == j) for i in range(n)]
        for j in range(n)
    ]
    for j in range(n):
        i = max(range(j, n), key=lambda i: abs(mat[i][j]))
        mat[j], mat[i] = mat[i], mat[j]
        mat[j] = [v / mat[j][j] for v in mat[j]]
        for i in range(n):
            if i != j:
                mat[i] = [a - mat[i][j] * b for a, b in zip(mat[i], mat[j])]
    return [[(round(S * u),) * 2 for u in row[n:]] for row in mat]


def dot(r, c):
    q = ZERO
    for u, v in zip(r, c, strict=True):
        q = plus(q, mul(u, v))
    return q


def active_set(columns, n):
    # Exact rational column elimination with maximal absolute pivots.
    arr = [[Q(x+y, 2*S) for x,y in c] for c in columns]
    used, piv = [], set()
    for _ in range(n):
        _,j,k = max((abs(z),j,k) for j,c in enumerate(arr) if j not in used
                     for k,z in enumerate(c) if k not in piv)
        used.append(j)
        piv.add(k)
        u = [x / arr[j][k] for x in arr[j]]
        for i,c in enumerate(arr):
            if i not in used:
                arr[i] = [v-c[k]*w for v,w in zip(c,u)]
    return sorted(used)


def test(rec):
    m,r,word,_,_ = rec
    mid = raw(rec)
    center = [(c,c) for c in mid]
    vals = [v for v,_ in coeffs(word,center,-1)]
    residual = vals[:-1]+[plus(vals[-1],neg(ONE))]
    J = [[d for v,d in coeffs(word,center,j)] for j in range(len(mid))]
    active = active_set(J, r+1)
    R = preconditioner([J[j] for j in active])
    step = max(mag(dot(r0, residual)) for r0 in R)
    rows = max(sum(mag(u) for u in row) for row in R)
    rho = 1 << 28
    box = [(c-rho,c+rho) if j in active else (c,c) for j,c in enumerate(mid)]
    cols = [[d for v,d in coeffs(word,box,j)] for j in active]
    gap = max(sum(mag(plus(neg(dot(r0, c)), ONE if i == j else ZERO))
                  for j,c in enumerate(cols)) for i,r0 in enumerate(R))
    assert 4*gap <= S and step <= 2**20 and rows <= S*2**18
    print(m, r, "exponents for the bounds", rows.bit_length()-80, step.bit_length()-80, gap.bit_length()-80, flush=True)
    return mid, vals, active, R, rho, cols, (step,rows,gap)


def vector(xs):
    return "![" + ",".join(map(str,xs)) + "]"


def cell(v):
    if v == ZERO:
        return "0"
    if v == ONE:
        return "1"
    if v[0] == v[1]:
        return "I.point (" + str(v[0]) + ")"
    return f"⟨{v[0]},{v[1]}⟩"


def code(word):
    terms = []
    indices = [1,0]
    k = 0
    def form(h):
        nonlocal k
        terms = []
        for d in sorted(indices):
            if d == h:
                terms.append(f"({indices.index(d)},none)")
            elif h is None or (d and d < h):
                terms.append(f"({indices.index(d)},some {k})")
                k += 1
        return "[" + ",".join(terms) + "]"
    for a,b in word:
        terms.append(f"({form(a)}, {form(b)})")
        indices.insert(0,a+b)
    out = form(None)
    return "[\n    " + ",\n    ".join(terms) + " ]", out, k


def chunks(n):
    width = min(n, 8 if n <= 24 else 6)
    res = []
    for i in range(0,n,width):
        w = min(width,n-i)
        idx=f"(Fin.ofNat {n} ({i} + u.val))"
        res += [f"""theorem block{i} (u : Fin {w}) : cert.Row {idx} := by
  have all : ∀ j : Fin {w},
      let k := Fin.ofNat {n} ({i} + j.val)
      values cert.chart.code cert.chart.cp k = cert.fc k ∧
      (∀ t, (values cert.chart.code cert.chart.jets k).slope t = cert.slope k t) ∧
      rowBound (errI cert.ri cert.slope k) ≤ 2^78 ∧
      (dotI (cert.ri k) cert.residual).bound ≤ 2^20 ∧
      rowBound (cert.ri k) ≤ 2^18*scale := by decide +kernel
  exact ⟨(all u).1, funext (all u).2.1, (all u).2.2⟩
"""]
    res += [f"""theorem rows (i : Fin {n}) : cert.Row i := by
  fin_cases i"""]
    res += [f"  · exact block{(j//width)*width} {j%width}" for j in range(n)]
    return res


def generate(rec):
    m,r,word,_,_ = rec
    n = r+1
    center, vals, active, R, rho, cols, bounds = test(rec)
    prog, output, k = code(word)
    assert k == len(center)
    mov = ["none" if i not in active else "some "+str(active.index(i)) for i in range(k)]
    src = [f"""module

public import RealDegrees.Box

/-! Exact evaluation of all real polynomials of degree {r} with {m} products. -/
@[expose] public section

namespace MultiplicationBudget.RealDegrees.D{r}
open MatrixCertificates.Dyadic Polynomial
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

def prog : Program where
  word := {prog}
  output := {output}

def weights : Fin {k} → ℤ := {vector(center)}
def moving : Fin {k} → Option (Fin {n}) := {vector(mov)}

def scheme : Chart {n} where
  code := prog
  center j := weights (Fin.ofNat {k} j)
  slot j := moving (Fin.ofNat {k} j)

def fc : Fin {n} → I := {vector(map(cell,vals))}
"""]
    for j, row in enumerate(zip(*cols)):
        src.append(f"def j{j} : Fin {n} → I := {vector(map(cell,row))}")
    src.append("")
    for j,row in enumerate(R):
        src.append(f"def b{j} : Fin {n} → ℤ := {vector(u[0] for u in row)}")
    jmat = vector('j'+str(i) for i in range(n))
    bmat = vector('b'+str(i) for i in range(n))
    src += [f"""
def cert : Certificate {r} where
  chart := scheme
  fc := fc
  slope := {jmat}
  inverse := {bmat}
"""]
    src += chunks(n)
    src += [f"""
theorem universal (p : ℝ[X]) (hp : p.natDegree = {r}) :
    Computes (inputs ℝ) {m} p :=
  cert.exact_all rows (by decide +kernel) (by decide) p hp

end MultiplicationBudget.RealDegrees.D{r}
"""]
    return '\n'.join(src)


def main():
    import argparse
    import hashlib
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    parser.add_argument("--degrees", type=int, nargs="+")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("enable assertions")
    root = Path(__file__).resolve().parent
    data = (root/'real67.json').read_bytes().replace(b"\r\n", b"\n")
    assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()=="13d6b84ad90759bd90a1fe02d688d7f60f096642"
    rows = [rec for rec in json.loads(data) if rec[0] <= 6]
    assert [(m,r) for m,r,*_ in rows] == [(5,r) for r in range(15,18)]+[(6,r) for r in range(21,29)]
    for rec in rows:
        r = rec[1]
        if args.degrees and r not in args.degrees:
            continue
        dest = root / f"D{r}.lean"
        source = generate(rec).encode()
        if args.write:
            dest.write_bytes(source)
        else:
            assert dest.read_bytes().replace(b"\r\n", b"\n") == source, dest


if __name__ == "__main__":
    main()
