"""Reproduce both direct 43-coordinate calculations from the printed split arms."""

from pathlib import Path
from hashlib import sha256
from itertools import combinations
from fractions import Fraction
from flint import nmod_mat as Mat

q = 2065961
roots = [183349, 723401, 857834, 1461019, 1533943, 1634830, 2031901]
first = [
    Fraction(-6),
    Fraction(-6, 5),
    Fraction(-1),
    Fraction(-2, 5),
    Fraction(-2, 7),
    Fraction(2, 5),
    Fraction(2, 3),
]
dig = "e8a17221576e07013e65ba097a0715f2f0ca2ef6c17845c146e4e173c11c0682"
dets = [
    505549,
    1490614,
    73239,
    106385,
    1046448,
    215044,
    353974,
    1995016,
    1011184,
    1232319,
    839655,
    1080894,
    1135822,
    1944963,
    331475,
    2030706,
    1763653,
    144166,
    1993018,
    427216,
    1886521,
]


def setup(path, pert):
    b = Path(path).read_bytes().replace(b"\r\n", b"\n")
    if sha256(b).hexdigest() != dig:
        raise ValueError("unexpected source revision for the direct differential")
    ns = {"__name__": "certificate"}
    exec(compile(b, "seven_mark_direct.py", "exec"), ns)
    assert ns["q"] == q
    if not pert:

        def base(t):
            p = t * t + Fraction(4, 5) * (1 + t)
            a = t * (t + 2)
            c = -Fraction(55, 36) * p
            e = -Fraction(73, 36) * p
            d = Fraction(4, 3) * a * a - p * e
            return p, a, c, e, (d + p * c) ** 2 - a * a * d

        ns["pencil"] = base
    ts = roots[:] if pert else [ns["rat"](x.numerator, x.denominator) for x in first]
    V, F, G, Y = ns["central"]()
    B = [ns["block"](V, F, G, t) for t in ts]

    def calc(i, j):
        cols = []
        z = ns["sentinel"] + B[i] + B[j] + [ts[i]] + ns["out"]
        for m in range(43):
            v, dy = ns["run"](z, [int(n == m) for n in range(43)])
            assert v == Y and dy.degree() <= 42
            cols.append([int(dy[h]) for h in range(43)])
        A = Mat(cols, q).transpose()
        assert A.det()
        return A

    return ts, B, F, G, Y, calc


def word(row):
    return sum(int(t) << (21 * i) for i, t in enumerate(row))


def words(rows):
    return "[\n  " + ",\n  ".join(str(word(row)) for row in rows) + "]"


def encode(f):
    return [int(f[i]) for i in range(f.degree() + 1)]


def header(dep, space=""):
    return (
        "import "
        + "\nimport ".join("MarkAlt" + n for n in dep)
        + "\n\nnamespace MF25.MarkAlt"
        + space
        + "\nopen Matrix\nset_option autoImplicit false\nset_option maxHeartbeats 4500000\nset_option maxRecDepth 16000\nset_option linter.style.longLine false\n\n"
    )


def finish(space=""):
    return "\nend MF25.MarkAlt" + space + "\n"


def vec(items):
    return "![" + ", ".join(map(str, items)) + "]"


def two(x, y):
    return f"\n  if alt then {y} else {x}\n\n"


pairs = list(combinations(range(7), 2))


def make_data(cases):
    s = (
        header(["Model"])
        + """
/-! The finite-field data for both examples. False selects the first (rational)
example, and true the second. The seven residues of the latter need not be in
the same order as the real roots. All pair indices are zero based. -/
local infixl:65 " +++ " => plus
local infixl:65 " ⊟ " => minus
local infixl:70 " *** " => prod
local infixr:72 " **: " => times

def p (t : K) : K := t*t + 4*1652769*(1+t)
def a (t : K) : K := t*(t+2)
def c (alt : Bool) (t : K) : K :=
  -55*1779022*p t - if alt then (231458+11285*t)*394761 else 0
def e (alt : Bool) (t : K) : K :=
  -73*1779022*p t + if alt then (2335+251471*t)*394761 else 0
def delta (alt : Bool) (t : K) := 4*688654*a t*a t - p t*e alt t
def test (alt : Bool) (t : K) :=
  (delta alt t + p t*c alt t)^2 - a t*a t*delta alt t

theorem unit_checks :
    2 * half = 1 ∧ 4 * quart = 1 ∧ (3:K) * 688654 = 1 ∧ (5:K) * 1652769 = 1 ∧
    (6:K) * 344327 = 1 ∧ (36:K) * 1779022 = 1 ∧ (10:K)^14 * 394761 = 1 := by
  decide +kernel

/-- Interpolate the six quotient rows from the two values t=0,1.
Here (2,2,3/2) are the actual prefix invariants of H and L. -/
def model (alt : Bool) (t : K) : Row :=
  let x := 3+t
  let y := 2+11*344327*t
  let z := t
  let w := 3+t
  let U := part x y z w
  let h := 3*half
  let m := (x*x-p t) **: (H *** H) +++
      (2*x*z-2*a t) **: (H *** x2) +++
      (2*x*w-2*a t) **: (H *** x1) +++
      (2*y*z-2*y*y-2*c alt t) **: (L *** x2) +++
      (2*y*w-2*y*y-2*c alt t) **: (L *** x1) +++
      (2*z*w-h*y*y-h*e alt t) **: (x1 *** x2)
  top *** top +++ top *** U +++ quart **: m

def coeffF (alt : Bool) : Row :=
  model alt 0 +++ readout 1 (-1) 4 (-2) 0 (-2)

def coeffG (alt : Bool) : Row :=
  model alt 1 ⊟ model alt 0 +++ readout (-3) 0 4 (-2) 0 (-3)

"""
    )
    for name, typ, expr in [
        ("F", "Row", lambda d: encode(d[2])),
        ("G", "Row", lambda d: encode(d[3])),
        ("target", "Row", lambda d: encode(d[4])),
        ("root", "Fin 7 → K", lambda d: vec(d[0])),
        (
            "atMark",
            "Fin 7 → Arm",
            lambda d: "![" + ",\n    ".join(vec(row) for row in d[1]) + "]",
        ),
        (
            "reciprocal",
            "Fin 21 → K",
            lambda d: vec(pow(d[0][j] - d[0][i], -1, q) for i, j in pairs),
        ),
    ]:
        s += f"def {name} (alt : Bool) : {typ} :=" + two(*map(expr, cases))
    s += f"def fst : Fin 21 → Fin 7 := {vec(i for i, j in pairs)}\n"
    s += f"def snd : Fin 21 → Fin 7 := {vec(j for i, j in pairs)}\n"
    s += """
/-- Columns 0..7 are d,e,a_H,b_H,f,c_H,j,k. Columns 8..21 and
22..35 vary the two arms separately, 36 varies beta, 37..42 the output. -/
def physical (alt : Bool) (s : Fin 21) : Mat 43 43 :=
  jacobian (F alt) (G alt) (atMark alt (fst s)) (atMark alt (snd s))
    (root alt (fst s)) (reciprocal alt s)

theorem pair_order :
    (∀ i j : Fin 7, i<j ↔ ∃ s, fst s=i ∧ snd s=j) ∧
    (∀ i j : Fin 21, fst i = fst j → snd i = snd j → i = j) := by
  decide +kernel

theorem original_roots :
    (let x := root false
     x 0 = -6 ∧ 5*x 1 = -6 ∧ x 2 = -1 ∧ 5*x 3 = -2 ∧ 7*x 4 = -2 ∧
       5*x 5 = 2 ∧ 3*x 6 = 2) ∧
    (∀ alt i j, root alt i = root alt j → i = j) := by
  decide +kernel

theorem coordinates : ∀ alt,
    coeffF alt = F alt ∧ coeffG alt = G alt ++ [0,0,0,0] ∧
    (F alt *** G alt +++ readout (-3) 1 3 4 (-3) 1) = target alt ∧
    (target alt).length = 45 ∧ (target alt).getD 44 0 = 1 ∧ (target alt).getD 43 0 = 0 := by
  decide +kernel

theorem reconstructed : ∀ alt i,
    let t := root alt i
    let b := atMark alt i
    test alt t = 0 ∧ p t ≠ 0 ∧ a t ≠ 0 ∧
    b 0 = 3+t ∧ b 1 = 2+11*344327*t ∧ b 2 = t ∧ b 3 = 3+t ∧
    b 4 = p t ∧ b 5 * (p t*a t) = delta alt t + p t*c alt t ∧
    b 6 * p t = a t ∧ b 7 * p t = a t ∧
    value b = (F alt +++ t **: G alt) := by
  decide +kernel

theorem denominators : ∀ alt s,
    let h := atMark alt (snd s) 0 - atMark alt (fst s) 0
    h ≠ 0 ∧ h = root alt (snd s) - root alt (fst s) ∧ h * reciprocal alt s = 1 := by
  decide +kernel

#print axioms unit_checks
#print axioms pair_order
#print axioms original_roots
#print axioms coordinates
#print axioms reconstructed
#print axioms denominators
"""
    return s + finish()


def factor(A):
    n = A.nrows()
    p = q
    U = [[int(a) for a in row] for row in A.tolist()]
    t = list(range(n))
    l = [[int(i == j) for j in range(n)] for i in range(n)]
    for i in range(n):
        if not U[i][i]:
            j = next(j for j in range(i + 1, n) if U[j][i])
            t[i] = j
            U[i] = [(x + y) % p for x, y in zip(U[i], U[j])]
            l[i][:i] = [(x + y) % p for x, y in zip(l[i][:i], l[j][:i])]
        e = pow(U[i][i], -1, p)
        for j in range(i + 1, n):
            a = U[j][i] * e % p
            l[j][i] = a
            U[j] = [(x - a * y) % p for x, y in zip(U[j], U[i])]
    T = Mat([[int(i == j or i < t[i] == j) for j in range(n)] for i in range(n)], p)
    assert T * A == Mat(l, p) * Mat(U, p) and int(T.det()) == 1
    return t, l, U


def stem(alt, s):
    return ("B" if alt else "A") + f"{s:02d}"


def case(alt, d, s):
    i, j = pairs[s]
    n = stem(alt, s)
    tag = "true" if alt else "false"
    A = d[5](i, j)
    val = int(A.det())
    assert val and (not alt or val == dets[s])
    v, l, u = factor(A)
    b = A.inv()
    cols = [[int(b[i, j]) for j in [3, 5, 6]] for i in range(43)]
    assert A * Mat(cols, q) == Mat(
        [[int(i == j) for j in [3, 5, 6]] for i in range(43)], q
    )
    out = (
        header(["Data"], "." + n)
        + f"""
/-! Arms {i} and {j}. Recover every column from ordinary products before
checking a triangular decomposition and the three inverse columns. -/
private def encoded : List ℕ := {words(A.transpose().tolist())}
private def matrix : Mat 43 43 := cols encoded
private def moves : Fin 43 → Fin 43 := {vec(v)}
private def lower : List ℕ := {words(l)}
private def upper : List ℕ := {words(zip(*u))}
def inverseCols : Mat 43 3 := cols {words(zip(*cols))}

"""
    )
    for k in range(43):
        out += f"private theorem derive{k} : ∀ i, physical {tag} {s} i {k} = matrix i {k} := by decide +kernel\n"
    out += f"\nprivate theorem exact_matrix : physical {tag} {s} = matrix := by\n  ext i j\n  fin_cases j\n"
    out += "".join(f"  · exact derive{k} i\n" for k in range(43))
    out += "\n"
    for k in range(43):
        out += f"private theorem row{k} : ∀ j, (low lower * high upper : Mat 43 43) {k} j = tune moves matrix {k} j := by decide +kernel\n"
    out += "\nprivate theorem decompose : low lower * high upper = tune moves matrix := by\n  ext i j\n  fin_cases i\n"
    out += "".join(f"  · exact row{k} j\n" for k in range(43))
    out += f"""
theorem determinant : (physical {tag} {s}).det = {val} := by
  rw [exact_matrix]
  exact det_value matrix moves lower upper _ decompose (by decide +kernel)

private theorem products : matrix * inverseCols = basis slots := by
  ext i j
  fin_cases i <;> revert j <;> decide +kernel

theorem responses : ∀ i j, inverseCols i j = (physical {tag} {s})⁻¹ i (slots j) := by
  apply solution
  · rw [determinant]
    decide +kernel
  · rw [exact_matrix]
    exact products

#print axioms determinant
#print axioms responses
"""
    return out + finish("." + n), val, cols


def joint(rows):
    s = header([k for k, v, inv in rows])
    for label, code in [
        ("residues", "Fin 21 → K"),
        ("responseColumns", "Fin 21 → Mat 43 3"),
    ]:
        s += f"def {label} (alt : Bool) : {code} :=" + two(
            *[
                vec(
                    [
                        v if label == "residues" else k + ".inverseCols"
                        for k, v, inv in group
                    ]
                )
                for group in (rows[:21], rows[21:])
            ]
        )
    s += """
/-- Both complete lists in lexicographic pair order. -/
theorem all_determinants (alt : Bool) (s : Fin 21) :
    (physical alt s).det = residues alt s := by
  cases alt <;> fin_cases s
"""
    for k, _, _ in rows:
        s += f"  · exact {k}.determinant\n"
    s += """
theorem all_units (alt : Bool) (s : Fin 21) : (physical alt s).det ≠ 0 := by
  rw [all_determinants]
  revert alt s
  decide +kernel

/-- The responses include both prefix rows d,e to each of Y₃,Y₅,Y₆. -/
theorem all_responses (alt : Bool) (s : Fin 21) :
    ∀ i j, responseColumns alt s i j = (physical alt s)⁻¹ i (slots j) := by
  cases alt <;> fin_cases s
"""
    for k, _, _ in rows:
        s += f"  · exact {k}.responses\n"
    s += """
theorem each_pair (alt : Bool) (i j : Fin 7) (lt : i < j) :
    ∃ s, fst s = i ∧ snd s = j ∧
      (physical alt s).det = residues alt s ∧ (physical alt s).det ≠ 0 ∧
      ∀ r k, responseColumns alt s r k = (physical alt s)⁻¹ r (slots k) := by
  obtain ⟨s,hi,hj⟩ := (pair_order.1 _ _).mp lt
  exact ⟨s,hi,hj,all_determinants _ _,all_units _ _,all_responses _ _⟩

#print axioms all_determinants
#print axioms all_units
#print axioms all_responses
#print axioms each_pair
"""
    return s + finish()


def inputs(raw):
    cases = [setup(raw, False), setup(raw, True)]
    result = {"Data": make_data(cases)}
    rows = []
    for alt, d in enumerate(cases):
        for k in range(21):
            name = stem(alt, k)
            result[name], num, xx = case(alt, d, k)
            rows.append((name, num, xx[:2]))
    result["All"] = joint(rows)
    return {"MarkAlt" + m + ".lean": s.encode() for m, s in result.items()}, rows


def check(raw, folder):
    if not __debug__:
        raise RuntimeError("enable assertions")
    expected, rows = inputs(raw)
    for name, b in expected.items():
        if (Path(folder) / name).read_bytes().replace(b"\r\n", b"\n") != b:
            raise ValueError(name)
    print(
        "Verified all",
        len(expected),
        "derived source files, the original direct script and both LU tables",
    )
    for k in (0, 21):
        print([n for _, n, _ in rows[k : k + 21]])


if __name__ == "__main__":
    import argparse

    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument(
        "--original",
        type=Path,
        default=Path(__file__).with_name("seven_mark_direct.py"),
    )
    a.add_argument("--lean", type=Path, default=Path(__file__).with_name("Lean"))
    args = a.parse_args()
    check(args.original, args.lean)
