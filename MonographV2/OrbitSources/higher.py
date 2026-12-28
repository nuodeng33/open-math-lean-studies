from arithmetic import Polynomial as P, Matrix

X = P([0, 1])
Z = P([])


def build(r):
    if r == 34:
        B = [X**i for i in (0, 1, 2, 4, 6)] + [X**8 + X**7, X**9 - X**7, X**10 + X**7]

        def q(ls, i=0):
            return sum((v * B[i + j] for j, v in enumerate(ls)), Z)

        U = B[6] + q([3, -3, 2, 1, -2], 1)
        V = B[5] + q([-3, -3, 3, 1], 1)
        D = q([1, -1, -1, 0, 2, 2, 1, 3])
        E = q([-2, -3, -1, -2, -2, -3, -1], 1)
        W = q([3, 0, -3, -1, -1, -1, -1, 1])
        choices = [B[1:6], B[1:5], B, B[1:], B]
        a, b, c, tilt = 33, 32, 34, True
    else:
        B = [X**i for i in range(17) if i not in [6, 9, 11]]
        U = X**14
        V = X**14 + X + X**7 + X**13
        D = Z
        E = X**16 + X**5
        W = X**12
        choices = [
            [X**i for i in (2, 4, 5, 7, 10, 12)],
            [X**i for i in (3, 4, 5, 7, 8, 10, 12, 13)],
            B,
            B[1:],
            B,
        ]
        a, b, c, tilt = 55, 55, 56, False
    assert sum(map(len, choices)) == b
    terms = [U, V, D, E, W]
    variations = []
    start = 0
    for block in choices:
        variations.append([Z] * start + block + [Z] * (r + 1 - start - len(block)))
        start += len(block)
    M = U * V + D
    Y = (M + E) * (M - E) + W
    assert Y.degree() == r and Y[r] == 1
    lo = []
    cols = []
    for i, (du, dv, dd, de, dw) in enumerate(zip(*variations)):
        dm = du * V + U * dv + dd
        if i < r // 2:
            lo.append(dm)
        dy = (dm + de) * (M - E) + (M + E) * (dm - de) + dw
        if i == b:
            dy += Y.derivative()
        if i == a and tilt:
            dy += X * Y.derivative()
        if i == c:
            dy += Y
        cols.append(dy)
    if r == 34:
        small = int(Matrix([[int(p[j]) for p in lo] for j in range(r // 2)]).det())
        assert small == -6
        normalized = cols[:-1]
        normalized[a] = normalized[a] - r * Y
        signed = int(Matrix([[int(p[j]) for p in normalized] for j in range(r)]).det())
        assert signed == -228851587177512960
    else:
        gaps = [i for i in range(14) if i in [6, 9, 11]]
        filt = [
            i
            for i in range(28)
            if i not in (0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 13, 14, 15, 16)
        ]
        m1 = int(
            Matrix(
                [
                    [int(((V - U) * t)[j]) for t in choices[0]]
                    for j in gaps + [z + 14 for z in gaps]
                ]
            ).det()
        )
        m2 = int(
            Matrix(
                [
                    [int((p % M)[j]) for p in [E * t for t in B[1:]] + [Y.derivative()]]
                    for j in filt
                ]
            ).det()
        )
        assert (m1, m2) == (1, -12)
    mat = [[int(p(k)) % 101 for p in cols] for k in range(r + 1)]
    A = Matrix(mat, 101)
    inv = [list(map(int, row)) for row in A.inv().transpose().tolist()]
    assert A * Matrix(inv, 101).transpose() == Matrix(
        [[int(i == j) for i in range(r + 1)] for j in range(r + 1)], 101
    )

    assert int(A.det()) == {34: 13, 56: 5}[r]
    return terms, variations, (a, b, c, tilt), Y, mat, inv


def fmt(p):
    if not p:
        return "0"
    out = ""
    for k in reversed(range(p.degree() + 1)):
        v = int(p[k])
        if v == 0:
            continue
        out += (" - " if out else "-") if v < 0 else (" + " if out else "")
        if k == 0:
            out += str(abs(v))
        else:
            out += (str(abs(v)) + "*" if abs(v) > 1 else "") + (
                "z" if k == 1 else "z^" + str(k)
            )
    return out


def header(r, mods):
    return (
        "".join("import OrbitOpen" + t + "\n" for t in mods)
        + f"""
namespace MF25.FullOrbit.Degree{r}
open Polynomial StructureCompetition.PrefixFamilies StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option linter.style.longLine false

"""
    )


def footer(r):
    return f"end\nend MF25.FullOrbit.Degree{r}\n"


def shapes(r, data):
    terms, variations, (a, b, c, t), Y, _, _ = data
    n = r + 1
    lines = header(r, ["Formal"])
    lines += "variable {R S : Type} [CommRing R] [CommRing S]\n\n"
    names = ["baseU", "baseV", "baseD", "baseE", "baseW"]
    dns = ["armU", "armV", "armD", "armE", "armW"]
    for m, p in zip(names, terms):
        lines += f"def {m} ({'z' if p else '_z'} : R) : R := {fmt(p)}\n"
    for m, vs in zip(dns, variations):
        lines += (
            f"def {m} (z : R) (i : Fin {n}) : R :=\n  "
            + "".join(
                f"if i.val = {k} then {fmt(v)} else\n  " for k, v in enumerate(vs) if v
            )
            + "0\n\n"
        )
    lines += f"""def pack (z : R) : Recipe {n} R :=
  ⟨baseU z,baseV z,baseD z,baseE z,baseW z,armU z,armV z,armD z,armE z,armW z⟩

def slope (z : R) := {fmt(Y.derivative())}

theorem natural (φ : R →+* S) (z : R) : (pack z).map φ = pack (φ z) := by
  apply Recipe.ext
  all_goals try funext i
  all_goals simp [Recipe.map,pack,baseU,baseV,baseD,baseE,baseW,armU,armV,armD,armE,armW,apply_ite (⇑φ){",map_ofNat" if r == 34 else ""}]

theorem slope_map (φ : R →+* S) (z : R) : φ (slope z) = slope (φ z) := by
  simp [slope,map_ofNat]

theorem value_derivative : derivative (pack (X : ℝ[X])).value = slope X := by
  norm_num [Recipe.value,Recipe.mean,pack,baseU,baseV,baseD,baseE,baseW,slope,derivative_mul,derivative_pow,map_ofNat]
  ring

def integers : Square {n} ℤ := fun i j =>
  (pack (i.val : ℤ)).column {a} {b} {c} {str(t).lower()} (i.val:ℤ) (slope (i.val:ℤ)) j

def residues : Square {n} K := fun i j =>
  (pack (i.val : K)).column {a} {b} {c} {str(t).lower()} (i.val:K) (slope (i.val:K)) j

theorem real_entry (i j : Fin {n}) : (integers i j : ℝ) =
    ((pack X).column {a} {b} {c} {str(t).lower()} X (slope X) j).eval (i.val:ℝ) := by
  apply Recipe.eval_lift (t := pack (i.val : ℤ)) (d := slope (i.val : ℤ))
  · rw [natural,natural]
    simp
  · change evalRingHom (i.val:ℝ) (slope X) = Int.castRingHom ℝ (slope (i.val : ℤ))
    rw [slope_map,slope_map]
    simp

theorem finite_entry (i j : Fin {n}) : (integers i j : K) = residues i j := by
  unfold integers residues
  change Int.castRingHom K _ = _
  rw [Recipe.column_map,natural,slope_map]
  simp

#print axioms value_derivative
#print axioms real_entry
#print axioms finite_entry
"""
    return lines + footer(r)


def packed(X):
    return (
        "[\n    "
        + ",\n    ".join(
            str(sum(int(v) << (7 * i) for i, v in enumerate(row))) for row in X
        )
        + "]"
    )


def certs(r, data):
    n = r + 1
    *_, A, B = data
    model = f"Model{r}"
    en = f"Entries{r}"
    cs = f"Rows{r}"
    m = (
        header(r, [model])
        + f"def A : Square {n} K := rows {packed(A)}\ndef B : Square {n} K := cols {packed(B)}\n\n"
    )
    for i in range(n):
        m += f"private theorem eval_{i} : ∀ j : Fin {n}, residues {i} j = A {i} j := by decide +kernel\n"
    m += "\ntheorem eval_table : residues = A := by\n  ext i j\n  fin_cases i\n"
    for i in range(n):
        m += f"  · exact eval_{i} j\n"
    m += "#print axioms eval_table\n" + footer(r)
    out = {en: m}
    count = 1 if n == 35 else 3
    names = []
    for block in range(count):
        bn = cs + chr(65 + block)
        names.append(bn)
        t = header(r, [en])
        for i in range(n * block // count, n * (block + 1) // count):
            t += f"theorem inverse_{i} : ∀ j : Fin {n}, (A * B) {i} j = (1 : Square {n} K) {i} j := by decide +kernel\n"
        out[bn] = t + footer(r)
    u = header(r, names)
    u += "theorem inverse_table : A * B = 1 := by\n  ext i j\n  fin_cases i\n"
    for i in range(n):
        u += f"  · exact inverse_{i} j\n"
    out[f"Inverse{r}"] = u + "#print axioms inverse_table\n" + footer(r)
    return out


def permit(r):
    n = r + 1
    l, h, s, b = ("B", 9, 8, 10) if r == 34 else ("S", 14, 14, 16)
    names = ["U", "V", "D", "E", "W"]
    text = header(r, [f"Model{r}"])
    for i, v in enumerate(names):
        text += f"""theorem center{v} : base{v} (X:ℝ[X]) ∈ space{l} := by
  rw [mem{l}]
  norm_num [base{v},OrbitZero.{l},coeff_ofNat_mul,coeff_X_pow,coeff_X,coeff_one,coeff_neg]
  {("compute_degree!" if r == 34 or v in ["V", "E"] else "")}

theorem direction{v} (i : Fin {n}) : arm{v} (X:ℝ[X]) i ∈ space{l} := by
  rw [mem{l}]
  {("fin_cases i <;> norm_num [arm" + v + ",OrbitZero.S,coeff_X_pow,coeff_X,coeff_one]" if r == 56 and v in ["D", "E", "W"] else "unfold arm" + v + chr(10) + "  split_ifs <;> norm_num [OrbitZero." + l + ",coeff_X_pow,coeff_X,coeff_one]")}
  {("compute_degree!" if v == "U" else "all_goals compute_degree!") if r == 34 and v != "V" else ""}

"""
        if i < 2:
            text += f"""theorem limit{v} : Recipe.Limit {[h, s][i]} (base{v} (X:ℝ[X])) arm{v}' := by
  constructor
  · unfold base{v}
    compute_degree!
  · intro i
    unfold arm{v}
    split_ifs <;> compute_degree!

""".replace(f"arm{v}'", f"(arm{v} X)")
    text += f"""theorem permitted : (pack (X:ℝ[X])).Allowed space{l} {h} {s} :=
  ⟨⟨centerU,directionU⟩,⟨centerV,directionV⟩,⟨centerD,directionD⟩,
    ⟨centerE,directionE⟩,⟨centerW,directionW⟩,limitU,limitV,
    fun p h => (bound{l} p h).trans (by decide)⟩

#print axioms permitted
"""
    return text.replace("  \n\n", "\n") + footer(r)


def final(r):
    a, b, c, t = (33, 32, 34, "true") if r == 34 else (55, 55, 56, "false")
    l = "B" if r == 34 else "S"
    text = header(r, [f"Permit{r}", f"Inverse{r}"])
    text += f"""theorem open_image : (interior (attainable space{l} 2 {r})).Nonempty :=
  Recipe.open_of_rank {a} {b} {c} {t} permitted rfl (slope X) value_derivative
    integers A B real_entry (fun i j => (finite_entry i j).trans
      (congrFun (congrFun eval_table i) j)) inverse_table

#print axioms open_image
"""
    return text + footer(r)


def sources(r):
    d = build(r)
    generated = {
        f"Model{r}": shapes(r, d),
        f"Permit{r}": permit(r),
        f"Final{r}": final(r),
        **certs(r, d),
    }
    return {"OrbitOpen" + k + ".lean": s.encode("utf8") for k, s in generated.items()}
