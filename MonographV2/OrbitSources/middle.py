from arithmetic import Polynomial as P, Matrix

X = P([0, 1])
Z = P([])


def build(r):
    if r == 20:
        B = (
            [X**i for i in (0, 1, 2, 3)]
            + [X**6 - 2 * X**4]
            + [X**i for i in (8, 9, 10)]
        )
        U = X**10 + 2 * X**9 + 2 * X**8 - 2 * B[4] + X**3 - 8 * X**2 - 33 * X
        V = U(-X)
        D = 1089 * X**2 + 65 * B[4] - 48 * X**8 - 84 * X**10
        triples = (
            [(Z, Z, b) for b in B]
            + [(Z, b, Z) for b in B[1:7]]
            + [(B[i], Z, Z) for i in [1, 2, 4, 5, 6]]
            + [(Z, Z, Z)]
        )
        t = True
    else:
        U = X**16 + X**12
        V = X**16 - X**12 + X**8 - X**4 + 1
        D = -(X**12)
        triples = [(Z, Z, X ** (4 * i)) for i in range(5)] + [
            (Z, X ** (4 * i), Z) for i in (1, 2, 3)
        ]
        for m in [1, 2, 3]:
            k = 1 if m == 2 else 2
            L = [X ** (4 * i + m) for i in range(4) if i != k]
            ls = (
                [(Z, Z, b) for b in L]
                + [(Z, b, Z) for b in L]
                + [(L[i], Z, Z) for i in (0, (1 if k == 1 else 2))]
            )
            minor = int(
                Matrix(
                    [
                        [int((a * V + U * b + c)[j * 4 + m]) for a, b, c in ls]
                        for j in range(8)
                    ]
                ).det()
            )
            assert abs(minor) == 2, minor
            triples += ls
        t = False
    assert U * V + D == X**r and len(triples) == r
    triples.append((Z, X ** (r // 2), Z))
    b = r - 1
    cols = [a * V + U * w + d for a, w, d in triples]
    if t:
        cols[b] += r * X ** (r - 1)
        alt = cols[:b] + [V * X**3]
        assert Matrix([[int(p[j]) for p in alt] for j in range(r)]).det() == 0
    det = int(Matrix([[int(p[j]) for p in cols] for j in range(r + 1)]).det())
    if r == 20:
        assert det == -378880, det
    else:
        assert abs(det) == 8
    mat = [[int(p(k)) % 101 for p in cols] for k in range(r + 1)]
    A = Matrix(mat, 101)
    inv = [list(map(int, row)) for row in A.inv().transpose().tolist()]
    assert A * Matrix(inv, 101).transpose() == Matrix(
        [[int(i == j) for i in range(r + 1)] for j in range(r + 1)], 101
    )

    return [U, V, D], list(zip(*triples)), (b, str(t).lower()), mat, inv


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
        "".join("import OrbitMiddle" + t + "\n" for t in mods)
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
    terms, variations, (b, t), _, _ = data
    n = r + 1
    lines = header(r, [""]) + "variable {R S : Type} [CommRing R] [CommRing S]\n\n"
    names = ["baseU", "baseV", "baseD"]
    dns = ["armU", "armV", "armD"]
    for m, p in zip(names, terms):
        lines += f"def {m} (z : R) : R := {fmt(p)}\n"
    for m, vs in zip(dns, variations):
        lines += (
            f"def {m} (z : R) (i : Fin {n}) : R :=\n  "
            + "".join(
                f"if i.val = {k} then {fmt(v)} else\n  " for k, v in enumerate(vs) if v
            )
            + "0\n\n"
        )
    lines += f"""def pack (z : R) : Recipe {n} R :=
  ⟨baseU z,baseV z,baseD z,0,0,armU z,armV z,armD z,fun _ => 0,fun _ => 0⟩

def slope (z : R) := {r} * z^{r - 1}

theorem natural (φ : R →+* S) (z : R) : (pack z).map φ = pack (φ z) := by
  apply Recipe.ext
  all_goals try funext i
  all_goals simp [Recipe.map,pack,baseU,baseV,baseD,armU,armV,armD,apply_ite (⇑φ){",map_ofNat" if r == 20 else ""}]

theorem slope_map (φ : R →+* S) (z : R) : φ (slope z) = slope (φ z) := by
  simp [slope,map_ofNat]

theorem power : (pack (X : ℝ[X])).mean = X^{r} := by
  unfold Recipe.mean
  simp only [pack,baseU,baseV,baseD]
  ring

theorem power_derivative : derivative (pack (X : ℝ[X])).mean = slope X := by
  rw [power]
  norm_num [slope,derivative_pow,map_ofNat]

def integers : Square {n} ℤ := fun i j =>
  (pack (i.val : ℤ)).middle {b} {t} (slope (i.val:ℤ)) j

def residues : Square {n} K := fun i j =>
  (pack (i.val : K)).middle {b} {t} (slope (i.val:K)) j

theorem real_entry (i j : Fin {n}) : (integers i j : ℝ) =
    ((pack X).middle {b} {t} (slope X) j).eval (i.val:ℝ) := by
  unfold integers
  change Int.castRingHom ℝ _ = evalRingHom (i.val:ℝ) _
  rw [Recipe.middle_map,Recipe.middle_map,natural,natural,slope_map,slope_map]
  simp

theorem finite_entry (i j : Fin {n}) : (integers i j : K) = residues i j := by
  unfold integers residues
  change Int.castRingHom K _ = _
  rw [Recipe.middle_map,natural,slope_map]
  simp

#print axioms power
#print axioms power_derivative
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
    count = 1 if n == 21 else 2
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


def permitted(r):
    n = r + 1
    l = "A" if r == 20 else "S"
    text = header(r, [f"Model{r}"])
    for v in ["U", "V", "D"]:
        text += f"""theorem center{v} : base{v} (X:ℝ[X]) ∈ space{l} := by
  rw [mem{l}]
  simp only [base{v}]
  norm_num [OrbitZero.{l},coeff_ofNat_mul,coeff_X_pow,coeff_X,coeff_one,coeff_neg]
{("  compute_degree!" + chr(10)) if r == 20 or v != "D" else ""}
theorem direction{v} (i : Fin {n}) : arm{v} (X:ℝ[X]) i ∈ space{l} := by
  rw [mem{l}]
  unfold arm{v}
  {"split_ifs" if r == 20 else "fin_cases i"} <;> norm_num [OrbitZero.{l},coeff_X_pow,coeff_X,coeff_one{",coeff_ofNat_mul" if r == 20 else ""}]{chr(10) + "  compute_degree!" if r == 20 else ""}

"""
    return (
        text
        + f"""theorem inputs : (pack (X:ℝ[X])).Inputs space{l} :=
  ⟨⟨centerU,directionU⟩,⟨centerV,directionV⟩,⟨centerD,directionD⟩⟩

#print axioms inputs
"""
        + footer(r)
    )


def final(r, data):
    l = "A" if r == 20 else "S"
    b, t = data[2]
    return (
        header(r, [f"Permit{r}", f"Inverse{r}"])
        + f"""
theorem exact_middle : domain {r} ⊆ attainable space{l} 1 {r} :=
  Recipe.single_power inputs bound{l} rfl {b} {t} power (slope X) power_derivative
    integers A B real_entry (fun i j => (finite_entry i j).trans
      (congrFun (congrFun eval_table i) j)) inverse_table

#print axioms exact_middle
"""
        + footer(r)
    )


def sources(r):
    data = build(r)
    all_files = {
        f"Model{r}": shapes(r, data),
        f"Permit{r}": permitted(r),
        **certs(r, data),
        f"Final{r}": final(r, data),
    }
    return {"OrbitMiddle" + k + ".lean": v.encode() for k, v in all_files.items()}
