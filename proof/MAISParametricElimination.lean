module

public import MAISParametricPolynomials
public import MAISParametricSignature
public import MAISHermiteQuery

@[expose] public section

/-!
# Eliminating one real variable with symbolic coefficients

Every coefficient is an expression in the remaining parameters. All
specialization-dependent arithmetic choices are compiled as branches
on the signs of rational-coefficient parameter polynomials.
-/

open Polynomial SignType
open MAIS.PolynomialBranches MAIS.ParametricPolynomials MAIS.ParametricSignature
open MAIS.PolynomialSigns MAIS.HermiteQuery
open MAIS.RealSignature MAIS.SymmetricElimination
open scoped Polynomial

namespace MAIS.ParametricElimination

noncomputable section

def chooseFactor {ι : Type*} (p : Coefficients ι) : SignTree ι (Coefficients ι) :=
  (leading p).bind fun
    | none => .leaf [1]
    | some (n, _) => .leaf (if n ≠ 0 then p else [1])

private theorem specialize_chooseFactor {ι : Type*} (x : ι → ℝ) (p : Coefficients ι) :
    specialize x ((chooseFactor p).run x) =
      if (specialize x p).natDegree ≠ 0 then specialize x p else 1 := by
  have h := leading_correct x p
  simp only [chooseFactor, SignTree.run_bind]
  cases he : (leading p).run x with
  | none =>
    rw [he] at h
    simp [h]
  | some pair =>
    obtain ⟨n, a⟩ := pair
    rw [he] at h
    have hd : (specialize x p).natDegree = n := natDegree_eq_of_degree_eq_some h.1
    simp only [SignTree.run_leaf, hd]
    split_ifs <;> simp

def cuttingTree {ι : Type*} : {n : ℕ} → (Fin n → Coefficients ι) → SignTree ι (Coefficients ι)
  | 0, _ => .leaf [1]
  | _ + 1, p => (chooseFactor (p 0)).bind fun first =>
    (cuttingTree fun i => p i.succ).bind fun rest => .leaf (mul first rest)

private theorem specialize_cuttingTree {ι : Type*} {n : ℕ} (x : ι → ℝ)
    (p : Fin n → Coefficients ι) :
    specialize x ((cuttingTree p).run x) = cuttingPolynomial (fun i => specialize x (p i)) := by
  induction n with
  | zero => simp [cuttingTree, cuttingPolynomial]
  | succ n ih =>
    simp only [cuttingTree, SignTree.run_bind, SignTree.run_leaf, specialize_mul,
      specialize_chooseFactor, ih, cuttingPolynomial, Finset.prod_filter, Fin.prod_univ_succ]

def rawTestTree {ι : Type*} {n : ℕ} (p : Fin n → Coefficients ι) : SignTree ι (Coefficients ι) :=
  (cuttingTree p).bind fun cutting =>
    let d := ParametricPolynomials.derivative cutting
    (leading d).bind fun
      | none => .leaf cutting
      | some _ => .leaf (mul cutting d)

private theorem specialize_rawTestTree {ι : Type*} {n : ℕ} (x : ι → ℝ)
    (p : Fin n → Coefficients ι) :
    specialize x ((rawTestTree p).run x) = rawTestPolynomial (fun i => specialize x (p i)) := by
  let r := (cuttingTree p).run x
  let d := ParametricPolynomials.derivative r
  have hr : specialize x r = cuttingPolynomial (fun i => specialize x (p i)) :=
    specialize_cuttingTree x p
  have h := leading_correct x d
  have hd : specialize x d = (cuttingPolynomial (fun i => specialize x (p i))).derivative :=
    (specialize_derivative x r).trans (congrArg Polynomial.derivative hr)
  simp only [rawTestTree, SignTree.run_bind]
  change specialize x (SignTree.run x (match (leading d).run x with
    | none => .leaf r | some _ => .leaf (mul r d))) = _
  unfold rawTestPolynomial
  dsimp only
  cases he : (leading d).run x with
  | none =>
    rw [he] at h
    have hz := hd.symm.trans h
    simp [hz, hr]
  | some pair =>
    obtain ⟨m, b⟩ := pair
    rw [he] at h
    have hn : specialize x d ≠ 0 := by
      intro hz
      simp [hz] at h
    simp [hr, hd, hd ▸ hn]

def testTree {ι : Type*} {n : ℕ} (p : Fin n → Coefficients ι) : SignTree ι (Coefficients ι) :=
  (rawTestTree p).bind fun raw =>
    (gcd raw (ParametricPolynomials.derivative raw)).bind fun divisor =>
      (divMod raw divisor).bind fun result => makeMonic result.1

private theorem specialize_testTree {ι : Type*} {n : ℕ} (x : ι → ℝ)
    (p : Fin n → Coefficients ι) :
    specialize x ((testTree p).run x) = testPolynomial (fun i => specialize x (p i)) := by
  simp only [testTree, SignTree.run_bind, makeMonic_correct, (divMod_correct x _ _).1,
    gcd_correct, specialize_derivative, specialize_rawTestTree, testPolynomial_eq_euclidean]

def sumExprs {ι : Type*} : {n : ℕ} → (Fin n → Expr ι) → Expr ι
  | 0, _ => 0
  | _ + 1, f => f 0 + sumExprs (fun i => f i.succ)

private theorem eval_sumExprs {ι : Type*} {n : ℕ} (x : ι → ℝ) (f : Fin n → Expr ι) :
    (sumExprs f).eval x = ∑ i, (f i).eval x := by
  induction n with
  | zero => simp [sumExprs]
  | succ n ih => simp only [sumExprs, Expr.eval_add, Fin.sum_univ_succ, ih]

def remainderCoeffTree {ι : Type*} (q g : Coefficients ι) (k : ℕ) : SignTree ι (Expr ι) :=
  (divMod g q).bind fun result => .leaf (result.2[k]?.getD 0)

private theorem eval_remainderCoeffTree {ι : Type*} (x : ι → ℝ) (q g : Coefficients ι) (k : ℕ) :
    ((remainderCoeffTree q g k).run x).eval x = (specialize x g % specialize x q).coeff k := by
  rw [remainderCoeffTree, SignTree.run_bind, SignTree.run_leaf, ← coeff_specialize,
    (divMod_correct x _ _).2]

def matrixTree {ι : Type*} (q g : Coefficients ι) (n : ℕ) :
    SignTree ι (Matrix (Fin n) (Fin n) (Expr ι)) :=
  SignTree.sequenceFin fun i =>
    SignTree.sequenceFin fun j =>
      (SignTree.sequenceFin fun k : Fin n =>
        remainderCoeffTree q (mul g (ParametricPolynomials.monomial (i.val + j.val + k.val) 1))
          k.val).bind fun terms => .leaf (sumExprs terms)

private theorem run_matrixTree {ι : Type*} (x : ι → ℝ) (q g : Coefficients ι)
    (hq : (specialize x q).Monic) :
    ((matrixTree q g (specialize x q).natDegree).run x).map (Expr.eval x) =
      hermiteMatrix (specialize x q) (specialize x g) := by
  ext i j
  unfold matrixTree
  rw [Matrix.map_apply]
  change Expr.eval x ((SignTree.sequenceFin (fun i : Fin (specialize x q).natDegree =>
    SignTree.sequenceFin (fun j : Fin (specialize x q).natDegree =>
      (SignTree.sequenceFin fun k : Fin (specialize x q).natDegree =>
        remainderCoeffTree q (mul g (ParametricPolynomials.monomial (i.val + j.val + k.val) 1)) k.val).bind
        (fun terms => .leaf (sumExprs terms))))).run x i j) = _
  rw [SignTree.run_sequenceFin]
  dsimp only
  rw [SignTree.run_sequenceFin]
  dsimp only
  simp only [SignTree.run_bind, SignTree.run_leaf,
    SignTree.run_sequenceFin, eval_sumExprs, eval_remainderCoeffTree, specialize_mul, specialize_monomial,
    Expr.eval_one, monomial_one_right_eq_X_pow, hermiteMatrix, modByMonic_eq_mod _ hq]

def queryTree {ι : Type*} (q g : Coefficients ι) : SignTree ι ℤ :=
  (leading q).bind fun
    | none => .leaf 0
    | some (n, _) => (matrixTree q g n).bind compileSignature

private theorem run_queryTree {ι : Type*} (x : ι → ℝ) (q g : Coefficients ι)
    (hq : (specialize x q).Monic) :
    (queryTree q g).run x = matrixSignature (hermiteMatrix (specialize x q) (specialize x g)) := by
  have h := leading_correct x q
  simp only [queryTree, SignTree.run_bind]
  cases he : (leading q).run x with
  | none =>
    rw [he] at h
    exact (hq.ne_zero h).elim
  | some pair =>
    obtain ⟨n, c⟩ := pair
    rw [he] at h
    have hn : (specialize x q).natDegree = n := natDegree_eq_of_degree_eq_some h.1
    subst n
    rw [SignTree.run_bind, run_compileSignature, run_matrixTree x q g hq]

def powExpr {ι : Type*} (a : Expr ι) : ℕ → Expr ι
  | 0 => 1
  | n + 1 => a * powExpr a n

private theorem eval_powExpr {ι : Type*} (x : ι → ℝ) (a : Expr ι) (n : ℕ) :
    (powExpr a n).eval x = a.eval x ^ n := by
  induction n with
  | zero => simp [powExpr]
  | succ n ih => simp only [powExpr, Expr.eval_mul, pow_succ', ih]

def endSignTree {ι : Type*} (p : Coefficients ι) (right : Bool) : SignTree ι SignType :=
  (leading p).bind fun
    | none => .leaf 0
    | some (n, c) => (c * powExpr (if right then 1 else -1) n).signTree

private theorem run_endSignTree {ι : Type*} (x : ι → ℝ) (p : Coefficients ι) (r : Bool) :
    (endSignTree p r).run x = sign ((specialize x p).leadingCoeff *
      (if r then 1 else -1) ^ (specialize x p).natDegree) := by
  have h := leading_correct x p
  simp only [endSignTree, SignTree.run_bind]
  cases he : (leading p).run x with
  | none =>
    rw [he] at h
    simp [h]
  | some pair =>
    obtain ⟨n, c⟩ := pair
    rw [he] at h
    have hn : (specialize x p).natDegree = n := natDegree_eq_of_degree_eq_some h.1
    cases r <;> simp [Expr.run_signTree, eval_powExpr, hn, h.2]

def powPoly {ι : Type*} (p : Coefficients ι) : ℕ → Coefficients ι
  | 0 => [1]
  | n + 1 => mul p (powPoly p n)

private theorem specialize_powPoly {ι : Type*} (x : ι → ℝ) (p : Coefficients ι) (n : ℕ) :
    specialize x (powPoly p n) = specialize x p ^ n := by
  induction n with
  | zero => simp [powPoly]
  | succ n ih => simp only [powPoly, specialize_mul, pow_succ', ih]

def prodPoly {ι : Type*} : {n : ℕ} → (Fin n → Coefficients ι) → Coefficients ι
  | 0, _ => [1]
  | _ + 1, p => mul (p 0) (prodPoly fun i => p i.succ)

private theorem specialize_prodPoly {ι : Type*} {n : ℕ} (x : ι → ℝ) (p : Fin n → Coefficients ι) :
    specialize x (prodPoly p) = ∏ i, specialize x (p i) := by
  induction n with
  | zero => simp [prodPoly]
  | succ n ih => simp only [prodPoly, specialize_mul, Fin.prod_univ_succ, ih]

/-- Eliminate one real variable while leaving the parameters symbolic.
The output contains only parameter polynomial sign branches. -/
def compileExists {ι : Type*} {n : ℕ} (p : Fin n → Coefficients ι)
    (accepts : (Fin n → SignType) → Bool) : SignTree ι Bool :=
  (SignTree.sequenceFin fun i => endSignTree (p i) false).bind fun left =>
    (SignTree.sequenceFin fun i => endSignTree (p i) true).bind fun right =>
      (testTree p).bind fun q =>
        (SignTree.sequenceFinite fun powers : Fin n → Fin 3 =>
          queryTree q (prodPoly fun i => powPoly (p i) (powers i).val)).bind fun queries =>
            .leaf (decide (accepts left ∨ accepts right ∨
              ∃ target, accepts target ∧
                0 < ∑ powers : Fin n → Fin 3,
                  (∏ i, indicatorCoeff (target i) (powers i)) * (queries powers : ℚ)))

/-- The output of symbolic elimination agrees with real existence at
every parameter assignment, including degree drops and zero inputs. -/
theorem compileExists_correct {ι : Type*} {n : ℕ} (p : Fin n → Coefficients ι)
    (accepts : (Fin n → SignType) → Bool) (x : ι → ℝ) :
    ((compileExists p accepts).run x = true) ↔
      ∃ t : ℝ, accepts (signs (fun i => specialize x (p i)) t) := by
  have hq : (specialize x ((testTree p).run x)).Monic := by
    rw [specialize_testTree]
    exact testPolynomial_monic _
  let q := testPolynomial (fun i => specialize x (p i))
  let g (powers : Fin n → Fin 3) := ∏ i, specialize x (p i) ^ (powers i).val
  have hsig (powers : Fin n → Fin 3) :
      HasSignature (weightedTrace (AdjoinRoot.mk q (g powers)))
        (matrixSignature (hermiteMatrix q (g powers))) := by
    apply hasSignature_of_isometry (hermiteMatrix_isometry (testPolynomial_monic _) _)
    apply hasSignature_matrixSignature
    apply Matrix.IsSymm.ext
    intro i j
    simp only [hermiteMatrix, add_comm j.val i.val]
  unfold compileExists
  simp only [SignTree.run_bind, SignTree.run_sequenceFin, run_endSignTree,
    SignTree.run_sequenceFinite, run_queryTree _ _ _ hq, specialize_prodPoly, specialize_powPoly,
    SignTree.run_leaf, decide_eq_true_eq]
  rw [exists_satisfying_iff_hermite (fun i => specialize x (p i)) (fun s => accepts s = true) _ hsig]
  simp only [g, q]
  rw [specialize_testTree x p]
  rfl

end

#print axioms MAIS.ParametricElimination.compileExists_correct

end MAIS.ParametricElimination
